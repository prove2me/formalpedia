-- Prove2me | solution 1 for SimpleOmega94.halving_reset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T04:35:59.908622+00:00
-- url     : https://prove2.me/submissions/71e636c3-042b-42b2-8e5b-b98c116aeb8e

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_8e.hex_f5.Thm_SimpleOmega94_halving_reset_prep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.HalvingReset

/-! ## Section 1: Bitwise Helpers, Auxiliary Table Dictionary, and Rotor Port Classification -/

private abbrev xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

private abbrev natToBits {n : ℕ} (m : ℕ) : Fin n → Bool :=
  fun i => Nat.testBit m i.1

private lemma bitsToNat_natToBits {n m : ℕ} (hm : m < 2 ^ n) :
    bitsToNat (natToBits (n := n) m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero] at hm; have : m = 0 := by omega
    subst this; simp [bitsToNat]
  | succ n ih =>
    unfold bitsToNat natToBits; rw [Fin.sum_univ_castSucc]
    have hdiv : m / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hm; exact hm)
    have hmod : m % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hlo : (∑ i : Fin n, if Nat.testBit m i.1 then 2 ^ i.1 else 0) = m % 2 ^ n := by
      have htb : ∀ i : Fin n, Nat.testBit m i.1 = Nat.testBit (m % 2 ^ n) i.1 := fun i => by
        rw [Nat.testBit_mod_two_pow, decide_eq_true i.2, Bool.true_and]
      simp_rw [htb]; exact ih hmod
    have hhi : (if Nat.testBit m n then 2 ^ n else 0) = (m / 2 ^ n) * 2 ^ n := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hcases : m / 2 ^ n = 0 ∨ m / 2 ^ n = 1 := by generalize hq : m / 2 ^ n = q at hdiv ⊢; omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [hlo, hhi]
    have hdm := Nat.div_add_mod m (2 ^ n); linarith

private lemma natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits (bitsToNat x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    have hsplit : bitsToNat x = bitsToNat (fun j : Fin n => x j.castSucc) +
        (if x (Fin.last n) then 2 ^ n else 0) := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hlt : bitsToNat (fun j : Fin n => x j.castSucc) < 2 ^ n := bitsToNat_lt _
    unfold natToBits; rw [hsplit]
    by_cases hi : i.1 < n
    · have hmod : (bitsToNat (fun j : Fin n => x j.castSucc) +
          (if x (Fin.last n) then 2 ^ n else 0)) % 2 ^ n =
          bitsToNat (fun j : Fin n => x j.castSucc) := by
        cases x (Fin.last n) <;> simp [Nat.mod_eq_of_lt hlt]
      have htb : Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc) +
          (if x (Fin.last n) then 2 ^ n else 0)) i.1 =
          Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc)) i.1 := by
        calc Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc) +
              (if x (Fin.last n) then 2 ^ n else 0)) i.1
            = Nat.testBit ((bitsToNat (fun j : Fin n => x j.castSucc) +
              (if x (Fin.last n) then 2 ^ n else 0)) % 2 ^ n) i.1 := by
                rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
          _ = Nat.testBit (bitsToNat (fun j : Fin n => x j.castSucc)) i.1 := by rw [hmod]
      rw [htb]
      have hprev := congrFun (ih (fun j : Fin n => x j.castSucc)) ⟨i.1, hi⟩
      exact hprev
    · have hin : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hin; simp only [Fin.val_last, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases hval : x (Fin.last n)
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        have hdiv : (bitsToNat (fun j : Fin n => x j.castSucc) + 2 ^ n) / 2 ^ n = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt]
        simp [hdiv]

private lemma bitsToNat_xorVec {n : ℕ} (x y : Fin n → Bool) :
    bitsToNat (xorVec x y) = bitsToNat x ^^^ bitsToNat y := by
  have hlt : bitsToNat x ^^^ bitsToNat y < 2 ^ n :=
    Nat.xor_lt_two_pow (bitsToNat_lt x) (bitsToNat_lt y)
  rw [← bitsToNat_natToBits hlt]
  congr 1; funext i
  simp only [natToBits, xorVec, Nat.testBit_xor]
  have hx := congrFun (natToBits_bitsToNat x) i
  have hy := congrFun (natToBits_bitsToNat y) i
  dsimp only [natToBits] at hx hy; rw [hx, hy]

private lemma shiftRight_xor_eq (a b k : ℕ) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_shiftRight, Nat.testBit_xor]

private lemma xorVec_invol {n : ℕ} (x τ : Fin n → Bool) : xorVec (xorVec x τ) τ = x := by
  funext i; dsimp only [xorVec]; cases x i <;> cases τ i <;> rfl

private lemma natToBits_xor_eq {n : ℕ} (a b : ℕ) :
    natToBits (n := n) (a ^^^ b) = xorVec (natToBits a) (natToBits b) := by
  funext i; simp [natToBits, xorVec, Nat.testBit_xor]

private lemma xorVec_zero_right {n : ℕ} (x : Fin n → Bool) :
    xorVec x (fun _ => false) = x := by
  funext i; simp [xorVec]

private lemma natToBits_zero {n : ℕ} : natToBits (n := n) 0 = fun _ => false := by
  funext i; simp [natToBits]

private lemma bitsToNat_equiv_sum {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin n → Bool) → M) :
    (∑ x : Fin n → Bool, f x) = ∑ x : Fin (2 ^ n), f (natToBits x.1) := by
  refine Fintype.sum_equiv
    { toFun := fun x : Fin n → Bool => (⟨bitsToNat x, bitsToNat_lt x⟩ : Fin (2 ^ n))
      invFun := fun m : Fin (2 ^ n) => natToBits (n := n) m.1
      left_inv := natToBits_bitsToNat
      right_inv := fun m => Fin.ext (bitsToNat_natToBits m.2) } _ _ ?_
  intro x; change f x = f (natToBits (bitsToNat x)); rw [natToBits_bitsToNat]

private abbrev const0Tab (k : Type) [Field k] (u : ℕ) : (Fin u → Bool) → k :=
  fun x => if ∀ i : Fin u, x i = false then 1 else 0

private abbrev const1Tab (k : Type) [Field k] (u : ℕ) : (Fin u → Bool) → k :=
  fun x => if ∀ i : Fin u, x i = true then 1 else 0

private abbrev idWireTab (k : Type) [Field k] (u : ℕ) : (Fin (2 * u) → Bool) → k :=
  fun x =>
    if ∀ i : Fin u,
      x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_two))⟩ =
      x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩
    then 1 else 0

private lemma netVol_cast {k : Type} [Field k] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (U : (Fin n₁ → Bool) → k) :
    netVol k (fun x : Fin n₂ → Bool => U (fun p => x (p.cast h))) = netVol k U := by
  subst h; rfl

private lemma netVol_tensorPowGrouped_le {k : Type} [Field k] (d u : ℕ)
    (T : (Fin d → Bool) → k) (hd : d ≤ 3) :
    netVol k (fun x : Fin (d * u) → Bool =>
      ∏ q : Fin u, T (fun p : Fin d =>
        x ⟨p.1 * u + q.1,
          Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * u)) (Nat.succ_mul p.1 u).symm)
            (Nat.mul_le_mul_right u p.2)⟩)) ≤ (d + 1) * u := by
  let idxFn (q : Fin u) (p : Fin d) : Fin (d * u) :=
    ⟨p.1 * u + q.1,
      Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * u)) (Nat.succ_mul p.1 u).symm)
        (Nat.mul_le_mul_right u p.2)⟩
  let N : TensorNet k (d * u) := {
    numVerts := u
    numIntEdges := 0
    deg := fun _ => d
    wire := fun q p => Sum.inr (idxFn q p)
    int_deg_le_two := fun e => Fin.elim0 e
    ext_deg_le_one := fun b => by
      refine Finset.card_le_one.mpr ?_
      intro ⟨q₁, p₁⟩ h₁ ⟨q₂, p₂⟩ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq] at h₁ h₂
      have hv := congrArg Fin.val (h₁.trans h₂.symm)
      dsimp only [idxFn] at hv
      have hu : 0 < u := Nat.lt_of_le_of_lt (Nat.zero_le _) q₁.2
      have hq : q₁.1 = q₂.1 := by
        have h1 := congrArg (· % u) hv
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q₁.2, Nat.mod_eq_of_lt q₂.2] at h1
        exact h1
      have hp : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right hu (by omega)
      have hqe : q₁ = q₂ := Fin.ext hq
      have hpe : p₁ = p₂ := Fin.ext hp
      subst hqe; subst hpe; rfl
    table := fun _ => T
  }
  have htriv : N.isTrivalent := fun _ => hd
  have heval : N.eval = fun x : Fin (d * u) → Bool => ∏ q : Fin u, T (fun p : Fin d => x (idxFn q p)) := by
    funext x; simp only [TensorNet.eval, N]; rw [Fintype.sum_unique]; rfl
  have hsize : N.size = (d + 1) * u := by simp only [TensorNet.size, N]; ring
  exact Nat.sInf_le ⟨N, htriv, heval, hsize⟩

private lemma netVol_const_le {k : Type} [Field k] (u : ℕ) (b₀ : Bool) :
    netVol k (fun x : Fin u → Bool => if ∀ i : Fin u, x i = b₀ then (1 : k) else 0) ≤ 2 * u := by
  let N : TensorNet k u := {
    numVerts := u
    numIntEdges := 0
    deg := fun _ => 1
    wire := fun v _ => Sum.inr v
    int_deg_le_two := fun e => Fin.elim0 e
    ext_deg_le_one := fun b => by
      refine Finset.card_le_one.mpr ?_
      intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq] at h₁ h₂
      have hv : v₁ = v₂ := h₁.trans h₂.symm
      have hp : p₁ = p₂ := Fin.ext (by omega)
      subst hv; subst hp; rfl
    table := fun _ a => if a 0 = b₀ then 1 else 0
  }
  have htriv : N.isTrivalent := fun _ => by dsimp only [N]; omega
  have heval : N.eval = fun x : Fin u → Bool => if ∀ i : Fin u, x i = b₀ then (1 : k) else 0 := by
    funext x; simp only [TensorNet.eval, N]; rw [Fintype.sum_unique]
    by_cases h : ∀ i : Fin u, x i = b₀
    · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (h i)
    · rw [if_neg h]; push Not at h; rcases h with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hsize : N.size = 2 * u := by simp only [TensorNet.size, N]; omega
  exact Nat.sInf_le ⟨N, htriv, heval, hsize⟩

private lemma netVol_idWire_le {k : Type} [Field k] (u : ℕ) :
    netVol k (idWireTab k u) ≤ 3 * u := by
  let extIdx (v : Fin u) (p : Fin 2) : Fin (2 * u) :=
    if p.1 = 0 then
      ⟨v.1, Nat.lt_of_lt_of_le v.2 (Nat.le_mul_of_pos_left u Nat.zero_lt_two)⟩
    else
      ⟨u + v.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left v.2 u) (Nat.two_mul u).symm⟩
  let N : TensorNet k (2 * u) := {
    numVerts := u
    numIntEdges := 0
    deg := fun _ => 2
    wire := fun v p => Sum.inr (extIdx v p)
    int_deg_le_two := fun e => Fin.elim0 e
    ext_deg_le_one := fun b => by
      refine Finset.card_le_one.mpr ?_
      intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq] at h₁ h₂
      have heq := congrArg Fin.val (h₁.trans h₂.symm)
      fin_cases p₁ <;> fin_cases p₂ <;> dsimp only [extIdx] at heq <;>
        simp only [↓reduceIte, one_ne_zero] at heq
      · exact Sigma.ext (Fin.ext heq) (heq_of_eq rfl)
      · omega
      · omega
      · have hv : v₁ = v₂ := Fin.ext (by omega)
        subst hv; rfl
    table := fun _ a => if a 0 = a 1 then 1 else 0
  }
  have htriv : N.isTrivalent := fun _ => by dsimp only [N]; omega
  have heval : N.eval = idWireTab k u := by
    funext x; simp only [TensorNet.eval, N, idWireTab]; rw [Fintype.sum_unique]
    by_cases h : ∀ i : Fin u, x (extIdx i 0) = x (extIdx i 1)
    · have h' : ∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u Nat.zero_lt_two)⟩ =
        x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩ := by
        simpa [extIdx] using h
      rw [if_pos h']; exact Finset.prod_eq_one fun i _ => by simp [h i]
    · have h' : ¬∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u Nat.zero_lt_two)⟩ =
        x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩ := by
        simpa [extIdx] using h
      rw [if_neg h']; push Not at h; rcases h with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hsize : N.size = 3 * u := by simp only [TensorNet.size, N]; omega
  exact Nat.sInf_le ⟨N, htriv, heval, hsize⟩

private lemma auxTab_bounds {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt) (htriv : ℛ.isTrivalent)
    (u : ℕ) (_hu : 1 ≤ u) :
    let numAuxTypes : ℕ := 3 + ℛ.numVerts
    let auxArity (t : Fin numAuxTypes) : ℕ :=
      if h3 : t.1 < 3 then (if t.1 = 2 then 2 * u else u)
      else ℛ.deg ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩ * u
    let auxTab (t : Fin numAuxTypes) : (Fin (auxArity t) → Bool) → k :=
      if h3 : t.1 < 3 then
        if h2 : t.1 = 2 then
          fun x => idWireTab k u (fun p => x (p.cast
            (((dif_pos h3 : auxArity t = (if t.1 = 2 then 2 * u else u)).trans (if_pos h2)).symm)))
        else if t.1 = 1 then
          fun x => const1Tab k u (fun p => x (p.cast
            (((dif_pos h3 : auxArity t = (if t.1 = 2 then 2 * u else u)).trans (if_neg h2)).symm)))
        else
          fun x => const0Tab k u (fun p => x (p.cast
            (((dif_pos h3 : auxArity t = (if t.1 = 2 then 2 * u else u)).trans (if_neg h2)).symm)))
      else
        fun x =>
          let rv : Fin ℛ.numVerts := ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩
          ∏ q : Fin u, ℛ.table rv (fun p : Fin (ℛ.deg rv) =>
            x (Fin.cast (dif_neg h3 : auxArity t = ℛ.deg rv * u).symm
              ⟨p.1 * u + q.1,
                Nat.lt_of_lt_of_le
                  (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * u)) (Nat.succ_mul p.1 u).symm)
                  (Nat.mul_le_mul_right u p.2)⟩))
    ∀ t : Fin numAuxTypes, auxArity t ≤ 3 * u ∧ netVol k (auxTab t) ≤ 4 * u := by
  intro numAuxTypes auxArity auxTab t
  by_cases h3 : t.1 < 3
  · by_cases h2 : t.1 = 2
    · refine ⟨by dsimp only [auxArity]; rw [dif_pos h3, if_pos h2]; omega, ?_⟩
      have hvol : netVol k (auxTab t) = netVol k (idWireTab k u) := by
        dsimp only [auxTab]; rw [dif_pos h3, dif_pos h2]; exact netVol_cast _ _
      rw [hvol]; exact le_trans (netVol_idWire_le (k := k) u) (by omega)
    · refine ⟨by dsimp only [auxArity]; rw [dif_pos h3, if_neg h2]; omega, ?_⟩
      by_cases h1' : t.1 = 1
      · have hvol : netVol k (auxTab t) = netVol k (const1Tab k u) := by
          dsimp only [auxTab]; rw [dif_pos h3, dif_neg h2, if_pos h1']; exact netVol_cast _ _
        rw [hvol]; exact le_trans (netVol_const_le (k := k) u true) (by omega)
      · have hvol : netVol k (auxTab t) = netVol k (const0Tab k u) := by
          dsimp only [auxTab]; rw [dif_pos h3, dif_neg h2, if_neg h1']; exact netVol_cast _ _
        rw [hvol]; exact le_trans (netVol_const_le (k := k) u false) (by omega)
  · set rv : Fin ℛ.numVerts := ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩
    have hdeg : ℛ.deg rv ≤ 3 := htriv rv
    refine ⟨by dsimp only [auxArity]; rw [dif_neg h3]; nlinarith, ?_⟩
    set U : (Fin (ℛ.deg rv * u) → Bool) → k := fun x =>
      ∏ q : Fin u, ℛ.table rv (fun p : Fin (ℛ.deg rv) =>
        x ⟨p.1 * u + q.1,
          Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * u)) (Nat.succ_mul p.1 u).symm)
            (Nat.mul_le_mul_right u p.2)⟩)
    have hvol : netVol k (auxTab t) = netVol k U := by
      dsimp only [auxTab]; rw [dif_neg h3]
      exact netVol_cast (dif_neg h3 : auxArity t = ℛ.deg rv * u).symm U
    rw [hvol]
    exact le_trans (netVol_tensorPowGrouped_le (ℛ.deg rv) u (ℛ.table rv) hdeg) (by nlinarith)

private lemma tensorNet_eval_ne_implies_touch {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt) (b : Fin nExt) (x₁ x₂ : Fin nExt → Bool)
    (hdiff : ∀ b', b' ≠ b → x₁ b' = x₂ b') (hne : ℛ.eval x₁ ≠ ℛ.eval x₂) :
    ∃ (v : Fin ℛ.numVerts) (p : Fin (ℛ.deg v)), ℛ.wire v p = Sum.inr b := by
  by_contra hnone
  push Not at hnone
  apply hne
  unfold TensorNet.eval
  refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun v _ => ?_
  congr 1; funext p
  cases hw : ℛ.wire v p with
  | inl ie => rfl
  | inr b' => exact hdiff b' (fun h => hnone v p (hw.trans (congrArg Sum.inr h)))

private lemma tagFun_id_assign {k : Type} [Field k] (y w₀ : ℕ) :
    let x₀ : Fin (2 ^ y * (y + 2 * w₀)) → Bool := fun extBit =>
      let ep := finProdFinEquiv.symm extBit
      if ep.2.1 < y then Nat.testBit ep.1.1 ep.2.1 else false
    tagFun k y w₀ x₀ = 1 := by
  intro x₀
  unfold tagFun
  dsimp only
  have htag : (fun i : Fin (2 ^ y) =>
      (⟨bitsToNat (fun b : Fin y => x₀ (finProdFinEquiv (i, ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_add_right y (2 * w₀))⟩))),
        bitsToNat_lt _⟩ : Fin (2 ^ y))) = id := by
    funext i; apply Fin.ext
    change bitsToNat (fun b : Fin y => x₀ (finProdFinEquiv (i, ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_add_right y (2 * w₀))⟩))) = i.1
    have hfun : (fun b : Fin y => x₀ (finProdFinEquiv (i, ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_add_right y (2 * w₀))⟩))) =
        natToBits (n := y) i.1 := by
      funext b; dsimp only [x₀, natToBits]; rw [Equiv.symm_apply_apply]; simp [b.2]
    rw [hfun, bitsToNat_natToBits i.2]
  refine if_pos ⟨by rw [htag]; exact Function.bijective_id, fun i => ?_⟩
  funext m; dsimp only [x₀]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h1 : ¬(y + w₀ + m.1 < y) := by omega
  have h2 : ¬(y + m.1 < y) := by omega
  simp [h1, h2]

private lemma rotor_numVerts_pos_and_payload_unique {k : Type} [Field k]
    {y w₀ : ℕ} (hw₀ : 1 ≤ w₀)
    (ℛ : TensorNet k (2 ^ y * (y + 2 * w₀))) (heval : ℛ.eval = tagFun k y w₀) :
    1 ≤ ℛ.numVerts ∧
    (∀ (aIdx : Fin (2 ^ y)) (lane : Fin w₀),
      ∃! vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v),
        ℛ.wire vp.1 vp.2 = Sum.inr (finProdFinEquiv (aIdx, ⟨y + lane.1, by omega⟩))) ∧
    (∀ (jIdx : Fin (2 ^ y)) (lane : Fin w₀),
      ∃! vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v),
        ℛ.wire vp.1 vp.2 = Sum.inr (finProdFinEquiv (jIdx, ⟨y + w₀ + lane.1, by omega⟩))) := by
  let x₀ : Fin (2 ^ y * (y + 2 * w₀)) → Bool := fun extBit =>
    let ep := finProdFinEquiv.symm extBit
    if ep.2.1 < y then Nat.testBit ep.1.1 ep.2.1 else false
  have hx₀ : ℛ.eval x₀ = 1 := by rw [heval]; exact tagFun_id_assign y w₀
  have hflip_zero : ∀ (b : Fin (2 ^ y * (y + 2 * w₀))),
      y ≤ (finProdFinEquiv.symm b).2.1 →
      ℛ.eval (fun b' => if b' = b then true else x₀ b') = 0 := by
    intro b hb
    rw [heval]; unfold tagFun; dsimp only
    apply if_neg; intro hcond
    rcases hcond with ⟨_, hmatch⟩
    set ep := finProdFinEquiv.symm b
    have htag : ∀ i : Fin (2 ^ y),
        bitsToNat (fun q : Fin y =>
          (if finProdFinEquiv (i, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩) = b then true
           else x₀ (finProdFinEquiv (i, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩)))) = i.1 := by
      intro i
      have hfun : (fun q : Fin y =>
          (if finProdFinEquiv (i, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩) = b then true
           else x₀ (finProdFinEquiv (i, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩)))) =
          natToBits (n := y) i.1 := by
        funext q
        have hne : finProdFinEquiv (i, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩) ≠ b := by
          intro heq
          have h2 := congrArg (fun z => (finProdFinEquiv.symm z).2.1) heq
          simp only [Equiv.symm_apply_apply] at h2
          have hq2 := q.2; dsimp only [ep] at *; omega
        rw [if_neg hne]; dsimp only [x₀, natToBits]; rw [Equiv.symm_apply_apply]; simp [q.2]
      rw [hfun, bitsToNat_natToBits i.2]
    by_cases h1 : ep.2.1 < y + w₀
    · set m : Fin w₀ := ⟨ep.2.1 - y, by omega⟩
      have hm := congrFun (hmatch ep.1) m
      have ht_eq : (⟨bitsToNat (fun q : Fin y =>
          if finProdFinEquiv (ep.1, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩) = b then true
          else x₀ (finProdFinEquiv (ep.1, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩))),
          bitsToNat_lt _⟩ : Fin (2 ^ y)) = ep.1 := Fin.ext (htag ep.1)
      rw [ht_eq] at hm
      have hR : finProdFinEquiv (ep.1, ⟨y + m.1, by omega⟩) = b := by
        have : (ep.1, (⟨y + m.1, by omega⟩ : Fin (y + 2 * w₀))) = ep :=
          Prod.ext rfl (Fin.ext (by dsimp only [m]; have : y ≤ ep.2.1 := hb; omega))
        rw [this, Equiv.apply_symm_apply]
      have hL : finProdFinEquiv (ep.1, ⟨y + w₀ + m.1, by omega⟩) ≠ b := by
        intro heq
        have h2 := congrArg (fun z => (finProdFinEquiv.symm z).2.1) heq
        simp only [Equiv.symm_apply_apply] at h2; dsimp only [ep, m] at *; omega
      rw [if_neg hL, if_pos hR] at hm
      dsimp only [x₀] at hm; rw [Equiv.symm_apply_apply] at hm
      have hny : ¬(y + w₀ + m.1 < y) := by omega
      simp [hny] at hm
    · set m : Fin w₀ := ⟨ep.2.1 - (y + w₀), by have := ep.2.2; omega⟩
      have hm := congrFun (hmatch ep.1) m
      have ht_eq : (⟨bitsToNat (fun q : Fin y =>
          if finProdFinEquiv (ep.1, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩) = b then true
          else x₀ (finProdFinEquiv (ep.1, ⟨q.1, Nat.lt_of_lt_of_le q.2 (Nat.le_add_right y (2 * w₀))⟩))),
          bitsToNat_lt _⟩ : Fin (2 ^ y)) = ep.1 := Fin.ext (htag ep.1)
      rw [ht_eq] at hm
      have hL : finProdFinEquiv (ep.1, ⟨y + w₀ + m.1, by omega⟩) = b := by
        have : (ep.1, (⟨y + w₀ + m.1, by omega⟩ : Fin (y + 2 * w₀))) = ep :=
          Prod.ext rfl (Fin.ext (by dsimp only [m]; omega))
        rw [this, Equiv.apply_symm_apply]
      have hR : finProdFinEquiv (ep.1, ⟨y + m.1, by omega⟩) ≠ b := by
        intro heq
        have h2 := congrArg (fun z => (finProdFinEquiv.symm z).2.1) heq
        simp only [Equiv.symm_apply_apply] at h2
        change y + m.1 = ep.2.1 at h2
        dsimp only [m] at h2; omega
      rw [if_pos hL, if_neg hR] at hm
      dsimp only [x₀] at hm; rw [Equiv.symm_apply_apply] at hm
      have hny : ¬(y + m.1 < y) := by omega
      simp [hny] at hm
  have htouch : ∀ (b : Fin (2 ^ y * (y + 2 * w₀))),
      y ≤ (finProdFinEquiv.symm b).2.1 →
      ∃! vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v), ℛ.wire vp.1 vp.2 = Sum.inr b := by
    intro b hb
    have hne : ℛ.eval x₀ ≠ ℛ.eval (fun b' => if b' = b then true else x₀ b') := by
      rw [hx₀, hflip_zero b hb]; exact one_ne_zero
    obtain ⟨v, p, hvp⟩ := tensorNet_eval_ne_implies_touch ℛ b x₀ _
      (fun b' hne' => by rw [if_neg hne']) hne
    refine ⟨⟨v, p⟩, hvp, fun vp' hvp' => ?_⟩
    have hle := ℛ.ext_deg_le_one b
    by_contra hne_vp
    have hsub : ({vp', ⟨v, p⟩} : Finset (Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v))) ⊆
        Finset.univ.filter (fun vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v) => ℛ.wire vp.1 vp.2 = Sum.inr b) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨Finset.mem_univ _, hvp'⟩
      · exact ⟨Finset.mem_univ _, hvp⟩
    have h2 : 2 ≤ (Finset.univ.filter (fun vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v) =>
        ℛ.wire vp.1 vp.2 = Sum.inr b)).card := by
      calc 2 = ({vp', ⟨v, p⟩} : Finset _).card := (Finset.card_pair hne_vp).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hpos : 1 ≤ ℛ.numVerts := by
    let b0 : Fin (2 ^ y * (y + 2 * w₀)) :=
      finProdFinEquiv (⟨0, Nat.two_pow_pos y⟩, ⟨y, by omega⟩)
    obtain ⟨vp, _, _⟩ := htouch b0 (by simp [b0])
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) vp.1.2)
  refine ⟨hpos,
    fun aIdx lane => htouch _ (by simp),
    fun jIdx lane => htouch _ (by simp; omega)⟩

/-! ## Section 2: Generic Binary Routing Tree & Atomic Wire Concatenation Engine -/

private def treeNumNodes (h : ℕ) : ℕ := 2 ^ (h + 1) - 1

private def treeNumInt (h : ℕ) : ℕ := 2 ^ h - 1

private def treeNodeAt (h : ℕ) (leaf : Fin (2 ^ h)) (lev : Fin (h + 1)) : Fin (treeNumNodes h) :=
  ⟨2 ^ lev.1 + leaf.1 / 2 ^ (h - lev.1) - 1, by
    dsimp only [treeNumNodes]
    have hdiv : leaf.1 / 2 ^ (h - lev.1) < 2 ^ lev.1 := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ lev.2)]
      exact leaf.2
    have hpow : 2 ^ lev.1 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ lev.2)
    have h2 : 2 ^ lev.1 + 2 ^ lev.1 ≤ 2 ^ (h + 1) := by rw [pow_succ]; omega
    have h1 : 1 ≤ 2 ^ lev.1 := Nat.one_le_two_pow
    omega⟩

private def treeEdgeSrc (h : ℕ) (e : Fin (treeNumInt h) × Bool) : Fin (treeNumNodes h) :=
  ⟨e.1.1, by
    dsimp only [treeNumNodes, treeNumInt] at *
    have h1 : 2 ^ h ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ h)
    omega⟩

private def treeEdgeDst (h : ℕ) (e : Fin (treeNumInt h) × Bool) : Fin (treeNumNodes h) :=
  ⟨2 * e.1.1 + 1 + if e.2 then 1 else 0, by
    have hlt : e.1.1 < 2 ^ h - 1 := e.1.2
    dsimp only [treeNumNodes]
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    rw [pow_succ]; split_ifs <;> omega⟩

private lemma treeEdgeSrc_ne_dst (h : ℕ) (e : Fin (treeNumInt h) × Bool) :
    treeEdgeSrc h e ≠ treeEdgeDst h e := by
  intro heq
  have := congrArg Fin.val heq
  dsimp only [treeEdgeSrc, treeEdgeDst] at this
  split_ifs at this <;> omega

private def treeLeafNode (h : ℕ) (leaf : Fin (2 ^ h)) : Fin (treeNumNodes h) :=
  ⟨2 ^ h - 1 + leaf.1, by
    dsimp only [treeNumNodes]; rw [pow_succ]
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow; have := leaf.2; omega⟩

private lemma treeNodeAt_zero (h : ℕ) (leaf : Fin (2 ^ h)) :
    treeNodeAt h leaf ⟨0, Nat.zero_lt_succ h⟩ = ⟨0, by dsimp only [treeNumNodes]; have : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow; omega⟩ := by
  apply Fin.ext; dsimp only [treeNodeAt]; rw [pow_zero, Nat.sub_zero, Nat.div_eq_of_lt leaf.2]; rfl

private lemma treeNodeAt_last (h : ℕ) (leaf : Fin (2 ^ h)) :
    treeNodeAt h leaf ⟨h, Nat.lt_succ_self h⟩ = treeLeafNode h leaf := by
  apply Fin.ext; dsimp only [treeNodeAt, treeLeafNode]
  rw [Nat.sub_self, pow_zero, Nat.div_one]
  have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; omega

private def treeStepEdge (h : ℕ) (leaf : Fin (2 ^ h)) (lev : Fin h) :
    Fin (treeNumInt h) × Bool :=
  (⟨(treeNodeAt h leaf ⟨lev.1, Nat.lt_succ_of_lt lev.2⟩).1, by
    dsimp only [treeNodeAt, treeNumInt]
    have hdiv : leaf.1 / 2 ^ (h - lev.1) < 2 ^ lev.1 := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt lev.2)]; exact leaf.2
    have hpow : 2 ^ (lev.1 + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) lev.2
    rw [pow_succ] at hpow
    have h1 : 1 ≤ 2 ^ lev.1 := Nat.one_le_two_pow
    omega⟩,
   decide ((leaf.1 / 2 ^ (h - (lev.1 + 1))) % 2 = 1))

private lemma treeStepEdge_src_dst (h : ℕ) (leaf : Fin (2 ^ h)) (lev : Fin h) :
    treeEdgeSrc h (treeStepEdge h leaf lev) = treeNodeAt h leaf ⟨lev.1, Nat.lt_succ_of_lt lev.2⟩ ∧
    treeEdgeDst h (treeStepEdge h leaf lev) = treeNodeAt h leaf ⟨lev.1 + 1, Nat.succ_lt_succ lev.2⟩ := by
  refine ⟨Fin.ext rfl, Fin.ext ?_⟩
  dsimp only [treeEdgeDst, treeStepEdge, treeNodeAt]
  set q := leaf.1 / 2 ^ (h - (lev.1 + 1))
  have hq_div : leaf.1 / 2 ^ (h - lev.1) = q / 2 := by
    have hexp : h - lev.1 = (h - (lev.1 + 1)) + 1 := by omega
    rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul]
  have h1 : 1 ≤ 2 ^ lev.1 := Nat.one_le_two_pow
  have hdm := Nat.div_add_mod q 2
  rw [hq_div]
  change 2 * (2 ^ lev.1 + q / 2 - 1) + 1 + (if decide (q % 2 = 1) = true then 1 else 0) =
    2 ^ (lev.1 + 1) + q - 1
  rw [pow_succ]
  split_ifs with hcond
  · rw [decide_eq_true_eq] at hcond; omega
  · rw [decide_eq_true_eq] at hcond; omega

private lemma tree_node_degree (h : ℕ) (m : Fin (treeNumNodes h)) :
    (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeSrc h e = m).card +
    (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeDst h e = m).card ≤
    (if m.1 < treeNumInt h then 2 else 0) + (if m.1 = 0 then 0 else 1) := by
  have hsrc : (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeSrc h e = m).card ≤
      if m.1 < treeNumInt h then 2 else 0 := by
    by_cases hm : m.1 < treeNumInt h
    · rw [if_pos hm]
      have hsub : (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeSrc h e = m) ⊆
          {(⟨m.1, hm⟩, false), (⟨m.1, hm⟩, true)} := by
        intro e he
        rw [Finset.mem_filter] at he
        have he1 : e.1 = ⟨m.1, hm⟩ := Fin.ext (show e.1.1 = m.1 from congrArg Fin.val he.2)
        cases h2 : e.2 <;> simp [Prod.ext_iff, he1, h2]
      exact le_trans (Finset.card_le_card hsub) (by exact Finset.card_le_two)
    · rw [if_neg hm]
      have hemp : (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeSrc h e = m) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq; exact hm (congrArg Fin.val heq ▸ e.1.2)
      rw [hemp]; simp
  have hdst : (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeDst h e = m).card ≤
      if m.1 = 0 then 0 else 1 := by
    by_cases hm0 : m.1 = 0
    · rw [if_pos hm0]
      have hemp : (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeDst h e = m) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq; have h := congrArg Fin.val heq; dsimp only [treeEdgeDst] at h; split_ifs at h <;> omega
      rw [hemp]; simp
    · rw [if_neg hm0]
      refine Finset.card_le_one.mpr ?_
      intro e₁ he₁ e₂ he₂
      rw [Finset.mem_filter] at he₁ he₂
      have h1 := congrArg Fin.val he₁.2; have h2 := congrArg Fin.val he₂.2
      rcases e₁ with ⟨p₁, b₁⟩; rcases e₂ with ⟨p₂, b₂⟩
      cases b₁ <;> cases b₂
      · have h1' : 2 * p₁.1 + 1 = m.1 := by simpa [treeEdgeDst] using h1
        have h2' : 2 * p₂.1 + 1 = m.1 := by simpa [treeEdgeDst] using h2
        exact Prod.ext (Fin.ext (by linarith)) rfl
      · have h1' : 2 * p₁.1 + 1 = m.1 := by simpa [treeEdgeDst] using h1
        have h2' : 2 * p₂.1 + 1 + 1 = m.1 := by simpa [treeEdgeDst] using h2
        clear h1 h2; omega
      · have h1' : 2 * p₁.1 + 1 + 1 = m.1 := by simpa [treeEdgeDst] using h1
        have h2' : 2 * p₂.1 + 1 = m.1 := by simpa [treeEdgeDst] using h2
        clear h1 h2; omega
      · have h1' : 2 * p₁.1 + 1 + 1 = m.1 := by simpa [treeEdgeDst] using h1
        have h2' : 2 * p₂.1 + 1 + 1 = m.1 := by simpa [treeEdgeDst] using h2
        exact Prod.ext (Fin.ext (by linarith)) rfl
  exact Nat.add_le_add hsrc hdst

/-- Generic atomic outer-wire concatenation on `(Fin E_out, Fin μ_out → Bool)`. -/
private def concatWidth {A : Type} [Fintype A] {E_out μ_out : ℕ}
    (hostEdge : A → Fin E_out) (srcBlk : A → (Fin μ_out → Bool)) (w : A → ℕ)
    (e' : Fin E_out) (x' : Fin μ_out → Bool) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun a : A => hostEdge a = e' ∧ srcBlk a = x'), w a

private noncomputable def concatOff {A : Type} [Fintype A] {E_out μ_out : ℕ}
    (hostEdge : A → Fin E_out) (srcBlk : A → (Fin μ_out → Bool)) (w : A → ℕ)
    (a : A) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b : A =>
      hostEdge b = hostEdge a ∧ srcBlk b = srcBlk a ∧
      (Fintype.equivFin A b).1 < (Fintype.equivFin A a).1), w b

private lemma concatOff_add_le {A : Type} [Fintype A] {E_out μ_out : ℕ}
    (hostEdge : A → Fin E_out) (srcBlk : A → (Fin μ_out → Bool)) (w : A → ℕ) (a : A) :
    concatOff hostEdge srcBlk w a + w a ≤
      concatWidth hostEdge srcBlk w (hostEdge a) (srcBlk a) := by
  unfold concatOff concatWidth
  set S := Finset.univ.filter (fun b : A =>
    hostEdge b = hostEdge a ∧ srcBlk b = srcBlk a ∧
    (Fintype.equivFin A b).1 < (Fintype.equivFin A a).1)
  have hnotmem : a ∉ S := by simp [S]
  have hsub : insert a S ⊆ Finset.univ.filter (fun b : A => hostEdge b = hostEdge a ∧ srcBlk b = srcBlk a) := by
    intro b hb
    rw [Finset.mem_insert] at hb; rw [Finset.mem_filter]
    rcases hb with rfl | hb
    · exact ⟨Finset.mem_univ _, rfl, rfl⟩
    · rw [Finset.mem_filter] at hb; exact ⟨Finset.mem_univ _, hb.2.1, hb.2.2.1⟩
  calc (∑ b ∈ S, w b) + w a = ∑ b ∈ insert a S, w b := by rw [Finset.sum_insert hnotmem, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private lemma concatOff_disjoint {A : Type} [Fintype A] {E_out μ_out : ℕ}
    (hostEdge : A → Fin E_out) (srcBlk : A → (Fin μ_out → Bool)) (w : A → ℕ)
    (a₁ a₂ : A) (he : hostEdge a₁ = hostEdge a₂) (hx : srcBlk a₁ = srcBlk a₂)
    (b₁ : Fin (w a₁)) (b₂ : Fin (w a₂))
    (hoff : concatOff hostEdge srcBlk w a₁ + b₁.1 = concatOff hostEdge srcBlk w a₂ + b₂.1) :
    a₁ = a₂ ∧ b₁.1 = b₂.1 := by
  have hlt_le : ∀ x y : A, hostEdge x = hostEdge y → srcBlk x = srcBlk y →
      (Fintype.equivFin A x).1 < (Fintype.equivFin A y).1 →
      concatOff hostEdge srcBlk w x + w x ≤ concatOff hostEdge srcBlk w y := by
    intro x y hex hxy hlt
    unfold concatOff
    set Sx := Finset.univ.filter (fun b : A =>
      hostEdge b = hostEdge x ∧ srcBlk b = srcBlk x ∧ (Fintype.equivFin A b).1 < (Fintype.equivFin A x).1)
    have hnm : x ∉ Sx := by simp [Sx]
    have hsub : insert x Sx ⊆ Finset.univ.filter (fun b : A =>
        hostEdge b = hostEdge y ∧ srcBlk b = srcBlk y ∧ (Fintype.equivFin A b).1 < (Fintype.equivFin A y).1) := by
      intro b hb
      rw [Finset.mem_insert] at hb; rw [Finset.mem_filter]
      rcases hb with rfl | hb
      · exact ⟨Finset.mem_univ _, hex, hxy, hlt⟩
      · rw [Finset.mem_filter] at hb
        exact ⟨Finset.mem_univ _, hb.2.1.trans hex, hb.2.2.1.trans hxy, lt_trans hb.2.2.2 hlt⟩
    calc (∑ b ∈ Sx, w b) + w x = ∑ b ∈ insert x Sx, w b := by rw [Finset.sum_insert hnm, add_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  rcases lt_trichotomy (Fintype.equivFin A a₁).1 (Fintype.equivFin A a₂).1 with hlt | heq | hgt
  · have := hlt_le a₁ a₂ he hx hlt; have := b₁.2; omega
  · have ha : a₁ = a₂ := (Fintype.equivFin A).injective (Fin.ext heq)
    subst ha; exact ⟨rfl, by omega⟩
  · have := hlt_le a₂ a₁ he.symm hx.symm hgt; have := b₂.2; omega

private noncomputable def concatEquiv {A : Type} [Fintype A] {E_out μ_out : ℕ}
    (hostEdge : A → Fin E_out) (srcBlk : A → (Fin μ_out → Bool)) (w : A → ℕ)
    (e' : Fin E_out) (x' : Fin μ_out → Bool) :
    (Σ a : { a : A // hostEdge a = e' ∧ srcBlk a = x' }, Fin (w a.1)) ≃
      Fin (concatWidth hostEdge srcBlk w e' x') := by
  let f : (Σ a : { a : A // hostEdge a = e' ∧ srcBlk a = x' }, Fin (w a.1)) →
      Fin (concatWidth hostEdge srcBlk w e' x') :=
    fun p => ⟨concatOff hostEdge srcBlk w p.1.1 + p.2.1, by
      have h := concatOff_add_le hostEdge srcBlk w p.1.1
      rw [p.1.2.1, p.1.2.2] at h; have := p.2.2; omega⟩
  have hinj : Function.Injective f := by
    intro p₁ p₂ h
    have hv := congrArg Fin.val h
    have ⟨ha, hb⟩ := concatOff_disjoint hostEdge srcBlk w p₁.1.1 p₂.1.1
      (p₁.1.2.1.trans p₂.1.2.1.symm) (p₁.1.2.2.trans p₂.1.2.2.symm) p₁.2 p₂.2 hv
    rcases p₁ with ⟨⟨a₁, h₁⟩, b₁⟩; rcases p₂ with ⟨⟨a₂, h₂⟩, b₂⟩
    dsimp only at ha hb; subst ha
    have : b₁ = b₂ := Fin.ext hb; subst this; rfl
  have hcard : Fintype.card (Σ a : { a : A // hostEdge a = e' ∧ srcBlk a = x' }, Fin (w a.1)) =
      Fintype.card (Fin (concatWidth hostEdge srcBlk w e' x')) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    unfold concatWidth
    rw [← Finset.sum_subtype (Finset.univ.filter (fun a : A => hostEdge a = e' ∧ srcBlk a = x'))
      (fun a => by simp)]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma concatEquiv_apply_val {A : Type} [Fintype A] {E_out μ_out : ℕ}
    (hostEdge : A → Fin E_out) (srcBlk : A → (Fin μ_out → Bool)) (w : A → ℕ)
    (e' : Fin E_out) (x' : Fin μ_out → Bool)
    (a : { a : A // hostEdge a = e' ∧ srcBlk a = x' }) (bit : Fin (w a.1)) :
    (concatEquiv hostEdge srcBlk w e' x' ⟨a, bit⟩).1 =
      concatOff hostEdge srcBlk w a.1 + bit.1 := rfl

private noncomputable def concatAssignEquiv {A : Type} [Fintype A] {E_out μ_out : ℕ}
    (hostEdge : A → Fin E_out) (srcBlk : A → (Fin μ_out → Bool)) (w : A → ℕ) :
    ((a : A) → Fin (w a) → Bool) ≃
      ((e' : Fin E_out) → (x' : Fin μ_out → Bool) → Fin (concatWidth hostEdge srcBlk w e' x') → Bool) where
  toFun atomA e' x' bit :=
    let p := (concatEquiv hostEdge srcBlk w e' x').symm bit
    atomA p.1.1 p.2
  invFun assign' a bit :=
    assign' (hostEdge a) (srcBlk a)
      (concatEquiv hostEdge srcBlk w (hostEdge a) (srcBlk a) ⟨⟨a, rfl, rfl⟩, bit⟩)
  left_inv atomA := by
    funext a bit; dsimp only; rw [Equiv.symm_apply_apply]
  right_inv assign' := by
    funext e' x' bit; dsimp only
    set p := (concatEquiv hostEdge srcBlk w e' x').symm bit
    have hrec : concatEquiv hostEdge srcBlk w e' x' p = bit := Equiv.apply_symm_apply _ _
    rcases p with ⟨⟨a, hae, hax⟩, b⟩
    dsimp only at hrec ⊢
    subst hae; subst hax
    exact congrArg (assign' (hostEdge a) (srcBlk a)) hrec

/-! ## Section 3a: Rotor Pruning, Port Classification, Relative-Code Symmetry, and Host Positions -/

private lemma nat_div_le_two_mul_div {u B : ℕ} (hu : 1 ≤ u) (huB : u ≤ B) (c : ℕ) :
    (c * B) / u ≤ 2 * c * (B / u) := by
  have h1 : 1 ≤ B / u := Nat.div_pos huB (by omega)
  have hB : B < 2 * u * (B / u) := by
    have hdm := Nat.div_add_mod B u
    have hmod : B % u < u := Nat.mod_lt B (by omega)
    nlinarith
  have hle : c * B ≤ (2 * c * (B / u)) * u := by
    calc c * B ≤ c * (2 * u * (B / u)) := Nat.mul_le_mul_left c (le_of_lt hB)
      _ = (2 * c * (B / u)) * u := by ring
  exact Nat.div_le_of_le_mul (by nlinarith)

private lemma pruneRotor {k : Type} [Field k] {y w₀ : ℕ} {C_rot : ℝ} {ζ : ℝ}
    (ℛ₀ : TensorNet k (2 ^ y * (y + 2 * w₀)))
    (htriv₀ : ℛ₀.isTrivalent)
    (heval₀ : ℛ₀.eval = tagFun k y w₀)
    (hsize₀ : (ℛ₀.size : ℝ) ≤ C_rot * (2 ^ y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ)
    (hpos₀ : 1 ≤ ℛ₀.numVerts)
    (hperm₀ : ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
      (π : Equiv.Perm (Fin (2 ^ y)))
      (inPay outPay : Fin (2 ^ y) → Fin w₀ → Fin u → Bool),
      (∑ intA : Fin ℛ₀.numIntEdges → Fin u → Bool,
        ∏ v : Fin ℛ₀.numVerts,
          ι (tensorPowFun u (ℛ₀.table v) fun p =>
            let pr := finProdFinEquiv.symm p
            Sum.casesOn (motive := fun _ => Bool) (ℛ₀.wire v pr.2)
              (fun ie => intA ie pr.1)
              (fun extBit =>
                let ep := finProdFinEquiv.symm extBit
                let aIdx : Fin (2 ^ y) := ep.1
                if h1 : ep.2.1 < y then Nat.testBit (π aIdx).1 ep.2.1
                else if h2 : ep.2.1 < y + w₀ then
                  inPay aIdx ⟨ep.2.1 - y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ pr.1
                else
                  outPay aIdx ⟨ep.2.1 - (y + w₀),
                    Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
                      (Nat.lt_of_lt_of_eq ep.2.2
                        ((congrArg (y + ·) (Nat.two_mul w₀)).trans
                          (Nat.add_assoc y w₀ w₀).symm))⟩ pr.1))) =
        if ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀) (q : Fin u),
            outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0) :
    ∃ ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)),
      ℛ.isTrivalent ∧
      ℛ.eval = tagFun k y w₀ ∧
      (ℛ.size : ℝ) ≤ C_rot * (2 ^ y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ ∧
      1 ≤ ℛ.numVerts ∧
      (∀ ie : Fin ℛ.numIntEdges, ∃ (v : Fin ℛ.numVerts) (p : Fin (ℛ.deg v)), ℛ.wire v p = Sum.inl ie) ∧
      ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
        (π : Equiv.Perm (Fin (2 ^ y)))
        (inPay outPay : Fin (2 ^ y) → Fin w₀ → Fin u → Bool),
        (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
          ∏ v : Fin ℛ.numVerts,
            ι (∏ q : Fin u, ℛ.table v fun p =>
              Sum.casesOn (motive := fun _ => Bool) (ℛ.wire v p)
                (fun ie => intA ie q)
                (fun extBit =>
                  let ep := finProdFinEquiv.symm extBit
                  let aIdx : Fin (2 ^ y) := ep.1
                  if h1 : ep.2.1 < y then Nat.testBit (π aIdx).1 ep.2.1
                  else if h2 : ep.2.1 < y + w₀ then
                    inPay aIdx ⟨ep.2.1 - y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
                  else
                    outPay aIdx ⟨ep.2.1 - (y + w₀),
                      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
                        (Nat.lt_of_lt_of_eq ep.2.2
                          ((congrArg (y + ·) (Nat.two_mul w₀)).trans
                            (Nat.add_assoc y w₀ w₀).symm))⟩ q))) =
          if ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀) (q : Fin u),
              outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0 := by
  let touching : Finset (Fin ℛ₀.numIntEdges) :=
    Finset.univ.filter fun ie => ∃ (v : Fin ℛ₀.numVerts) (p : Fin (ℛ₀.deg v)), ℛ₀.wire v p = Sum.inl ie
  let eTouch : { ie : Fin ℛ₀.numIntEdges // ie ∈ touching } ≃ Fin touching.card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe touching))
  let N₀ : ℕ := ℛ₀.numIntEdges - touching.card
  let wireNew (v : Fin ℛ₀.numVerts) (p : Fin (ℛ₀.deg v)) :
      Fin touching.card ⊕ Fin (2 ^ y * (y + 2 * w₀)) :=
    match h : ℛ₀.wire v p with
    | Sum.inl ie => Sum.inl (eTouch ⟨ie, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, p, h⟩⟩)
    | Sum.inr b => Sum.inr b
  have hwire_inl : ∀ v p ie', wireNew v p = Sum.inl ie' ↔ ℛ₀.wire v p = Sum.inl (eTouch.symm ie').1 := by
    intro v p ie'; dsimp only [wireNew]
    split
    · rename_i ie h; simp only [Sum.inl.injEq]; constructor
      · intro heq; rw [← heq, Equiv.symm_apply_apply]; exact h
      · intro heq; rw [h] at heq; cases heq; exact Equiv.apply_symm_apply _ _
    · rename_i b h; simp [h]
  have hwire_inr : ∀ v p b, wireNew v p = Sum.inr b ↔ ℛ₀.wire v p = Sum.inr b := by
    intro v p b; dsimp only [wireNew]
    split
    · rename_i ie h; simp [h]
    · rename_i b' h; simp [h]
  let ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)) := {
    numVerts := ℛ₀.numVerts
    numIntEdges := touching.card
    deg := ℛ₀.deg
    wire := wireNew
    int_deg_le_two := fun ie' => by
      have heq : (Finset.univ.filter fun vp : Σ v : Fin ℛ₀.numVerts, Fin (ℛ₀.deg v) =>
          wireNew vp.1 vp.2 = Sum.inl ie') =
          (Finset.univ.filter fun vp : Σ v : Fin ℛ₀.numVerts, Fin (ℛ₀.deg v) =>
          ℛ₀.wire vp.1 vp.2 = Sum.inl (eTouch.symm ie').1) := by
        ext vp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hwire_inl vp.1 vp.2 ie'
      rw [heq]; exact ℛ₀.int_deg_le_two _
    ext_deg_le_one := fun b => by
      have heq : (Finset.univ.filter fun vp : Σ v : Fin ℛ₀.numVerts, Fin (ℛ₀.deg v) =>
          wireNew vp.1 vp.2 = Sum.inr b) =
          (Finset.univ.filter fun vp : Σ v : Fin ℛ₀.numVerts, Fin (ℛ₀.deg v) =>
          ℛ₀.wire vp.1 vp.2 = Sum.inr b) := by
        ext vp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hwire_inr vp.1 vp.2 b
      rw [heq]; exact ℛ₀.ext_deg_le_one b
    table := fun v a => if v.1 = 0 then (2 : k) ^ N₀ * ℛ₀.table v a else ℛ₀.table v a
  }
  have hcard_le : touching.card ≤ ℛ₀.numIntEdges := by
    calc touching.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = ℛ₀.numIntEdges := by simp
  have hsize : (ℛ.size : ℝ) ≤ C_rot * (2 ^ y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ := by
    have hle : ℛ.size ≤ ℛ₀.size := by simp only [TensorNet.size, ℛ]; omega
    exact le_trans (Nat.cast_le.mpr hle) hsize₀
  have htouch_all : ∀ ie : Fin ℛ.numIntEdges, ∃ (v : Fin ℛ.numVerts) (p : Fin (ℛ.deg v)), ℛ.wire v p = Sum.inl ie := by
    intro ie
    have hmem := (eTouch.symm ie).2
    rw [Finset.mem_filter] at hmem
    obtain ⟨v, p, hvp⟩ := hmem.2
    exact ⟨v, p, (hwire_inl v p ie).mpr hvp⟩
  have hsum_drop : ∀ {α R : Type} [Fintype α] [CommRing R] (f : (Fin ℛ.numIntEdges → α) → R),
      (∑ a₀ : Fin ℛ₀.numIntEdges → α, f (fun ie' => a₀ (eTouch.symm ie').1)) =
        ((Fintype.card α : R) ^ N₀) * (∑ a : Fin ℛ.numIntEdges → α, f a) := by
    intro α R _ _ f
    let splitEquiv : (Fin ℛ₀.numIntEdges → α) ≃
        (Fin ℛ.numIntEdges → α) × ({ ie : Fin ℛ₀.numIntEdges // ie ∉ touching } → α) :=
      { toFun := fun a₀ => (fun ie' => a₀ (eTouch.symm ie').1, fun ie => a₀ ie.1)
        invFun := fun pr ie =>
          if h : ie ∈ touching then pr.1 (eTouch ⟨ie, h⟩) else pr.2 ⟨ie, h⟩
        left_inv := fun a₀ => by
          funext ie; dsimp only; split_ifs with h
          · simp [Equiv.symm_apply_apply]
          · rfl
        right_inv := fun pr => by
          refine Prod.ext ?_ ?_
          · funext ie'; dsimp only; rw [dif_pos (eTouch.symm ie').2, Equiv.apply_symm_apply]
          · funext ie; dsimp only; rw [dif_neg ie.2] }
    rw [Fintype.sum_equiv splitEquiv (fun a₀ => f fun ie' => a₀ (eTouch.symm ie').1) (fun pr => f pr.1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hcard_not : Fintype.card { ie : Fin ℛ₀.numIntEdges // ie ∉ touching } = N₀ := by
      have h1 : Fintype.card { ie : Fin ℛ₀.numIntEdges // ie ∉ touching } =
          (Finset.univ.filter fun ie : Fin ℛ₀.numIntEdges => ie ∉ touching).card := Fintype.card_subtype _
      rw [h1, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_fun, hcard_not, Nat.cast_pow]
  have hprod_scale : ∀ {R : Type} [CommRing R] (c : R) (g : Fin ℛ₀.numVerts → R),
      (∏ v : Fin ℛ₀.numVerts, if v.1 = 0 then c * g v else g v) = c * ∏ v : Fin ℛ₀.numVerts, g v := by
    intro R _ c g
    let v₀ : Fin ℛ₀.numVerts := ⟨0, hpos₀⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
        ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ v₀)]
    have h0 : (if v₀.1 = 0 then c * g v₀ else g v₀) = c * g v₀ := if_pos rfl
    rw [h0, mul_assoc]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hne : v.1 ≠ 0 := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
    exact if_neg hne
  have heval : ℛ.eval = tagFun k y w₀ := by
    rw [← heval₀]; funext x
    unfold TensorNet.eval
    have hL : (∑ assign : Fin ℛ₀.numIntEdges → Bool,
        ∏ v : Fin ℛ₀.numVerts, ℛ₀.table v fun p => Sum.elim assign x (ℛ₀.wire v p)) =
        ((2 : k) ^ N₀) * ∑ assign : Fin ℛ.numIntEdges → Bool,
          ∏ v : Fin ℛ.numVerts, ℛ₀.table v fun p => Sum.elim assign x (ℛ.wire v p) := by
      have hcongr : ∀ assign : Fin ℛ₀.numIntEdges → Bool,
          (∏ v : Fin ℛ₀.numVerts, ℛ₀.table v fun p => Sum.elim assign x (ℛ₀.wire v p)) =
          (∏ v : Fin ℛ.numVerts, ℛ₀.table v fun p => Sum.elim (fun ie' => assign (eTouch.symm ie').1) x (ℛ.wire v p)) := by
        intro assign; refine Finset.prod_congr rfl fun v _ => congrArg (ℛ₀.table v) ?_
        funext p
        cases hw : ℛ₀.wire v p with
        | inl ie =>
          have hw' : ℛ.wire v p = Sum.inl (eTouch ⟨ie, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, p, hw⟩⟩) :=
            (hwire_inl v p _).mpr (by rw [Equiv.symm_apply_apply]; exact hw)
          rw [hw']; simp [Equiv.symm_apply_apply]
        | inr b =>
          have hw' : ℛ.wire v p = Sum.inr b := (hwire_inr v p b).mpr hw
          rw [hw']; rfl
      simp_rw [hcongr]
      have h := hsum_drop (α := Bool) (R := k) (fun a => ∏ v : Fin ℛ.numVerts, ℛ₀.table v fun p => Sum.elim a x (ℛ.wire v p))
      simpa only [Fintype.card_bool, Nat.cast_ofNat] using h
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun assign _ => ?_
    dsimp only [ℛ]
    exact hprod_scale ((2 : k) ^ N₀) (fun v => ℛ₀.table v fun p => Sum.elim assign x (ℛ.wire v p))
  refine ⟨ℛ, htriv₀, heval, hsize, hpos₀, htouch_all, ?_⟩
  intro K _ ι u hu π inPay outPay
  rw [← hperm₀ K ι u hu π inPay outPay]
  let extFn (extBit : Fin (2 ^ y * (y + 2 * w₀))) (q : Fin u) : Bool :=
    let ep := finProdFinEquiv.symm extBit
    let aIdx : Fin (2 ^ y) := ep.1
    if h1 : ep.2.1 < y then Nat.testBit (π aIdx).1 ep.2.1
    else if h2 : ep.2.1 < y + w₀ then
      inPay aIdx ⟨ep.2.1 - y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
    else
      outPay aIdx ⟨ep.2.1 - (y + w₀),
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
          (Nat.lt_of_lt_of_eq ep.2.2
            ((congrArg (y + ·) (Nat.two_mul w₀)).trans (Nat.add_assoc y w₀ w₀).symm))⟩ q
  have hL : (∑ intA : Fin ℛ₀.numIntEdges → Fin u → Bool,
      ∏ v : Fin ℛ₀.numVerts,
        ι (tensorPowFun u (ℛ₀.table v) fun p =>
          let pr := finProdFinEquiv.symm p
          Sum.casesOn (motive := fun _ => Bool) (ℛ₀.wire v pr.2)
            (fun ie => intA ie pr.1) (fun extBit => extFn extBit pr.1))) =
      ((2 : K) ^ (u * N₀)) * ∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
        ∏ v : Fin ℛ.numVerts,
          ι (∏ q : Fin u, ℛ₀.table v fun p =>
            Sum.casesOn (motive := fun _ => Bool) (ℛ.wire v p)
              (fun ie => intA ie q) (fun extBit => extFn extBit q)) := by
    have hcongr : ∀ intA : Fin ℛ₀.numIntEdges → Fin u → Bool,
        (∏ v : Fin ℛ₀.numVerts,
          ι (tensorPowFun u (ℛ₀.table v) fun p =>
            let pr := finProdFinEquiv.symm p
            Sum.casesOn (motive := fun _ => Bool) (ℛ₀.wire v pr.2)
              (fun ie => intA ie pr.1) (fun extBit => extFn extBit pr.1))) =
        (∏ v : Fin ℛ.numVerts,
          ι (∏ q : Fin u, ℛ₀.table v fun p =>
            Sum.casesOn (motive := fun _ => Bool) (ℛ.wire v p)
              (fun ie => intA (eTouch.symm ie).1 q) (fun extBit => extFn extBit q))) := by
      intro intA; refine Finset.prod_congr rfl fun v _ => congrArg ι ?_
      unfold tensorPowFun; refine Finset.prod_congr rfl fun q _ => congrArg (ℛ₀.table v) ?_
      funext p; dsimp only; rw [Equiv.symm_apply_apply]
      cases hw : ℛ₀.wire v p with
      | inl ie =>
        have hw' : ℛ.wire v p = Sum.inl (eTouch ⟨ie, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, p, hw⟩⟩) :=
          (hwire_inl v p _).mpr (by rw [Equiv.symm_apply_apply]; exact hw)
        rw [hw']; simp [Equiv.symm_apply_apply]
      | inr b =>
        have hw' : ℛ.wire v p = Sum.inr b := (hwire_inr v p b).mpr hw
        rw [hw']
    simp_rw [hcongr]
    have h := hsum_drop (α := Fin u → Bool) (R := K) (fun intA =>
      ∏ v : Fin ℛ.numVerts,
        ι (∏ q : Fin u, ℛ₀.table v fun p =>
          Sum.casesOn (motive := fun _ => Bool) (ℛ.wire v p)
            (fun ie => intA ie q) (fun extBit => extFn extBit q)))
    rw [h]
    congr 1
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun intA _ => ?_
  have hpow : ((2 : K) ^ (u * N₀)) = ι (((2 : k) ^ N₀) ^ u) := by
    rw [map_pow, map_pow, map_ofNat, ← pow_mul, mul_comm]
  rw [hpow, ← hprod_scale (ι (((2 : k) ^ N₀) ^ u))]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v.1 = 0
  · rw [if_pos hv]
    dsimp only [ℛ]; simp only [if_pos hv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, map_mul]
    rfl
  · rw [if_neg hv]; dsimp only [ℛ]; simp only [if_neg hv]; rfl

private noncomputable def inPayPort {k : Type} [Field k] {y w₀ : ℕ}
    (ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)))
    (huniq : ∀ (a : Fin (2 ^ y)) (lane : Fin w₀),
      ∃! vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v),
        ℛ.wire vp.1 vp.2 = Sum.inr (finProdFinEquiv (a, ⟨y + lane.1, by omega⟩)))
    (a : Fin (2 ^ y)) (lane : Fin w₀) : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v) :=
  (huniq a lane).choose

private noncomputable def outPayPort {k : Type} [Field k] {y w₀ : ℕ}
    (ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)))
    (huniq : ∀ (j : Fin (2 ^ y)) (lane : Fin w₀),
      ∃! vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v),
        ℛ.wire vp.1 vp.2 = Sum.inr (finProdFinEquiv (j, ⟨y + w₀ + lane.1, by omega⟩)))
    (j : Fin (2 ^ y)) (lane : Fin w₀) : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v) :=
  (huniq j lane).choose

private noncomputable def rotTouchVerts {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt) (ie : Fin ℛ.numIntEdges) : Finset (Fin ℛ.numVerts) :=
  Finset.univ.filter fun v => ∃ p : Fin (ℛ.deg v), ℛ.wire v p = Sum.inl ie

private lemma rotTouchVerts_card_bounds {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt)
    (htouch : ∀ ie : Fin ℛ.numIntEdges, ∃ v p, ℛ.wire v p = Sum.inl ie)
    (ie : Fin ℛ.numIntEdges) :
    1 ≤ (rotTouchVerts ℛ ie).card ∧ (rotTouchVerts ℛ ie).card ≤ 2 := by
  constructor
  · obtain ⟨v, p, hvp⟩ := htouch ie
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hvp⟩⟩
  · have himg : rotTouchVerts ℛ ie ⊆
        (Finset.univ.filter fun vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v) =>
          ℛ.wire vp.1 vp.2 = Sum.inl ie).image Sigma.fst := by
      intro v hv
      rw [rotTouchVerts, Finset.mem_filter] at hv
      obtain ⟨p, hp⟩ := hv.2
      exact Finset.mem_image.mpr ⟨⟨v, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    exact le_trans (Finset.card_le_card himg) (le_trans Finset.card_image_le (ℛ.int_deg_le_two ie))

private noncomputable def rotIntIsLocal {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt) (ie : Fin ℛ.numIntEdges) : Bool :=
  decide ((rotTouchVerts ℛ ie).card ≤ 1)

private noncomputable def rotIntV1 {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt)
    (htouch : ∀ ie : Fin ℛ.numIntEdges, ∃ v p, ℛ.wire v p = Sum.inl ie)
    (ie : Fin ℛ.numIntEdges) : Fin ℛ.numVerts :=
  (rotTouchVerts ℛ ie).min' (Finset.card_pos.mp (rotTouchVerts_card_bounds ℛ htouch ie).1)

private noncomputable def rotIntV2 {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt)
    (htouch : ∀ ie : Fin ℛ.numIntEdges, ∃ v p, ℛ.wire v p = Sum.inl ie)
    (ie : Fin ℛ.numIntEdges) : Fin ℛ.numVerts :=
  (rotTouchVerts ℛ ie).max' (Finset.card_pos.mp (rotTouchVerts_card_bounds ℛ htouch ie).1)

private lemma rotInt_local_owner {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt)
    (htouch : ∀ ie : Fin ℛ.numIntEdges, ∃ v p, ℛ.wire v p = Sum.inl ie)
    (ie : Fin ℛ.numIntEdges) (hloc : rotIntIsLocal ℛ ie = true)
    (v : Fin ℛ.numVerts) (p : Fin (ℛ.deg v)) (hp : ℛ.wire v p = Sum.inl ie) :
    v = rotIntV1 ℛ htouch ie := by
  have hcard : (rotTouchVerts ℛ ie).card ≤ 1 := of_decide_eq_true hloc
  have hv1 : rotIntV1 ℛ htouch ie ∈ rotTouchVerts ℛ ie := Finset.min'_mem _ _
  have hv : v ∈ rotTouchVerts ℛ ie := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp⟩
  exact Finset.card_le_one.mp hcard v hv _ hv1

private lemma rotInt_outer_endpoints {k : Type} [Field k] {nExt : ℕ}
    (ℛ : TensorNet k nExt)
    (htouch : ∀ ie : Fin ℛ.numIntEdges, ∃ v p, ℛ.wire v p = Sum.inl ie)
    (ie : Fin ℛ.numIntEdges) (hloc : rotIntIsLocal ℛ ie = false) :
    rotIntV1 ℛ htouch ie < rotIntV2 ℛ htouch ie ∧
    (∃! p : Fin (ℛ.deg (rotIntV1 ℛ htouch ie)), ℛ.wire (rotIntV1 ℛ htouch ie) p = Sum.inl ie) ∧
    (∃! p : Fin (ℛ.deg (rotIntV2 ℛ htouch ie)), ℛ.wire (rotIntV2 ℛ htouch ie) p = Sum.inl ie) ∧
    (∀ v p, ℛ.wire v p = Sum.inl ie → v = rotIntV1 ℛ htouch ie ∨ v = rotIntV2 ℛ htouch ie) := by
  have hb := rotTouchVerts_card_bounds ℛ htouch ie
  have hgt : ¬(rotTouchVerts ℛ ie).card ≤ 1 := by
    intro h; rw [rotIntIsLocal, decide_eq_true h] at hloc; exact Bool.false_ne_true hloc.symm
  have hcard2 : (rotTouchVerts ℛ ie).card = 2 := by omega
  have hv1_mem : rotIntV1 ℛ htouch ie ∈ rotTouchVerts ℛ ie := Finset.min'_mem _ _
  have hv2_mem : rotIntV2 ℛ htouch ie ∈ rotTouchVerts ℛ ie := Finset.max'_mem _ _
  have hle : rotIntV1 ℛ htouch ie ≤ rotIntV2 ℛ htouch ie := Finset.min'_le _ _ hv2_mem
  have hne : rotIntV1 ℛ htouch ie ≠ rotIntV2 ℛ htouch ie := by
    intro heq
    have hsub : rotTouchVerts ℛ ie ⊆ {rotIntV1 ℛ htouch ie} := by
      intro x hx
      rw [Finset.mem_singleton]
      exact le_antisymm (le_trans (Finset.le_max' _ _ hx) heq.symm.le) (Finset.min'_le _ _ hx)
    have := Finset.card_le_card hsub; simp at this; omega
  have hlt : rotIntV1 ℛ htouch ie < rotIntV2 ℛ htouch ie := lt_of_le_of_ne hle hne
  have heq_pair : rotTouchVerts ℛ ie = {rotIntV1 ℛ htouch ie, rotIntV2 ℛ htouch ie} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hne, hcard2]
  have hmem1 := (Finset.mem_filter.mp hv1_mem).2
  have hmem2 := (Finset.mem_filter.mp hv2_mem).2
  obtain ⟨p1, hp1⟩ := hmem1; obtain ⟨p2, hp2⟩ := hmem2
  have huniq : ∀ v p p', ℛ.wire v p = Sum.inl ie → ℛ.wire v p' = Sum.inl ie → p = p' := by
    intro v p p' hp hp'
    by_contra hnep
    have hother : ∃ v' p'', v' ≠ v ∧ ℛ.wire v' p'' = Sum.inl ie := by
      by_cases hv : v = rotIntV1 ℛ htouch ie
      · exact ⟨rotIntV2 ℛ htouch ie, p2, hv ▸ hne.symm, hp2⟩
      · exact ⟨rotIntV1 ℛ htouch ie, p1, Ne.symm hv, hp1⟩
    obtain ⟨v', p'', hnev', hp''⟩ := hother
    let S : Finset (Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v)) := {⟨v, p⟩, ⟨v, p'⟩, ⟨v', p''⟩}
    have hcardS : S.card = 3 := by
      have h12 : (⟨v, p⟩ : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v)) ≠ ⟨v, p'⟩ := fun h => hnep (eq_of_heq (Sigma.mk.inj h).2)
      have h13 : (⟨v, p⟩ : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v)) ≠ ⟨v', p''⟩ := fun h => hnev' (Sigma.mk.inj h).1.symm
      have h23 : (⟨v, p'⟩ : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v)) ≠ ⟨v', p''⟩ := fun h => hnev' (Sigma.mk.inj h).1.symm
      simp [S, h12, h13, h23]
    have hsub : S ⊆ Finset.univ.filter fun vp : Σ v : Fin ℛ.numVerts, Fin (ℛ.deg v) => ℛ.wire vp.1 vp.2 = Sum.inl ie := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]; rcases hz with rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
    have := le_trans (Finset.card_le_card hsub) (ℛ.int_deg_le_two ie); omega
  refine ⟨hlt, ⟨p1, hp1, fun p hp => huniq _ _ _ hp hp1⟩,
    ⟨p2, hp2, fun p hp => huniq _ _ _ hp hp2⟩, fun v p hp => ?_⟩
  have hv : v ∈ rotTouchVerts ℛ ie := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp⟩
  rw [heq_pair, Finset.mem_insert, Finset.mem_singleton] at hv
  exact hv

/-! Relative codes, colony slots, and exact bit formulas -/

private abbrev K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
private abbrev colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p
private abbrev depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)
private abbrev prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)

private def applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
  if rc ≤ sMax then
    if rc ≤ j₁ then
      some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
    else none
  else
    let m := rc - (sMax + 1) + 2
    let d := Nat.log 2 m
    let q := m - 2 ^ d
    if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
      let j₂ := j₁ + d
      some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
    else none

private def relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
  if j₂ ≤ j₁ then j₁ - j₂
  else
    let d := j₂ - j₁
    let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
    (sMax + 1) + (2 ^ d + q - 2)

private lemma depth_prefix_colSlot {ϱ j p : ℕ} (hj : j ≤ ϱ) (hp : p < 2 ^ j) :
    depthOfSlot (colSlot j p) = j ∧ prefixOfSlot (colSlot j p) = p ∧ colSlot j p < 2 * 2 ^ ϱ := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hadd : colSlot j p + 1 = 2 ^ j + p := by dsimp only [colSlot]; omega
  have hlog : Nat.log 2 (2 ^ j + p) = j := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega))
    · exact Nat.le_log_of_pow_le (by omega) (by omega)
  have hpow : 2 ^ j ≤ 2 ^ ϱ := Nat.pow_le_pow_right (by omega) hj
  refine ⟨by dsimp only [depthOfSlot]; rw [hadd, hlog],
    by dsimp only [prefixOfSlot]; rw [hadd, hlog]; omega, by dsimp only [colSlot]; omega⟩

private lemma colSlot_depth_prefix {sl : ℕ} :
    colSlot (depthOfSlot sl) (prefixOfSlot sl) = sl ∧ prefixOfSlot sl < 2 ^ depthOfSlot sl := by
  have hle : 2 ^ Nat.log 2 (sl + 1) ≤ sl + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : sl + 1 < 2 ^ (Nat.log 2 (sl + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (sl + 1)
  have h1 : 1 ≤ 2 ^ Nat.log 2 (sl + 1) := Nat.one_le_two_pow
  rw [pow_succ] at hlt
  exact ⟨by dsimp only [colSlot, depthOfSlot, prefixOfSlot]; omega,
    by dsimp only [depthOfSlot, prefixOfSlot]; omega⟩

private lemma applyRelCode_symm {ϱ s j₁ p₁ τ_lo rc j₂ p₂ : ℕ}
    (hj₁ : j₁ ≤ ϱ) (hp₁ : p₁ < 2 ^ j₁) (hτ : τ_lo < 2 ^ ϱ)
    (hrc : applyRelCode ϱ s j₁ p₁ τ_lo rc = some (j₂, p₂)) :
    j₂ ≤ ϱ ∧ p₂ < 2 ^ j₂ ∧
    relCodeOf ϱ s j₂ j₁ p₁ τ_lo < K_rc s ∧
    applyRelCode ϱ s j₂ p₂ τ_lo (relCodeOf ϱ s j₂ j₁ p₁ τ_lo) = some (j₁, p₁) ∧
    relCodeOf ϱ s j₁ j₂ p₂ τ_lo = rc := by
  have hτ_shift : ∀ k, k ≤ ϱ → τ_lo >>> (ϱ - k) < 2 ^ k := by
    intro k hk
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.sub_add_cancel hk]; exact hτ
  unfold applyRelCode at hrc
  by_cases hrcs : rc ≤ s
  · rw [if_pos hrcs] at hrc
    by_cases hle : rc ≤ j₁
    · rw [if_pos hle] at hrc
      injection hrc with hpair
      have hj2_eq : j₂ = j₁ - rc := (Prod.mk.inj hpair).1.symm
      have hp2_eq : p₂ = (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc := (Prod.mk.inj hpair).2.symm
      subst hj2_eq; subst hp2_eq
      have hj2_le : j₁ - rc ≤ ϱ := le_trans (Nat.sub_le _ _) hj₁
      have hxor_lt : p₁ ^^^ (τ_lo >>> (ϱ - j₁)) < 2 ^ j₁ :=
        Nat.xor_lt_two_pow hp₁ (hτ_shift j₁ hj₁)
      have hp2_lt : (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc < 2 ^ (j₁ - rc) := by
        rw [Nat.shiftRight_eq_div_pow]
        refine Nat.div_lt_of_lt_mul ?_
        rw [← pow_add, Nat.add_sub_cancel' hle]; exact hxor_lt
      have hrel_fwd : relCodeOf ϱ s j₁ (j₁ - rc) ((p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc) τ_lo = rc := by
        unfold relCodeOf; rw [if_pos (Nat.sub_le _ _)]; omega
      by_cases hrc0 : rc = 0
      · subst hrc0
        simp only [Nat.sub_zero, Nat.shiftRight_zero] at *
        have hback : relCodeOf ϱ s j₁ j₁ p₁ τ_lo = 0 := by unfold relCodeOf; simp
        refine ⟨hj₁, hp2_lt, by rw [hback]; dsimp only [K_rc]; have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow; omega, ?_, hrel_fwd⟩
        rw [hback]; unfold applyRelCode
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.shiftRight_zero]
        congr 1; exact Prod.ext rfl (by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
      · have hd_pos : 1 ≤ rc := by omega
        have hj_not : ¬(j₁ ≤ j₁ - rc) := by omega
        set q := (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) % 2 ^ rc
        have hq_lt : q < 2 ^ rc := Nat.mod_lt _ (Nat.two_pow_pos rc)
        have hback : relCodeOf ϱ s (j₁ - rc) j₁ p₁ τ_lo = (s + 1) + (2 ^ rc + q - 2) := by
          unfold relCodeOf; rw [if_neg hj_not]
          have hd_eq : j₁ - (j₁ - rc) = rc := by omega
          simp only [hd_eq, q]
        have h2d : 2 ≤ 2 ^ rc := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ rc := Nat.pow_le_pow_right (by omega) hd_pos
        have hpow_le : 2 ^ (rc + 1) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hback_lt : relCodeOf ϱ s (j₁ - rc) j₁ p₁ τ_lo < K_rc s := by
          rw [hback]; dsimp only [K_rc]; rw [pow_succ] at hpow_le; omega
        refine ⟨hj2_le, hp2_lt, hback_lt, ?_, hrel_fwd⟩
        rw [hback]; unfold applyRelCode
        have hgt_s : ¬((s + 1) + (2 ^ rc + q - 2) ≤ s) := by omega
        rw [if_neg hgt_s]
        have hm_eq' : s + 1 + (2 ^ rc + q - 2) - (s + 1) = 2 ^ rc + q - 2 := Nat.add_sub_cancel_left _ _
        have hm_eq : 2 ^ rc + q - 2 + 2 = 2 ^ rc + q := by omega
        have hlog_m : Nat.log 2 (2 ^ rc + q) = rc := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega))
          · exact Nat.le_log_of_pow_le (by omega) (by omega)
        dsimp only
        rw [hm_eq', hm_eq, hlog_m, Nat.add_sub_cancel_left]
        have hcond : 1 ≤ rc ∧ rc ≤ s ∧ j₁ - rc + rc ≤ ϱ := ⟨hd_pos, hrcs, by omega⟩
        rw [if_pos hcond]
        have hj_eq : j₁ - rc + rc = j₁ := by omega
        rw [hj_eq]; congr 1; refine Prod.ext rfl ?_
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
        by_cases hi : i < rc
        · have hlt : ¬(rc ≤ i) := by omega
          simp only [decide_eq_false hlt, Bool.false_and, Bool.false_xor]
          dsimp only [q]
          rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_xor]
          cases Nat.testBit p₁ i <;> cases Nat.testBit (τ_lo >>> (ϱ - j₁)) i <;> rfl
        · have hge : rc ≤ i := by omega
          simp only [decide_eq_true hge, Bool.true_and]
          have hq_zero : Nat.testBit q i = false := by
            dsimp only [q]; rw [Nat.testBit_mod_two_pow, decide_eq_false hi, Bool.false_and]
          rw [hq_zero, Bool.xor_false, Nat.testBit_shiftRight, Nat.add_sub_of_le hge, Nat.testBit_xor]
          cases Nat.testBit p₁ i <;> cases Nat.testBit (τ_lo >>> (ϱ - j₁)) i <;> rfl
    · rw [if_neg hle] at hrc; cases hrc
  · rw [if_neg hrcs] at hrc
    set m := rc - (s + 1) + 2
    set d := Nat.log 2 m
    set q := m - 2 ^ d
    by_cases hcond : 1 ≤ d ∧ d ≤ s ∧ j₁ + d ≤ ϱ
    · rw [if_pos hcond] at hrc
      injection hrc with hpair
      have hj2_eq : j₂ = j₁ + d := (Prod.mk.inj hpair).1.symm
      have hp2_eq : p₂ = ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - (j₁ + d))) := (Prod.mk.inj hpair).2.symm
      subst hj2_eq; subst hp2_eq
      have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
      have h2d_le : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) m
      have hq_lt : q < 2 ^ d := by dsimp only [q]; rw [pow_succ] at hm_lt; omega
      have hshift_lt : p₁ <<< d < 2 ^ (j₁ + d) := by
        rw [Nat.shiftLeft_eq, pow_add]; exact Nat.mul_lt_mul_of_pos_right hp₁ (Nat.two_pow_pos d)
      have hq_lt2 : q < 2 ^ (j₁ + d) := lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by omega) (by omega))
      have hp2_lt : ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - (j₁ + d))) < 2 ^ (j₁ + d) :=
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hshift_lt hq_lt2) (hτ_shift (j₁ + d) hcond.2.2)
      have hback : relCodeOf ϱ s (j₁ + d) j₁ p₁ τ_lo = d := by
        unfold relCodeOf; rw [if_pos (by omega)]; omega
      have hback_lt : relCodeOf ϱ s (j₁ + d) j₁ p₁ τ_lo < K_rc s := by
        rw [hback]; dsimp only [K_rc]; have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow; omega
      have hmod_q : ((((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - (j₁ + d)))) ^^^ (τ_lo >>> (ϱ - (j₁ + d)))) % 2 ^ d = q := by
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow]
        by_cases hi : i < d
        · rw [decide_eq_true hi, Bool.true_and, Nat.testBit_xor, Nat.testBit_shiftLeft]
          have hge : ¬(d ≤ i) := by omega
          simp [hge]
        · rw [decide_eq_false hi, Bool.false_and]
          exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by omega) (by omega)))).symm
      have hrel_fwd : relCodeOf ϱ s j₁ (j₁ + d) (((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - (j₁ + d)))) τ_lo = rc := by
        unfold relCodeOf
        have hnot : ¬(j₁ + d ≤ j₁) := by omega
        rw [if_neg hnot]
        have hd_eq : j₁ + d - j₁ = d := by omega
        simp only [hd_eq, hmod_q]
        dsimp only [q, m] at *; omega
      refine ⟨hcond.2.2, hp2_lt, hback_lt, ?_, hrel_fwd⟩
      rw [hback]; unfold applyRelCode
      rw [if_pos hcond.2.1, if_pos (by omega)]
      congr 1; apply Prod.ext (by omega)
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft]
      have hge : d ≤ d + i := by omega
      have hq_zero : Nat.testBit q (d + i) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by omega) hge))
      simp [hge, hq_zero]
    · rw [if_neg hcond] at hrc; cases hrc

private def subCOfBad (ϱ e₁ e₂ j₁ p₁ τ_lo : ℕ) : ℕ :=
  if e₁ < e₂ then ((p₁ >>> (j₁ - (ϱ - e₁))) ^^^ (τ_lo >>> e₁)) % 2 ^ (e₂ - e₁) else 0

private lemma subCOfBad_lt (ϱ e₁ e₂ j₁ p₁ τ_lo : ℕ) :
    subCOfBad ϱ e₁ e₂ j₁ p₁ τ_lo < 2 ^ (e₂ - min e₁ e₂) := by
  unfold subCOfBad; split_ifs with h
  · have hmin : min e₁ e₂ = e₁ := min_eq_left (le_of_lt h)
    rw [hmin]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

private lemma subCOfBad_eq {ϱ e₁ e₂ j₁ bx₁ τ : ℕ}
    (he₁ : e₁ ≤ ϱ) (he₂ : e₂ ≤ ϱ) (hj₁_ge : ϱ - e₁ ≤ j₁) (hj₁_le : j₁ ≤ ϱ) :
    subCOfBad ϱ e₁ e₂ j₁ ((bx₁ >>> (ϱ - j₁)) % 2 ^ j₁) (τ % 2 ^ ϱ) =
      ((bx₁ ^^^ τ) >>> min e₁ e₂) % 2 ^ (e₂ - min e₁ e₂) := by
  unfold subCOfBad
  by_cases h : e₁ < e₂
  · rw [if_pos h, min_eq_left (le_of_lt h)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < e₂ - e₁
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
      simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
      have h1 : j₁ - (ϱ - e₁) + i < j₁ := by omega
      have h2 : e₁ + i < ϱ := by omega
      have h3 : ϱ - j₁ + (j₁ - (ϱ - e₁) + i) = e₁ + i := by omega
      rw [decide_eq_true h1, decide_eq_true h2, Bool.true_and, Bool.true_and, h3]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  · rw [if_neg h, min_eq_right (le_of_not_gt h), Nat.sub_self, pow_zero, Nat.mod_one]

private def ggPartner (ϱ e₁ e₂ p_lo₁ subC₁ τ_lo : ℕ) : ℕ × ℕ :=
  let eMin := min e₁ e₂
  let d₁ := e₁ - eMin
  let d₂ := e₂ - eMin
  let c_lo₁ := (p_lo₁ <<< d₁) ^^^ subC₁
  let c_lo₂ := c_lo₁ ^^^ ((τ_lo >>> eMin) % 2 ^ (ϱ - eMin))
  (c_lo₂ >>> d₂, c_lo₂ % 2 ^ d₂)

private lemma ggPartner_bounds {ϱ e₁ e₂ p_lo₁ subC₁ τ_lo : ℕ}
    (he₁ : e₁ ≤ ϱ) (he₂ : e₂ ≤ ϱ)
    (hp₁ : p_lo₁ < 2 ^ (ϱ - e₁)) (hs₁ : subC₁ < 2 ^ (e₁ - min e₁ e₂)) :
    (ggPartner ϱ e₁ e₂ p_lo₁ subC₁ τ_lo).1 < 2 ^ (ϱ - e₂) ∧
    (ggPartner ϱ e₁ e₂ p_lo₁ subC₁ τ_lo).2 < 2 ^ (e₂ - min e₁ e₂) := by
  dsimp only [ggPartner]
  set eMin := min e₁ e₂
  set d₁ := e₁ - eMin
  set d₂ := e₂ - eMin
  have h1 : p_lo₁ <<< d₁ < 2 ^ (ϱ - eMin) := by
    rw [Nat.shiftLeft_eq]
    have hexp : ϱ - eMin = (ϱ - e₁) + d₁ := by omega
    rw [hexp, pow_add]; exact Nat.mul_lt_mul_of_pos_right hp₁ (Nat.two_pow_pos d₁)
  have h2 : subC₁ < 2 ^ (ϱ - eMin) :=
    lt_of_lt_of_le hs₁ (Nat.pow_le_pow_right (by omega) (by omega))
  have hc1 : (p_lo₁ <<< d₁) ^^^ subC₁ < 2 ^ (ϱ - eMin) := Nat.xor_lt_two_pow h1 h2
  have hc2 : ((p_lo₁ <<< d₁) ^^^ subC₁) ^^^ ((τ_lo >>> eMin) % 2 ^ (ϱ - eMin)) < 2 ^ (ϱ - eMin) :=
    Nat.xor_lt_two_pow hc1 (Nat.mod_lt _ (Nat.two_pow_pos _))
  refine ⟨?_, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  rw [Nat.shiftRight_eq_div_pow]
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add]
  have hexp2 : d₂ + (ϱ - e₂) = ϱ - eMin := by omega
  rw [hexp2]; exact hc2

private lemma ggPartner_invol {ϱ e₁ e₂ p_lo₁ subC₁ τ_lo : ℕ}
    (hs₁ : subC₁ < 2 ^ (e₁ - min e₁ e₂)) :
    let pr := ggPartner ϱ e₁ e₂ p_lo₁ subC₁ τ_lo
    ggPartner ϱ e₂ e₁ pr.1 pr.2 τ_lo = (p_lo₁, subC₁) := by
  dsimp only [ggPartner]
  have hmin : min e₂ e₁ = min e₁ e₂ := min_comm e₂ e₁
  rw [hmin]
  set eMin := min e₁ e₂
  set d₁ := e₁ - eMin
  set d₂ := e₂ - eMin
  set c2 := ((p_lo₁ <<< d₁) ^^^ subC₁) ^^^ ((τ_lo >>> eMin) % 2 ^ (ϱ - eMin))
  have hrecomb : (c2 >>> d₂ <<< d₂) ^^^ (c2 % 2 ^ d₂) = c2 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    by_cases hi : i < d₂
    · have hge : ¬(d₂ ≤ i) := by omega
      simp [hi, hge]
    · have hge : d₂ ≤ i := by omega
      simp [hi, hge, Nat.testBit_shiftRight, Nat.add_sub_of_le hge]
  rw [hrecomb]
  have hcancel : c2 ^^^ ((τ_lo >>> eMin) % 2 ^ (ϱ - eMin)) = (p_lo₁ <<< d₁) ^^^ subC₁ := by
    dsimp only [c2]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hcancel]
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft]
    have hge : d₁ ≤ d₁ + i := by omega
    have hs0 : Nat.testBit subC₁ (d₁ + i) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hs₁ (Nat.pow_le_pow_right (by omega) hge))
    simp [hge, hs0]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < d₁
    · have hge : ¬(d₁ ≤ i) := by omega
      simp [hi, hge, Nat.testBit_xor, Nat.testBit_shiftLeft]
    · simp [hi]
      have hge : d₁ ≤ i := by omega
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hs₁ (Nat.pow_le_pow_right (by omega) hge))

private lemma ggPartner_eq_bx {ϱ e₁ e₂ bx₁ τ : ℕ}
    (he₁ : e₁ ≤ ϱ) (he₂ : e₂ ≤ ϱ) :
    let eMin := min e₁ e₂
    let d₁ := e₁ - eMin
    let d₂ := e₂ - eMin
    ggPartner ϱ e₁ e₂ ((bx₁ >>> e₁) % 2 ^ (ϱ - e₁)) ((bx₁ >>> eMin) % 2 ^ d₁) (τ % 2 ^ ϱ) =
      (((bx₁ ^^^ τ) >>> e₂) % 2 ^ (ϱ - e₂), ((bx₁ ^^^ τ) >>> eMin) % 2 ^ d₂) := by
  dsimp only [ggPartner]
  set eMin := min e₁ e₂
  set d₁ := e₁ - eMin
  set d₂ := e₂ - eMin
  have hc1 : (((bx₁ >>> e₁) % 2 ^ (ϱ - e₁)) <<< d₁) ^^^ ((bx₁ >>> eMin) % 2 ^ d₁) =
      (bx₁ >>> eMin) % 2 ^ (ϱ - eMin) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < d₁
    · have hge : ¬(d₁ ≤ i) := by omega
      have hlt : i < ϱ - eMin := by omega
      simp [hi, hge, hlt]
    · have hge : d₁ ≤ i := by omega
      simp only [decide_eq_true hge, Bool.true_and, decide_eq_false hi, Bool.false_and, Bool.xor_false,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hi2 : i < ϱ - eMin
      · have h3 : i - d₁ < ϱ - e₁ := by omega
        have h4 : e₁ + (i - d₁) = eMin + i := by omega
        rw [decide_eq_true hi2, decide_eq_true h3, Bool.true_and, Bool.true_and, h4]
      · have h3 : ¬(i - d₁ < ϱ - e₁) := by omega
        rw [decide_eq_false hi2, decide_eq_false h3, Bool.false_and, Bool.false_and]
  have hc2 : ((bx₁ >>> eMin) % 2 ^ (ϱ - eMin)) ^^^ (((τ % 2 ^ ϱ) >>> eMin) % 2 ^ (ϱ - eMin)) =
      ((bx₁ ^^^ τ) >>> eMin) % 2 ^ (ϱ - eMin) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hi : i < ϱ - eMin
    · have h2 : eMin + i < ϱ := by omega
      simp [hi, h2]
    · simp [hi]
  rw [hc1, hc2]
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases hi : i < ϱ - e₂
    · have h1 : d₂ + i < ϱ - eMin := by omega
      have h2 : eMin + (d₂ + i) = e₂ + i := by omega
      rw [decide_eq_true hi, decide_eq_true h1, Bool.true_and, Bool.true_and, h2]
    · have h1 : ¬(d₂ + i < ϱ - eMin) := by omega
      rw [decide_eq_false hi, decide_eq_false h1, Bool.false_and, Bool.false_and]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases hi : i < d₂
    · have h1 : i < ϱ - eMin := by omega
      rw [decide_eq_true hi, decide_eq_true h1, Bool.true_and, Bool.true_and]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-! Local slot & host position bijection -/

private inductive LocalSlot (r Y nV h_row y h_rc h_bad : ℕ) where
  | colSlot (sl : Fin (2 * r))
  | zeroAct (i' : Fin r)
  | inTerm  (p_lo : Fin r) (a : Fin Y)
  | outTerm (p_lo : Fin r) (j : Fin Y)
  | rotVert (p_lo : Fin r) (rv : Fin nV)
  | inRowT  (p_lo : Fin r) (a : Fin Y) (m : Fin (treeNumNodes h_row))
  | outRowT (p_lo : Fin r) (j : Fin Y) (m : Fin (treeNumNodes h_row))
  | contUpT (p_lo : Fin r) (cIdx : Fin Y) (m : Fin (treeNumNodes y))
  | contLoT (p_lo : Fin r) (cIdx : Fin Y) (m : Fin (treeNumNodes h_rc))
  | badTree (sl : Fin (2 * r)) (m : Fin (treeNumNodes h_bad))
  deriving DecidableEq

private abbrev cHRes (Y nV h_row y h_rc h_bad : ℕ) : ℕ :=
  2 + 1 + 2 * Y + nV + 2 * Y * treeNumNodes h_row +
    Y * treeNumNodes y + Y * treeNumNodes h_rc + 2 * treeNumNodes h_bad

private def localSlotSumEquiv (r Y nV h_row y h_rc h_bad : ℕ) :
    LocalSlot r Y nV h_row y h_rc h_bad ≃
      (Fin (2 * r) ⊕ Fin r ⊕ (Fin r × Fin Y) ⊕ (Fin r × Fin Y) ⊕ (Fin r × Fin nV) ⊕
       ((Fin r × Fin Y) × Fin (treeNumNodes h_row)) ⊕
       ((Fin r × Fin Y) × Fin (treeNumNodes h_row)) ⊕
       ((Fin r × Fin Y) × Fin (treeNumNodes y)) ⊕
       ((Fin r × Fin Y) × Fin (treeNumNodes h_rc)) ⊕
       (Fin (2 * r) × Fin (treeNumNodes h_bad))) where
  toFun
    | .colSlot sl => Sum.inl sl
    | .zeroAct i' => Sum.inr (Sum.inl i')
    | .inTerm p a => Sum.inr (Sum.inr (Sum.inl (p, a)))
    | .outTerm p j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, j))))
    | .rotVert p rv => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, rv)))))
    | .inRowT p a m => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((p, a), m))))))
    | .outRowT p j m => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((p, j), m)))))))
    | .contUpT p c m => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((p, c), m))))))))
    | .contLoT p c m => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((p, c), m)))))))))
    | .badTree sl m => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (sl, m)))))))))
  invFun
    | Sum.inl sl => .colSlot sl
    | Sum.inr (Sum.inl i') => .zeroAct i'
    | Sum.inr (Sum.inr (Sum.inl (p, a))) => .inTerm p a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, j)))) => .outTerm p j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, rv))))) => .rotVert p rv
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((p, a), m)))))) => .inRowT p a m
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((p, j), m))))))) => .outRowT p j m
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((p, c), m)))))))) => .contUpT p c m
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((p, c), m))))))))) => .contLoT p c m
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (sl, m))))))))) => .badTree sl m
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with s | s | s | s | s | s | s | s | s | s <;> rfl

private instance instFintypeLocalSlot (r Y nV h_row y h_rc h_bad : ℕ) :
    Fintype (LocalSlot r Y nV h_row y h_rc h_bad) :=
  Fintype.ofEquiv _ (localSlotSumEquiv r Y nV h_row y h_rc h_bad).symm

private noncomputable def localSlotEquiv (r Y nV h_row y h_rc h_bad : ℕ) :
    LocalSlot r Y nV h_row y h_rc h_bad ≃ Fin (cHRes Y nV h_row y h_rc h_bad * r) :=
  (Fintype.equivFin _).trans (finCongr (by
    rw [Fintype.card_congr (localSlotSumEquiv r Y nV h_row y h_rc h_bad)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, cHRes]
    ring))

private noncomputable def posSlotEquiv (H r Y nV h_row y h_rc h_bad : ℕ) :
    Fin H × LocalSlot r Y nV h_row y h_rc h_bad ≃ Fin (cHRes Y nV h_row y h_rc h_bad * r * H) :=
  let M := cHRes Y nV h_row y h_rc h_bad * r
  let leq := localSlotEquiv r Y nV h_row y h_rc h_bad
  { toFun := fun pr =>
      ⟨pr.1.1 * M + (leq pr.2).1, by
        have h1 : (pr.1.1 + 1) * M ≤ H * M := Nat.mul_le_mul_right M pr.1.2
        have h2 : pr.1.1 * M + (leq pr.2).1 < (pr.1.1 + 1) * M := by
          rw [Nat.succ_mul]; exact Nat.add_lt_add_left (leq pr.2).2 _
        rw [mul_comm M H]; exact lt_of_lt_of_le h2 h1⟩
    invFun := fun p =>
      (⟨p.1 / M, Nat.div_lt_of_lt_mul p.2⟩,
       leq.symm ⟨p.1 % M, Nat.mod_lt _ (by
         by_contra h0
         have hM0 : M = 0 := by omega
         have hp2 : p.1 < M * H := p.2
         rw [hM0, zero_mul] at hp2; omega)⟩)
    left_inv := fun pr => by
      have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (leq pr.2).2
      apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt (leq pr.2).2, add_zero]
      · dsimp only
        have hmod : (pr.1.1 * M + (leq pr.2).1) % M = (leq pr.2).1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (leq pr.2).2]
        have hfin : (⟨(pr.1.1 * M + (leq pr.2).1) % M, Nat.mod_lt _ hM⟩ : Fin M) = leq pr.2 := Fin.ext hmod
        convert Equiv.symm_apply_apply leq pr.2 using 2
    right_inv := fun p => by
      apply Fin.ext; dsimp only
      have hM : 0 < M := by
        by_contra h0; have hM0 : M = 0 := by omega
        have hp2 : p.1 < M * H := p.2
        rw [hM0, zero_mul] at hp2; omega
      rw [Equiv.apply_symm_apply]; dsimp only
      rw [mul_comm, Nat.div_add_mod] }

private lemma originPos_posSlotEquiv (H r Y nV h_row y h_rc h_bad : ℕ)
    (v : Fin H) (ls : LocalSlot r Y nV h_row y h_rc h_bad) :
    (⟨(posSlotEquiv H r Y nV h_row y h_rc h_bad (v, ls)).1 / (cHRes Y nV h_row y h_rc h_bad * r),
      Nat.div_lt_of_lt_mul (posSlotEquiv H r Y nV h_row y h_rc h_bad (v, ls)).2⟩ : Fin H) = v := by
  apply Fin.ext
  dsimp only [posSlotEquiv, Equiv.coe_fn_mk]
  set M := cHRes Y nV h_row y h_rc h_bad * r
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (localSlotEquiv r Y nV h_row y h_rc h_bad ls).2
  rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt (localSlotEquiv r Y nV h_row y h_rc h_bad ls).2, add_zero]

private def treeNodeLev (h : ℕ) (m : Fin (treeNumNodes h)) : Fin (h + 1) :=
  ⟨Nat.log 2 (m.1 + 1), Nat.lt_succ_iff.mpr (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by
    have := m.2; dsimp only [treeNumNodes] at this; have : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow; omega)))⟩

private lemma treeNodeLev_nodeAt (h : ℕ) (leaf : Fin (2 ^ h)) (lev : Fin (h + 1)) :
    treeNodeLev h (treeNodeAt h leaf lev) = lev := by
  apply Fin.ext
  dsimp only [treeNodeLev, treeNodeAt]
  have h1 : 1 ≤ 2 ^ lev.1 := Nat.one_le_two_pow
  have h0 : 0 ≤ leaf.1 / 2 ^ (h - lev.1) := Nat.zero_le _
  have hdiv : leaf.1 / 2 ^ (h - lev.1) < 2 ^ lev.1 := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ lev.2)]; exact leaf.2
  have hadd : 2 ^ lev.1 + leaf.1 / 2 ^ (h - lev.1) - 1 + 1 = 2 ^ lev.1 + leaf.1 / 2 ^ (h - lev.1) := by omega
  rw [hadd]
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega))
  · exact Nat.le_log_of_pow_le (by omega) (by omega)

private lemma treeNodeLev_eq_zero_iff (h : ℕ) (m : Fin (treeNumNodes h)) :
    (treeNodeLev h m).1 = 0 ↔ m.1 = 0 := by
  dsimp only [treeNodeLev]
  constructor
  · intro h0
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m.1 + 1)
    rw [h0] at hlt; simp at hlt; omega
  · intro hm; rw [hm]; simp

/-! ## Section 3b: Reset Context, Host Graph, Atomic Wires, and Cell Decomposition -/

private def scOf (Δ : ℕ) : ℕ := 64 * Nat.clog 2 (2 * Δ)
private def K1Of (Δ : ℕ) : ℕ := Δ * 2 ^ (scOf Δ / 2)
private def yOf (Δ : ℕ) : ℕ := Nat.clog 2 (16 * K1Of Δ + 2)
private def YOf (Δ : ℕ) : ℕ := 2 ^ yOf Δ
private def w0Of (a Δ : ℕ) : ℕ := (yOf Δ) ^ a
private def hRowOf (a Δ : ℕ) : ℕ := max 1 (Nat.clog 2 (w0Of a Δ))
private def hRcOf (Δ : ℕ) : ℕ := max 1 (Nat.clog 2 (K_rc (scOf Δ)))
private def hBadOf (Δ : ℕ) : ℕ := max 1 (Nat.clog 2 (Δ * K_rc (scOf Δ)))
private def WDetOf (Δ : ℕ) : ℕ := 2 * hBadOf Δ + yOf Δ + hRcOf Δ + 4
private def mFOf (a Δ : ℕ) : ℕ :=
  Nat.clog 2 (2 * (YOf Δ) ^ 2 * w0Of a Δ + 18 * WDetOf Δ * (K1Of Δ) ^ 2 + 1104 * WDetOf Δ + 1)
private def fExpOf (a Δ : ℕ) : ℕ := 8 * mFOf a Δ
private def FOf (a Δ : ℕ) : ℕ := 2 ^ fExpOf a Δ

private inductive HostEdgeRaw (ActPos OuterRotInt ContUpAtt Gg Bg Gb Bb Teth : Type)
    (r Y w₀ h_row y h_rc h_bad : ℕ) where
  | inRowRoot   (v : ActPos) (p_lo : Fin r) (a : Fin Y)
  | inRowTree   (v : ActPos) (p_lo : Fin r) (a : Fin Y) (e : Fin (treeNumInt h_row) × Bool)
  | inRowAtt    (v : ActPos) (p_lo : Fin r) (a : Fin Y) (lane : Fin w₀)
  | rotInt      (v : ActPos) (p_lo : Fin r) (ie : OuterRotInt)
  | outRowAtt   (v : ActPos) (p_lo : Fin r) (j : Fin Y) (lane : Fin w₀)
  | outRowTree  (v : ActPos) (p_lo : Fin r) (j : Fin Y) (e : Fin (treeNumInt h_row) × Bool)
  | outRowRoot  (v : ActPos) (p_lo : Fin r) (j : Fin Y)
  | contUpAtt   (d : ContUpAtt)
  | contUpTree  (v : ActPos) (p_lo : Fin r) (cIdx : Fin Y) (e : Fin (treeNumInt y) × Bool)
  | contBridge  (v : ActPos) (p_lo : Fin r) (cIdx : Fin Y)
  | contLoTree  (v : ActPos) (p_lo : Fin r) (cIdx : Fin Y) (e : Fin (treeNumInt h_rc) × Bool)
  | badTreeRoot (v : ActPos) (sl : Fin (2 * r))
  | badTreeEdge (v : ActPos) (sl : Fin (2 * r)) (e : Fin (treeNumInt h_bad) × Bool)
  | ggEdge      (d : Gg)
  | bgEdge      (d : Bg)
  | gbEdge      (d : Gb)
  | bbEdge      (d : Bb)
  | tethEdge    (d : Teth)

private def hostEdgeRawSumEquiv (ActPos OuterRotInt ContUpAtt Gg Bg Gb Bb Teth : Type)
    (r Y w₀ h_row y h_rc h_bad : ℕ) :
    HostEdgeRaw ActPos OuterRotInt ContUpAtt Gg Bg Gb Bb Teth r Y w₀ h_row y h_rc h_bad ≃
      ((((ActPos × Fin r × Fin Y) ⊕
         (ActPos × Fin r × Fin Y × (Fin (treeNumInt h_row) × Bool))) ⊕
        ((ActPos × Fin r × Fin Y × Fin w₀) ⊕
         (ActPos × Fin r × OuterRotInt))) ⊕
       (((ActPos × Fin r × Fin Y × Fin w₀) ⊕
         (ActPos × Fin r × Fin Y × (Fin (treeNumInt h_row) × Bool))) ⊕
        ((ActPos × Fin r × Fin Y) ⊕ ContUpAtt))) ⊕
      ((((ActPos × Fin r × Fin Y × (Fin (treeNumInt y) × Bool)) ⊕
         (ActPos × Fin r × Fin Y)) ⊕
        ((ActPos × Fin r × Fin Y × (Fin (treeNumInt h_rc) × Bool)) ⊕
         (ActPos × Fin (2 * r)))) ⊕
       (((ActPos × Fin (2 * r) × (Fin (treeNumInt h_bad) × Bool)) ⊕ (Gg ⊕ Bg)) ⊕
        ((Gb ⊕ Bb) ⊕ Teth))) where
  toFun
    | .inRowRoot v p a => Sum.inl (Sum.inl (Sum.inl (Sum.inl (v, p, a))))
    | .inRowTree v p a e => Sum.inl (Sum.inl (Sum.inl (Sum.inr (v, p, a, e))))
    | .inRowAtt v p a l => Sum.inl (Sum.inl (Sum.inr (Sum.inl (v, p, a, l))))
    | .rotInt v p ie => Sum.inl (Sum.inl (Sum.inr (Sum.inr (v, p, ie))))
    | .outRowAtt v p j l => Sum.inl (Sum.inr (Sum.inl (Sum.inl (v, p, j, l))))
    | .outRowTree v p j e => Sum.inl (Sum.inr (Sum.inl (Sum.inr (v, p, j, e))))
    | .outRowRoot v p j => Sum.inl (Sum.inr (Sum.inr (Sum.inl (v, p, j))))
    | .contUpAtt d => Sum.inl (Sum.inr (Sum.inr (Sum.inr d)))
    | .contUpTree v p c e => Sum.inr (Sum.inl (Sum.inl (Sum.inl (v, p, c, e))))
    | .contBridge v p c => Sum.inr (Sum.inl (Sum.inl (Sum.inr (v, p, c))))
    | .contLoTree v p c e => Sum.inr (Sum.inl (Sum.inr (Sum.inl (v, p, c, e))))
    | .badTreeRoot v sl => Sum.inr (Sum.inl (Sum.inr (Sum.inr (v, sl))))
    | .badTreeEdge v sl e => Sum.inr (Sum.inr (Sum.inl (Sum.inl (v, sl, e))))
    | .ggEdge d => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl d))))
    | .bgEdge d => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr d))))
    | .gbEdge d => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl d))))
    | .bbEdge d => Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr d))))
    | .tethEdge d => Sum.inr (Sum.inr (Sum.inr (Sum.inr d)))
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (v, p, a)))) => .inRowRoot v p a
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr (v, p, a, e)))) => .inRowTree v p a e
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl (v, p, a, l)))) => .inRowAtt v p a l
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (v, p, ie)))) => .rotInt v p ie
    | Sum.inl (Sum.inr (Sum.inl (Sum.inl (v, p, j, l)))) => .outRowAtt v p j l
    | Sum.inl (Sum.inr (Sum.inl (Sum.inr (v, p, j, e)))) => .outRowTree v p j e
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (v, p, j)))) => .outRowRoot v p j
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr d))) => .contUpAtt d
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl (v, p, c, e)))) => .contUpTree v p c e
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr (v, p, c)))) => .contBridge v p c
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (v, p, c, e)))) => .contLoTree v p c e
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (v, sl)))) => .badTreeRoot v sl
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (v, sl, e)))) => .badTreeEdge v sl e
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl d)))) => .ggEdge d
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr d)))) => .bgEdge d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl d)))) => .gbEdge d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr d)))) => .bbEdge d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr d))) => .tethEdge d
  left_inv h := by cases h <;> rfl
  right_inv s := by
    rcases s with (((s | s) | (s | s)) | ((s | s) | (s | s))) |
      (((s | s) | (s | s)) | ((s | (s | s)) | ((s | s) | s))) <;> rfl

private instance instFintypeHostEdgeRaw (ActPos OuterRotInt ContUpAtt Gg Bg Gb Bb Teth : Type)
    [Fintype ActPos] [Fintype OuterRotInt] [Fintype ContUpAtt]
    [Fintype Gg] [Fintype Bg] [Fintype Gb] [Fintype Bb] [Fintype Teth]
    (r Y w₀ h_row y h_rc h_bad : ℕ) :
    Fintype (HostEdgeRaw ActPos OuterRotInt ContUpAtt Gg Bg Gb Bb Teth r Y w₀ h_row y h_rc h_bad) :=
  Fintype.ofEquiv _ (hostEdgeRawSumEquiv ActPos OuterRotInt ContUpAtt Gg Bg Gb Bb Teth r Y w₀ h_row y h_rc h_bad).symm

private inductive AtomWireRaw (GoodBase OuterRotInt UnitWire TethInst : Type)
    (Y L w₀ h_row : ℕ) where
  | inRowRootW  (gb : GoodBase) (a : Fin Y) (l : Fin L) (lane : Fin w₀)
  | inRowTreeW  (gb : GoodBase) (a : Fin Y) (l : Fin L) (lane : Fin w₀) (lev : Fin h_row)
  | inRowAttW   (gb : GoodBase) (a : Fin Y) (l : Fin L) (lane : Fin w₀)
  | rotIntW     (gb : GoodBase) (l : Fin L) (ie : OuterRotInt)
  | outRowAttW  (gb : GoodBase) (j : Fin Y) (l : Fin L) (lane : Fin w₀)
  | outRowTreeW (gb : GoodBase) (j : Fin Y) (l : Fin L) (lane : Fin w₀) (lev : Fin h_row)
  | outRowRootW (gb : GoodBase) (j : Fin Y) (l : Fin L) (lane : Fin w₀)
  | unitW       (d : UnitWire)
  | tethW       (T : TethInst)

private def atomWireRawSumEquiv (GoodBase OuterRotInt UnitWire TethInst : Type)
    (Y L w₀ h_row : ℕ) :
    AtomWireRaw GoodBase OuterRotInt UnitWire TethInst Y L w₀ h_row ≃
      (((GoodBase × Fin Y × Fin L × Fin w₀) ⊕
        (GoodBase × Fin Y × Fin L × Fin w₀ × Fin h_row)) ⊕
       ((GoodBase × Fin Y × Fin L × Fin w₀) ⊕
        (GoodBase × Fin L × OuterRotInt))) ⊕
      (((GoodBase × Fin Y × Fin L × Fin w₀) ⊕
        (GoodBase × Fin Y × Fin L × Fin w₀ × Fin h_row)) ⊕
       ((GoodBase × Fin Y × Fin L × Fin w₀) ⊕
        (UnitWire ⊕ TethInst))) where
  toFun
    | .inRowRootW gb a l ln => Sum.inl (Sum.inl (Sum.inl (gb, a, l, ln)))
    | .inRowTreeW gb a l ln lev => Sum.inl (Sum.inl (Sum.inr (gb, a, l, ln, lev)))
    | .inRowAttW gb a l ln => Sum.inl (Sum.inr (Sum.inl (gb, a, l, ln)))
    | .rotIntW gb l ie => Sum.inl (Sum.inr (Sum.inr (gb, l, ie)))
    | .outRowAttW gb j l ln => Sum.inr (Sum.inl (Sum.inl (gb, j, l, ln)))
    | .outRowTreeW gb j l ln lev => Sum.inr (Sum.inl (Sum.inr (gb, j, l, ln, lev)))
    | .outRowRootW gb j l ln => Sum.inr (Sum.inr (Sum.inl (gb, j, l, ln)))
    | .unitW d => Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))
    | .tethW T => Sum.inr (Sum.inr (Sum.inr (Sum.inr T)))
  invFun
    | Sum.inl (Sum.inl (Sum.inl (gb, a, l, ln))) => .inRowRootW gb a l ln
    | Sum.inl (Sum.inl (Sum.inr (gb, a, l, ln, lev))) => .inRowTreeW gb a l ln lev
    | Sum.inl (Sum.inr (Sum.inl (gb, a, l, ln))) => .inRowAttW gb a l ln
    | Sum.inl (Sum.inr (Sum.inr (gb, l, ie))) => .rotIntW gb l ie
    | Sum.inr (Sum.inl (Sum.inl (gb, j, l, ln))) => .outRowAttW gb j l ln
    | Sum.inr (Sum.inl (Sum.inr (gb, j, l, ln, lev))) => .outRowTreeW gb j l ln lev
    | Sum.inr (Sum.inr (Sum.inl (gb, j, l, ln))) => .outRowRootW gb j l ln
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl d))) => .unitW d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr T))) => .tethW T
  left_inv w := by cases w <;> rfl
  right_inv s := by rcases s with ((s | s) | (s | s)) | ((s | s) | (s | (s | s))) <;> rfl

private instance instFintypeAtomWireRaw (GoodBase OuterRotInt UnitWire TethInst : Type)
    [Fintype GoodBase] [Fintype OuterRotInt] [Fintype UnitWire] [Fintype TethInst]
    (Y L w₀ h_row : ℕ) :
    Fintype (AtomWireRaw GoodBase OuterRotInt UnitWire TethInst Y L w₀ h_row) :=
  Fintype.ofEquiv _ (atomWireRawSumEquiv GoodBase OuterRotInt UnitWire TethInst Y L w₀ h_row).symm

/-- Packages all fixed parameters, hypotheses, and single-`idx` outputs of `halving_reset_prep`. -/
private structure ResetCtx (k : Type) [Field k] where
  ζ : ℝ
  a : ℕ
  C_rot : ℝ
  ha : 2 ≤ a
  hC_rot : 0 < C_rot
  Δ : ℕ
  hΔ : 1 ≤ Δ
  ℛ : TensorNet k (YOf Δ * (yOf Δ + 2 * w0Of a Δ))
  hℛ_triv : ℛ.isTrivalent
  hℛ_eval : ℛ.eval = tagFun k (yOf Δ) (w0Of a Δ)
  hℛ_size : (ℛ.size : ℝ) ≤ C_rot * (YOf Δ : ℝ) * (w0Of a Δ : ℝ) * (yOf Δ : ℝ) ^ ζ
  hℛ_pos : 1 ≤ ℛ.numVerts
  hℛ_touch : ∀ ie : Fin ℛ.numIntEdges, ∃ (v : Fin ℛ.numVerts) (p : Fin (ℛ.deg v)), ℛ.wire v p = Sum.inl ie
  hℛ_perm : ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
    (π : Equiv.Perm (Fin (YOf Δ)))
    (inPay outPay : Fin (YOf Δ) → Fin (w0Of a Δ) → Fin u → Bool),
    (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
      ∏ v : Fin ℛ.numVerts,
        ι (∏ q : Fin u, ℛ.table v fun p =>
          Sum.casesOn (motive := fun _ => Bool) (ℛ.wire v p)
            (fun ie => intA ie q)
            (fun extBit =>
              let ep := finProdFinEquiv.symm extBit
              let aIdx : Fin (YOf Δ) := ep.1
              if h1 : ep.2.1 < yOf Δ then Nat.testBit (π aIdx).1 ep.2.1
              else if h2 : ep.2.1 < yOf Δ + w0Of a Δ then
                inPay aIdx ⟨ep.2.1 - yOf Δ, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
              else
                outPay aIdx ⟨ep.2.1 - (yOf Δ + w0Of a Δ),
                  Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
                    (Nat.lt_of_lt_of_eq ep.2.2
                      ((congrArg (yOf Δ + ·) (Nat.two_mul (w0Of a Δ))).trans
                        (Nat.add_assoc (yOf Δ) (w0Of a Δ) (w0Of a Δ)).symm))⟩ q))) =
      if ∀ (aIdx : Fin (YOf Δ)) (b : Fin (w0Of a Δ)) (q : Fin u),
          outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0
  H : ℕ
  E : ℕ
  μ : ℕ
  ϱ : ℕ
  D_full : ℕ
  B : ℕ
  u : ℕ
  S_scale : ℕ
  σ : ℝ
  hϱ1 : 1 ≤ ϱ
  hϱμ : ϱ ≤ μ
  hΔD : Δ ≤ D_full
  hu1 : 1 ≤ u
  huB : u ≤ B
  hS1 : 1 ≤ S_scale
  hc_res : FOf a Δ ≤ 2 ^ ϱ
  hσ : ((FOf a Δ * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ
  isFrozen : Fin H → Bool
  src : Fin E → Fin H
  dst : Fin E → Fin H
  shift : Fin E → (Fin μ → Bool)
  width : Fin E → (Fin μ → Bool) → ℕ
  loadNat : Fin H → (Fin μ → Bool) → ℕ
  actInc : Fin H → Fin Δ → Option (Fin E × Bool)
  tethInc : Fin H → Fin D_full → Option (Fin E × Bool)
  hNoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)
  hActInc : ∀ v : Fin H, isFrozen v = false →
    ∀ (e : Fin E) (isDst : Bool),
      ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
        ∃ idx : Fin Δ, actInc v idx = some (e, isDst)
  hActInj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂
  hTethInc : ∀ v : Fin H,
    ∀ (e : Fin E) (isDst : Bool),
      ((isFrozen (src e) != isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
        ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)
  hTethInj : ∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂
  hDiv : ∀ e x, (!isFrozen (src e) && !isFrozen (dst e)) = true → u ∣ width e x
  hLoadCap : ∀ v x, loadNat v x ≤ S_scale * B
  hActLoad : ∀ v x, isFrozen v = false →
    S_scale * ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
      (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e)))) ≤ loadNat v x
  -- Prep data for a single fixed `idx : Fin numH`
  θ : ℕ → ℕ
  eV : Fin H → ℕ
  jUnm : Fin H → (Fin μ → Bool) → ℕ
  qOfEdge : Fin E → ℕ
  isBad : Fin H → ℕ → Bool
  contactOff : Fin H → Fin Δ → ℕ → ℕ
  termOf : Fin H → (Fin μ → Bool) → Fin (YOf Δ)
  unitRank : Fin E → (Fin μ → Bool) → ℕ → ℕ
  unitOutTerm : Fin H → (Fin μ → Bool) → Fin Δ → ℕ → Fin (YOf Δ)
  unitsAToJ : Fin H → ℕ → Fin (YOf Δ) → Fin (YOf Δ) → ℕ
  bvnPerm : Fin H → ℕ → Fin ((10 * FOf a Δ * B) / (YOf Δ * u * w0Of a Δ) + 1) → Fin (YOf Δ) → Fin (YOf Δ)
  badLoadNat : ℕ
  -- Prep guarantees
  hy1 : 1 ≤ yOf Δ
  hYK1 : 16 * K1Of Δ + 2 ≤ YOf Δ
  hw01 : 1 ≤ w0Of a Δ
  hYF : YOf Δ ∣ 2 * FOf a Δ
  hYwF : 2 * (YOf Δ) ^ 2 * w0Of a Δ ≤ FOf a Δ
  hfExp1 : 1 ≤ fExpOf a Δ
  hfExpϱ : fExpOf a Δ ≤ ϱ
  hL_bound : ((10 * FOf a Δ * B) / (YOf Δ * u * w0Of a Δ) + 1) * YOf Δ * w0Of a Δ * u ≤ 11 * FOf a Δ * B
  hCout_bound : ((8 * FOf a Δ * B) / (YOf Δ * u) + 1) * u * YOf Δ ≤ 9 * FOf a Δ * B
  hθ_lt : ∀ x : Fin (2 ^ μ), θ x.1 < 2 ^ μ
  hθ_xor : ∀ x y : Fin (2 ^ μ), θ (x.1 ^^^ y.1) = θ x.1 ^^^ θ y.1
  hθ_bij : Function.Bijective fun x : Fin (2 ^ μ) =>
    (⟨θ x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))
  heV_bounds : ∀ v, fExpOf a Δ ≤ eV v ∧ eV v ≤ ϱ
  heV_smooth : ∀ e,
    let st := if (isFrozen (src e) != isFrozen (dst e)) then 64 * Nat.clog 2 (4 * D_full) else scOf Δ
    eV (src e) ≤ eV (dst e) + st / 2 ∧ eV (dst e) ≤ eV (src e) + st / 2
  hBaseCount : (∑ v : Fin H, (2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) ≤
    (2 * σ + 4 * ((∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ))) /
      ((FOf a Δ : ℝ) * (B : ℝ))
  hjUnm_bounds : ∀ v x,
    ϱ - eV v ≤ jUnm v x ∧ jUnm v x ≤ ϱ ∧
    (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
        θ x'.1 >>> (ϱ - jUnm v x) = θ (bitsToNat x) >>> (ϱ - jUnm v x)),
      loadNat v (natToBits x'.1)) ≤ 2 * FOf a Δ * S_scale * B
  hjUnm_good : ∀ v x, isBad v (θ (bitsToNat x) >>> eV v) = false → jUnm v x = ϱ - eV v
  hjUnm_smooth : ∀ e x,
    let st := if (isFrozen (src e) != isFrozen (dst e)) then 64 * Nat.clog 2 (4 * D_full) else scOf Δ
    let j₁ := jUnm (src e) x
    let j₂ := jUnm (dst e) (xorVec x (shift e))
    let p₁ := (θ (bitsToNat x) >>> (ϱ - j₁)) % 2 ^ j₁
    let p₂ := (θ (bitsToNat (xorVec x (shift e))) >>> (ϱ - j₂)) % 2 ^ j₂
    let τ_lo := θ (bitsToNat (shift e)) % 2 ^ ϱ
    j₁ ≤ j₂ + st ∧ j₂ ≤ j₁ + st ∧
    relCodeOf ϱ st j₁ j₂ p₂ τ_lo < K_rc st ∧
    applyRelCode ϱ st j₁ p₁ τ_lo (relCodeOf ϱ st j₁ j₂ p₂ τ_lo) = some (j₂, p₂) ∧
    relCodeOf ϱ st j₂ j₁ p₁ τ_lo < K_rc st ∧
    applyRelCode ϱ st j₂ p₂ τ_lo (relCodeOf ϱ st j₂ j₁ p₁ τ_lo) = some (j₁, p₁)
  hq_pos : ∀ e, 1 ≤ qOfEdge e
  hcontact_sum : ∀ v, isFrozen v = false →
    (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
      2 ^ (eV v - min (eV (src pr.1)) (eV (dst pr.1))) * qOfEdge pr.1) < YOf Δ / 2
  hcontactOff_def : ∀ v aIdx subC,
    contactOff v aIdx subC =
      (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1),
        Option.elim (actInc v a') 0 fun pr =>
          2 ^ (eV v - min (eV (src pr.1)) (eV (dst pr.1))) * qOfEdge pr.1) +
      Option.elim (actInc v aIdx) 0 fun pr => subC * qOfEdge pr.1
  hcontact_disj : ∀ v a₁ a₂ pr₁ pr₂ s₁ s₂,
    isFrozen v = false →
    actInc v a₁ = some pr₁ → actInc v a₂ = some pr₂ →
    s₁ < 2 ^ (eV v - min (eV (src pr₁.1)) (eV (dst pr₁.1))) →
    s₂ < 2 ^ (eV v - min (eV (src pr₂.1)) (eV (dst pr₂.1))) →
    (a₁ ≠ a₂ ∨ s₁ ≠ s₂) →
    ∀ t₁ t₂, t₁ < qOfEdge pr₁.1 → t₂ < qOfEdge pr₂.1 →
      contactOff v a₁ s₁ + t₁ ≠ contactOff v a₂ s₂ + t₂
  hGoodInLoad : ∀ v (p : Fin (2 ^ (μ - eV v))) (a' : Fin (YOf Δ)),
    isFrozen v = false → isBad v p.1 = false →
    (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
        (!isFrozen v && decide ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e (natToBits x.1)) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec (natToBits x.1) (shift e))) = 0)) = false ∧
        θ x.1 >>> eV v = p.1 ∧ termOf v (natToBits x.1) = a'),
      loadNat v (natToBits x.1)) ≤ (3 * FOf a Δ / YOf Δ) * S_scale * B
  hOutTerm_eq : ∀ v x aIdx pr ch,
    isFrozen v = false →
    isBad v (θ (bitsToNat x) >>> eV v) = false →
    actInc v aIdx = some pr →
    ch < (if pr.2 then width pr.1 (xorVec x (shift pr.1)) else width pr.1 x) / u →
    let xSrc := if pr.2 then xorVec x (shift pr.1) else x
    let d := eV v - min (eV (src pr.1)) (eV (dst pr.1))
    let subC := (θ (bitsToNat x) >>> min (eV (src pr.1)) (eV (dst pr.1))) % 2 ^ d
    let rk := unitRank pr.1 xSrc ch
    let C_out := (8 * FOf a Δ * B) / (YOf Δ * u) + 1
    rk / C_out < qOfEdge pr.1 ∧
    (unitOutTerm v x aIdx ch).1 = contactOff v aIdx subC + rk / C_out ∧
    contactOff v aIdx subC + rk / C_out < YOf Δ / 2
  hUnitsAToJ_def : ∀ v p a' j',
    unitsAToJ v p a' j' =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          (!isFrozen v && decide ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e (natToBits x.1)) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec (natToBits x.1) (shift e))) = 0)) = false ∧
          θ x.1 >>> eV v = p ∧ termOf v (natToBits x.1) = a'),
        ∑ aIdx : Fin Δ,
          Option.elim (actInc v aIdx) 0 fun pr =>
            (Finset.univ.filter fun ch : Fin ((if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1))
                else width pr.1 (natToBits x.1)) / u) =>
              unitOutTerm v (natToBits x.1) aIdx ch.1 = j').card
  hBvnBij : ∀ v (p : Fin (2 ^ (μ - eV v))),
    isFrozen v = false → isBad v p.1 = false →
    ∀ l, Function.Bijective (bvnPerm v p.1 l)
  hBvnCap : ∀ v (p : Fin (2 ^ (μ - eV v))),
    isFrozen v = false → isBad v p.1 = false →
    ∀ a' j', unitsAToJ v p.1 a' j' ≤
      (Finset.univ.filter fun l => bvnPerm v p.1 l a' = j').card * w0Of a Δ
  hBadLoad_def : badLoadNat =
    ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
      if isBad v p.1 then
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ x.1 >>> eV v = p.1),
          loadNat v (natToBits x.1)
      else 0

namespace ResetCtx

variable {k : Type} [Field k] (ctx : ResetCtx k)

private abbrev r : ℕ := 2 ^ ctx.ϱ
private abbrev μ_out : ℕ := ctx.μ - ctx.ϱ
private abbrev s_c : ℕ := scOf ctx.Δ
private abbrev s_teth : ℕ := 64 * Nat.clog 2 (4 * ctx.D_full)
private abbrev y : ℕ := yOf ctx.Δ
private abbrev Y : ℕ := YOf ctx.Δ
private abbrev w₀ : ℕ := w0Of ctx.a ctx.Δ
private abbrev h_row : ℕ := hRowOf ctx.a ctx.Δ
private abbrev h_rc : ℕ := hRcOf ctx.Δ
private abbrev h_bad : ℕ := hBadOf ctx.Δ
private abbrev W_det : ℕ := WDetOf ctx.Δ
private abbrev F : ℕ := FOf ctx.a ctx.Δ
private abbrev C_out : ℕ := (8 * ctx.F * ctx.B) / (ctx.Y * ctx.u) + 1
private abbrev L_slices : ℕ := (10 * ctx.F * ctx.B) / (ctx.Y * ctx.u * ctx.w₀) + 1
private abbrev c_H_res : ℕ := cHRes ctx.Y ctx.ℛ.numVerts ctx.h_row ctx.y ctx.h_rc ctx.h_bad
private abbrev c_B_res : ℕ := 200 * ctx.F * (1 + ctx.ℛ.size)
private abbrev numAuxTypes : ℕ := 3 + ctx.ℛ.numVerts
private abbrev isActEdge (e : Fin ctx.E) : Bool := !ctx.isFrozen (ctx.src e) && !ctx.isFrozen (ctx.dst e)
private abbrev isTether (e : Fin ctx.E) : Bool := ctx.isFrozen (ctx.src e) != ctx.isFrozen (ctx.dst e)
private abbrev stepOf (e : Fin ctx.E) : ℕ := if ctx.isTether e then ctx.s_teth else ctx.s_c
private abbrev jV (v : Fin ctx.H) : ℕ := ctx.ϱ - ctx.eV v
private abbrev eMinEdge (e : Fin ctx.E) : ℕ := min (ctx.eV (ctx.src e)) (ctx.eV (ctx.dst e))
private abbrev outWidth (v : Fin ctx.H) (x : Fin ctx.μ → Bool) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => ctx.src e = v), ctx.width e x
private abbrev inWidth (v : Fin ctx.H) (x : Fin ctx.μ → Bool) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => ctx.dst e = v), ctx.width e (xorVec x (ctx.shift e))
private abbrev isZeroAct (v : Fin ctx.H) (x : Fin ctx.μ → Bool) : Bool :=
  !ctx.isFrozen v && decide (ctx.outWidth v x + ctx.inWidth v x = 0)
private abbrev edgeWidthAt (e : Fin ctx.E) (isDst : Bool) (x : Fin ctx.μ → Bool) : ℕ :=
  if isDst then ctx.width e (xorVec x (ctx.shift e)) else ctx.width e x
private abbrev LSlot := LocalSlot ctx.r ctx.Y ctx.ℛ.numVerts ctx.h_row ctx.y ctx.h_rc ctx.h_bad
private noncomputable abbrev posEquiv : Fin ctx.H × ctx.LSlot ≃ Fin (ctx.c_H_res * ctx.r * ctx.H) :=
  posSlotEquiv ctx.H ctx.r ctx.Y ctx.ℛ.numVerts ctx.h_row ctx.y ctx.h_rc ctx.h_bad
private noncomputable abbrev encPos (v : Fin ctx.H) (ls : ctx.LSlot) : Fin (ctx.c_H_res * ctx.r * ctx.H) :=
  ctx.posEquiv (v, ls)
private abbrev originPos (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) : Fin ctx.H :=
  ⟨v'.1 / (ctx.c_H_res * ctx.r), Nat.div_lt_of_lt_mul v'.2⟩
private abbrev isFrozen_out (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) : Bool :=
  ctx.isFrozen (ctx.originPos v')
private abbrev bxOf (x : Fin ctx.μ → Bool) : ℕ := ctx.θ (bitsToNat x)
private abbrev xOutOf (x : Fin ctx.μ → Bool) : Fin ctx.μ_out → Bool :=
  natToBits (ctx.bxOf x >>> ctx.ϱ)
private abbrev shiftOutOf (e : Fin ctx.E) : Fin ctx.μ_out → Bool :=
  natToBits (ctx.bxOf (ctx.shift e) >>> ctx.ϱ)
private abbrev τLo (e : Fin ctx.E) : ℕ := ctx.bxOf (ctx.shift e) % ctx.r
private abbrev pFullOf (v : Fin ctx.H) (x' : Fin ctx.μ_out → Bool) (p_lo : ℕ) : ℕ :=
  (bitsToNat x' <<< ctx.jV v) + p_lo

private lemma bxOf_lt (x : Fin ctx.μ → Bool) : ctx.bxOf x < 2 ^ ctx.μ :=
  ctx.hθ_lt ⟨bitsToNat x, bitsToNat_lt x⟩

private lemma bxOf_xor (x y : Fin ctx.μ → Bool) :
    ctx.bxOf (xorVec x y) = ctx.bxOf x ^^^ ctx.bxOf y := by
  dsimp only [bxOf]; rw [bitsToNat_xorVec]
  exact ctx.hθ_xor ⟨bitsToNat x, bitsToNat_lt x⟩ ⟨bitsToNat y, bitsToNat_lt y⟩

private lemma xOutOf_xor (x : Fin ctx.μ → Bool) (e : Fin ctx.E) :
    ctx.xOutOf (xorVec x (ctx.shift e)) = xorVec (ctx.xOutOf x) (ctx.shiftOutOf e) := by
  dsimp only [xOutOf, shiftOutOf]
  rw [ctx.bxOf_xor, shiftRight_xor_eq, natToBits_xor_eq]

private lemma pFullOf_lt (v : Fin ctx.H) (x' : Fin ctx.μ_out → Bool) {p_lo : ℕ}
    (hp : p_lo < 2 ^ ctx.jV v) : ctx.pFullOf v x' p_lo < 2 ^ (ctx.μ - ctx.eV v) := by
  dsimp only [pFullOf]; rw [Nat.shiftLeft_eq]
  have heV := (ctx.heV_bounds v).2; have hϱμ := ctx.hϱμ
  have h1 : bitsToNat x' < 2 ^ ctx.μ_out := bitsToNat_lt x'
  have h2 : (bitsToNat x' + 1) * 2 ^ ctx.jV v ≤ 2 ^ ctx.μ_out * 2 ^ ctx.jV v :=
    Nat.mul_le_mul_right _ h1
  have h3 : bitsToNat x' * 2 ^ ctx.jV v + p_lo < (bitsToNat x' + 1) * 2 ^ ctx.jV v := by
    rw [Nat.succ_mul]; omega
  have hexp : ctx.μ_out + ctx.jV v = ctx.μ - ctx.eV v := by dsimp only [μ_out, jV]; omega
  rw [← pow_add, hexp] at h2; exact lt_of_lt_of_le h3 h2

private lemma pFullOf_eq_bx_shift (v : Fin ctx.H) (x : Fin ctx.μ → Bool) :
    ctx.pFullOf v (ctx.xOutOf x) ((ctx.bxOf x >>> ctx.eV v) % 2 ^ ctx.jV v) =
      ctx.bxOf x >>> ctx.eV v := by
  dsimp only [pFullOf, xOutOf]
  have hlt : ctx.bxOf x >>> ctx.ϱ < 2 ^ ctx.μ_out := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' ctx.hϱμ]; exact ctx.bxOf_lt x
  rw [bitsToNat_natToBits hlt, Nat.shiftLeft_eq]
  have hsh : ctx.bxOf x >>> ctx.ϱ = (ctx.bxOf x >>> ctx.eV v) / 2 ^ ctx.jV v := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2; dsimp only [jV]; have := (ctx.heV_bounds v).2; omega
  rw [hsh, mul_comm, Nat.div_add_mod]

private lemma bx_shift_div_eq_xOut (v : Fin ctx.H) (x : Fin ctx.μ → Bool) :
    (ctx.bxOf x >>> ctx.eV v) >>> ctx.jV v = bitsToNat (ctx.xOutOf x) := by
  have hlt : ctx.bxOf x >>> ctx.ϱ < 2 ^ ctx.μ_out := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' ctx.hϱμ]; exact ctx.bxOf_lt x
  dsimp only [xOutOf]; rw [bitsToNat_natToBits hlt, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; dsimp only [jV]; have := (ctx.heV_bounds v).2; omega

private lemma width_le_B_of_act (e : Fin ctx.E) (x : Fin ctx.μ → Bool) (he : ctx.isActEdge e = true) :
    ctx.width e x ≤ ctx.B := by
  have hsf : ctx.isFrozen (ctx.src e) = false := by
    dsimp only [isActEdge] at he; cases h : ctx.isFrozen (ctx.src e) <;> simp [h] at he ⊢
  have hle : ctx.width e x ≤ ctx.outWidth (ctx.src e) x :=
    Finset.single_le_sum (f := fun e' => ctx.width e' x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
  have h1 := ctx.hActLoad (ctx.src e) x hsf
  have h2 := ctx.hLoadCap (ctx.src e) x
  dsimp only [outWidth] at hle
  have h3 : ctx.S_scale * ctx.width e x ≤ ctx.S_scale * ctx.B :=
    le_trans (Nat.mul_le_mul_left _ (le_trans hle (Nat.le_add_right _ _))) (le_trans h1 h2)
  exact Nat.le_of_mul_le_mul_left h3 ctx.hS1

private lemma width_div_u_lt_B (e : Fin ctx.E) (x : Fin ctx.μ → Bool) (he : ctx.isActEdge e = true)
    {ch : ℕ} (hch : ch < ctx.width e x / ctx.u) : ch < ctx.B := by
  have h1 := ctx.width_le_B_of_act e x he
  have h2 : ctx.width e x / ctx.u ≤ ctx.width e x := Nat.div_le_self _ _
  omega

private lemma w0_le_pow_hRow : ctx.w₀ ≤ 2 ^ ctx.h_row := by
  dsimp only [w₀, h_row]; unfold hRowOf
  exact le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

private lemma Krc_le_pow_hRc : K_rc ctx.s_c ≤ 2 ^ ctx.h_rc := by
  dsimp only [s_c, h_rc]; unfold hRcOf
  exact le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

private lemma delta_Krc_le_pow_hBad : ctx.Δ * K_rc ctx.s_c ≤ 2 ^ ctx.h_bad := by
  dsimp only [s_c, h_bad]; unfold hBadOf
  exact le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

private lemma qOfEdge_lt_Y (e : Fin ctx.E) (he : ctx.isActEdge e = true) : ctx.qOfEdge e < ctx.Y := by
  have hsf : ctx.isFrozen (ctx.src e) = false := by
    dsimp only [isActEdge] at he; cases h : ctx.isFrozen (ctx.src e) <;> simp [h] at he ⊢
  obtain ⟨aIdx, haIdx⟩ := (ctx.hActInc (ctx.src e) hsf e false).mp ⟨he, rfl⟩
  have hsum := ctx.hcontact_sum (ctx.src e) hsf
  have hle : 2 ^ (ctx.eV (ctx.src e) - ctx.eMinEdge e) * ctx.qOfEdge e ≤
      ∑ a' : Fin ctx.Δ, Option.elim (ctx.actInc (ctx.src e) a') 0 fun pr =>
        2 ^ (ctx.eV (ctx.src e) - ctx.eMinEdge pr.1) * ctx.qOfEdge pr.1 := by
    have := Finset.single_le_sum (f := fun a' : Fin ctx.Δ => Option.elim (ctx.actInc (ctx.src e) a') 0 fun pr =>
      2 ^ (ctx.eV (ctx.src e) - ctx.eMinEdge pr.1) * ctx.qOfEdge pr.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ aIdx)
    simpa [haIdx] using this
  have h1 : 1 ≤ 2 ^ (ctx.eV (ctx.src e) - ctx.eMinEdge e) := Nat.one_le_two_pow
  have hq : ctx.qOfEdge e ≤ 2 ^ (ctx.eV (ctx.src e) - ctx.eMinEdge e) * ctx.qOfEdge e :=
    Nat.le_mul_of_pos_left _ h1
  dsimp only [Y, eMinEdge] at hle hq ⊢; omega

private lemma contactOff_add_lt_Y (v : Fin ctx.H) (hv : ctx.isFrozen v = false)
    (aIdx : Fin ctx.Δ) (pr : Fin ctx.E × Bool) (hact : ctx.actInc v aIdx = some pr)
    (subC t : ℕ) (hs : subC < 2 ^ (ctx.eV v - ctx.eMinEdge pr.1)) (ht : t < ctx.qOfEdge pr.1) :
    ctx.contactOff v aIdx subC + t < ctx.Y / 2 := by
  rw [ctx.hcontactOff_def, hact]
  simp only [Option.elim_some]
  have hterm : subC * ctx.qOfEdge pr.1 + t < 2 ^ (ctx.eV v - ctx.eMinEdge pr.1) * ctx.qOfEdge pr.1 := by
    have h1 : (subC + 1) * ctx.qOfEdge pr.1 ≤ 2 ^ (ctx.eV v - ctx.eMinEdge pr.1) * ctx.qOfEdge pr.1 :=
      Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at h1; omega
  set f : Fin ctx.Δ → ℕ := fun a' =>
    Option.elim (ctx.actInc v a') 0 fun pr' => 2 ^ (ctx.eV v - ctx.eMinEdge pr'.1) * ctx.qOfEdge pr'.1
  have hsub : insert aIdx (Finset.univ.filter fun a' : Fin ctx.Δ => a'.1 < aIdx.1) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnm : aIdx ∉ Finset.univ.filter fun a' : Fin ctx.Δ => a'.1 < aIdx.1 := by simp
  have hsum_le : (∑ a' ∈ Finset.univ.filter (fun a' : Fin ctx.Δ => a'.1 < aIdx.1), f a') + f aIdx ≤
      ∑ a' : Fin ctx.Δ, f a' := by
    rw [add_comm, ← Finset.sum_insert hnm]; exact Finset.sum_le_sum_of_subset hsub
  have hfa : f aIdx = 2 ^ (ctx.eV v - ctx.eMinEdge pr.1) * ctx.qOfEdge pr.1 := by simp [f, hact]
  have htot := ctx.hcontact_sum v hv
  dsimp only [f, eMinEdge, Y] at hsum_le hfa hterm ⊢
  omega

private lemma isFrozen_of_actEdge {e : Fin ctx.E} (he : ctx.isActEdge e = true) :
    ctx.isFrozen (ctx.src e) = false ∧ ctx.isFrozen (ctx.dst e) = false := by
  dsimp only [isActEdge] at he
  cases h1 : ctx.isFrozen (ctx.src e) <;> cases h2 : ctx.isFrozen (ctx.dst e) <;> simp [h1, h2] at he ⊢

private noncomputable def actIdxEnd (e : Fin ctx.E) (he : ctx.isActEdge e = true) (isDst : Bool) : Fin ctx.Δ :=
  if isDst then
    ((ctx.hActInc (ctx.dst e) (ctx.isFrozen_of_actEdge he).2 e true).mp ⟨he, rfl⟩).choose
  else
    ((ctx.hActInc (ctx.src e) (ctx.isFrozen_of_actEdge he).1 e false).mp ⟨he, rfl⟩).choose

private lemma actIdxEnd_spec (e : Fin ctx.E) (he : ctx.isActEdge e = true) (isDst : Bool) :
    ctx.actInc (if isDst then ctx.dst e else ctx.src e) (ctx.actIdxEnd e he isDst) = some (e, isDst) := by
  unfold actIdxEnd; cases isDst
  · simpa using ((ctx.hActInc (ctx.src e) (ctx.isFrozen_of_actEdge he).1 e false).mp ⟨he, rfl⟩).choose_spec
  · simpa using ((ctx.hActInc (ctx.dst e) (ctx.isFrozen_of_actEdge he).2 e true).mp ⟨he, rfl⟩).choose_spec

private lemma actIdxEnd_unique (e : Fin ctx.E) (he : ctx.isActEdge e = true) (isDst : Bool)
    (aIdx : Fin ctx.Δ) (h : ctx.actInc (if isDst then ctx.dst e else ctx.src e) aIdx = some (e, isDst)) :
    aIdx = ctx.actIdxEnd e he isDst :=
  ctx.hActInj _ _ _ _ h (ctx.actIdxEnd_spec e he isDst)

private lemma actIdxSrc_ne_dst_of_eq {e : Fin ctx.E} (he : ctx.isActEdge e = true)
    (heq : ctx.src e = ctx.dst e) :
    ctx.actIdxEnd e he false ≠ ctx.actIdxEnd e he true := by
  intro h
  have h1 := ctx.actIdxEnd_spec e he false
  have h2 := ctx.actIdxEnd_spec e he true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [heq, h] at h1; rw [h1] at h2; cases h2

private lemma isActEdge_of_actInc {v : Fin ctx.H} (hv : ctx.isFrozen v = false)
    {aIdx : Fin ctx.Δ} {pr : Fin ctx.E × Bool} (h : ctx.actInc v aIdx = some pr) :
    ctx.isActEdge pr.1 = true ∧ (if pr.2 then ctx.dst pr.1 = v else ctx.src pr.1 = v) :=
  (ctx.hActInc v hv pr.1 pr.2).mpr ⟨aIdx, h⟩

private lemma isTether_ends {e : Fin ctx.E} (he : ctx.isTether e = true) :
    (ctx.isFrozen (ctx.src e) = true ∧ ctx.isFrozen (ctx.dst e) = false) ∨
    (ctx.isFrozen (ctx.src e) = false ∧ ctx.isFrozen (ctx.dst e) = true) := by
  dsimp only [isTether] at he
  cases h1 : ctx.isFrozen (ctx.src e) <;> cases h2 : ctx.isFrozen (ctx.dst e) <;> simp [h1, h2] at he ⊢

private def tethFrozPos (e : Fin ctx.E) : Fin ctx.H :=
  if ctx.isFrozen (ctx.src e) then ctx.src e else ctx.dst e

private def tethActPos (e : Fin ctx.E) : Fin ctx.H :=
  if ctx.isFrozen (ctx.src e) then ctx.dst e else ctx.src e

private lemma teth_froz_act_spec {e : Fin ctx.E} (he : ctx.isTether e = true) :
    ctx.isFrozen (ctx.tethFrozPos e) = true ∧ ctx.isFrozen (ctx.tethActPos e) = false := by
  rcases ctx.isTether_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [tethFrozPos, tethActPos, h1, h2]

/-! Good bases, active units, tether instances, outer rotor edges, and BvN slot maps -/

private def GoodBase :=
  { t : Fin ctx.H × Fin ctx.r × (Fin ctx.μ_out → Bool) //
    ctx.isFrozen t.1 = false ∧ t.2.1.1 < 2 ^ ctx.jV t.1 ∧
    ctx.isBad t.1 (ctx.pFullOf t.1 t.2.2 t.2.1.1) = false }

private def ActUnit :=
  { t : Fin ctx.E × (Fin ctx.μ → Bool) × Fin ctx.B //
    ctx.isActEdge t.1 = true ∧ t.2.2.1 < ctx.width t.1 t.2.1 / ctx.u }

private def TethInst :=
  { t : Fin ctx.E × (Fin ctx.μ → Bool) //
    ctx.isTether t.1 = true ∧ 0 < ctx.width t.1 t.2 }

private def OuterRotInt :=
  { ie : Fin ctx.ℛ.numIntEdges // rotIntIsLocal ctx.ℛ ie = false }

private noncomputable instance : Fintype ctx.GoodBase := Subtype.fintype _
private noncomputable instance : Fintype ctx.ActUnit := Subtype.fintype _
private noncomputable instance : Fintype ctx.TethInst := Subtype.fintype _
private noncomputable instance : Fintype ctx.OuterRotInt := Subtype.fintype _

private abbrev GoodEndpt (gb : ctx.GoodBase) (a j : Fin ctx.Y) :=
  { t : (Fin ctx.μ → Bool) × Fin ctx.Δ × Fin ctx.B //
    ctx.isZeroAct gb.1.1 t.1 = false ∧
    ctx.bxOf t.1 >>> ctx.eV gb.1.1 = ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1 ∧
    ctx.termOf gb.1.1 t.1 = a ∧
    ∃ pr : Fin ctx.E × Bool, ctx.actInc gb.1.1 t.2.1 = some pr ∧
      t.2.2.1 < ctx.edgeWidthAt pr.1 pr.2 t.1 / ctx.u ∧
      ctx.unitOutTerm gb.1.1 t.1 t.2.1 t.2.2.1 = j }

private abbrev GoodSlot (gb : ctx.GoodBase) (a j : Fin ctx.Y) :=
  { sl : Fin ctx.L_slices × Fin ctx.w₀ //
    ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) sl.1 a = j }

private lemma card_goodEndpt_eq (gb : ctx.GoodBase) (a j : Fin ctx.Y) :
    Fintype.card (ctx.GoodEndpt gb a j) =
      ctx.unitsAToJ gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) a j := by
  set v := gb.1.1
  set p := ctx.pFullOf v gb.1.2.2 gb.1.2.1.1
  rw [ctx.hUnitsAToJ_def v p a j]
  let Sx : Finset (Fin ctx.μ → Bool) :=
    Finset.univ.filter fun x =>
      ctx.isZeroAct v x = false ∧ ctx.bxOf x >>> ctx.eV v = p ∧ ctx.termOf v x = a
  have hsum_x : (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ ctx.μ) =>
        (!ctx.isFrozen v && decide (ctx.outWidth v (natToBits x.1) + ctx.inWidth v (natToBits x.1) = 0)) = false ∧
        ctx.θ x.1 >>> ctx.eV v = p ∧ ctx.termOf v (natToBits x.1) = a),
      ∑ aIdx : Fin ctx.Δ, Option.elim (ctx.actInc v aIdx) 0 fun pr =>
        (Finset.univ.filter fun ch : Fin (ctx.edgeWidthAt pr.1 pr.2 (natToBits x.1) / ctx.u) =>
          ctx.unitOutTerm v (natToBits x.1) aIdx ch.1 = j).card) =
      ∑ x ∈ Sx, ∑ aIdx : Fin ctx.Δ, Option.elim (ctx.actInc v aIdx) 0 fun pr =>
        (Finset.univ.filter fun ch : Fin (ctx.edgeWidthAt pr.1 pr.2 x / ctx.u) =>
          ctx.unitOutTerm v x aIdx ch.1 = j).card := by
    rw [Finset.sum_filter, Finset.sum_filter]
    symm
    rw [bitsToNat_equiv_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hbx : ctx.bxOf (natToBits x.1) = ctx.θ x.1 := by dsimp only [bxOf]; rw [bitsToNat_natToBits x.2]
    simp only [hbx, isZeroAct]
  rw [hsum_x, Fintype.card_subtype]
  have hcard_split : (Finset.univ.filter fun t : (Fin ctx.μ → Bool) × Fin ctx.Δ × Fin ctx.B =>
      ctx.isZeroAct v t.1 = false ∧ ctx.bxOf t.1 >>> ctx.eV v = p ∧ ctx.termOf v t.1 = a ∧
      ∃ pr, ctx.actInc v t.2.1 = some pr ∧ t.2.2.1 < ctx.edgeWidthAt pr.1 pr.2 t.1 / ctx.u ∧
        ctx.unitOutTerm v t.1 t.2.1 t.2.2.1 = j).card =
      ∑ x ∈ Sx, ∑ aIdx : Fin ctx.Δ,
        (Finset.univ.filter fun ch : Fin ctx.B =>
          ∃ pr, ctx.actInc v aIdx = some pr ∧ ch.1 < ctx.edgeWidthAt pr.1 pr.2 x / ctx.u ∧
            ctx.unitOutTerm v x aIdx ch.1 = j).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ctx.isZeroAct v x = false ∧ ctx.bxOf x >>> ctx.eV v = p ∧ ctx.termOf v x = a
    · rw [if_pos hx, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun aIdx _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ch _ => ?_
      simp [hx]
    · rw [if_neg hx]
      exact Finset.sum_eq_zero fun pr _ => if_neg (fun h => hx ⟨h.1, h.2.1, h.2.2.1⟩)
  rw [hcard_split]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun aIdx _ => ?_
  cases hact : ctx.actInc v aIdx with
  | none =>
    simp only [Option.elim_none]
    have hemp : (Finset.univ.filter fun ch : Fin ctx.B =>
        ∃ pr, (none : Option (Fin ctx.E × Bool)) = some pr ∧
          ch.1 < ctx.edgeWidthAt pr.1 pr.2 x / ctx.u ∧ ctx.unitOutTerm v x aIdx ch.1 = j) = ∅ := by
      ext ch; simp
    rw [hemp, Finset.card_empty]
  | some pr =>
    simp only [Option.elim_some]
    have hact_e := (ctx.isActEdge_of_actInc gb.2.1 hact).1
    have hlt_B : ∀ ch : Fin (ctx.edgeWidthAt pr.1 pr.2 x / ctx.u), ch.1 < ctx.B := by
      rcases pr with ⟨e', b'⟩; cases b'
      · intro ch; exact ctx.width_div_u_lt_B e' x hact_e ch.2
      · intro ch; exact ctx.width_div_u_lt_B e' (xorVec x (ctx.shift e')) hact_e ch.2
    refine Finset.card_bij (fun ch _ => ⟨ch.1, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      have : ∃ pr', some pr = some pr' ∧ ch.1 < ctx.edgeWidthAt pr'.1 pr'.2 x / ctx.u ∧
          ctx.unitOutTerm v x aIdx ch.1 = j := ‹_›
      rcases this with ⟨pr', hpr', hlt, _⟩; cases hpr'; exact hlt
    · intro ch hch
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hch ⊢
      rcases hch with ⟨pr', hpr', _, hj⟩; cases hpr'; exact hj
    · intro ch₁ _ ch₂ _ h
      exact Fin.ext (congrArg (fun z : Fin (ctx.edgeWidthAt pr.1 pr.2 x / ctx.u) => z.1) h)
    · intro ch hch
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hch
      exact ⟨⟨ch.1, hlt_B ch⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pr, rfl, ch.2, hch⟩, Fin.ext rfl⟩

private lemma card_goodEndpt_le_slot (gb : ctx.GoodBase) (a j : Fin ctx.Y) :
    Fintype.card (ctx.GoodEndpt gb a j) ≤ Fintype.card (ctx.GoodSlot gb a j) := by
  rw [ctx.card_goodEndpt_eq gb a j]
  have hcap := ctx.hBvnCap gb.1.1 ⟨ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1, ctx.pFullOf_lt gb.1.1 gb.1.2.2 gb.2.2.1⟩
    gb.2.1 gb.2.2.2 a j
  refine le_trans hcap ?_
  rw [Fintype.card_subtype]
  have hprod : (Finset.univ.filter fun sl : Fin ctx.L_slices × Fin ctx.w₀ =>
      ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) sl.1 a = j) =
      (Finset.univ.filter fun l : Fin ctx.L_slices =>
        ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) l a = j) ×ˢ Finset.univ := by
    ext ⟨l, lane⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private noncomputable def slotOfEndpt (gb : ctx.GoodBase) (a j : Fin ctx.Y)
    (e : ctx.GoodEndpt gb a j) : ctx.GoodSlot gb a j :=
  (Fintype.equivFin (ctx.GoodSlot gb a j)).symm
    ⟨(Fintype.equivFin (ctx.GoodEndpt gb a j) e).1,
      lt_of_lt_of_le (Fintype.equivFin _ e).2 (ctx.card_goodEndpt_le_slot gb a j)⟩

private noncomputable def endptOfSlot (gb : ctx.GoodBase) (a j : Fin ctx.Y)
    (sl : ctx.GoodSlot gb a j) : Option (ctx.GoodEndpt gb a j) :=
  if h : (Fintype.equivFin (ctx.GoodSlot gb a j) sl).1 < Fintype.card (ctx.GoodEndpt gb a j) then
    some ((Fintype.equivFin (ctx.GoodEndpt gb a j)).symm ⟨_, h⟩)
  else none

private lemma endptOfSlot_slotOfEndpt (gb : ctx.GoodBase) (a j : Fin ctx.Y)
    (e : ctx.GoodEndpt gb a j) :
    ctx.endptOfSlot gb a j (ctx.slotOfEndpt gb a j e) = some e := by
  unfold endptOfSlot slotOfEndpt
  rw [Equiv.apply_symm_apply]
  rw [dif_pos (Fintype.equivFin _ e).2]
  simp [Equiv.symm_apply_apply]

private lemma slotOfEndpt_of_endptOfSlot (gb : ctx.GoodBase) (a j : Fin ctx.Y)
    (sl : ctx.GoodSlot gb a j) (e : ctx.GoodEndpt gb a j)
    (h : ctx.endptOfSlot gb a j sl = some e) :
    ctx.slotOfEndpt gb a j e = sl := by
  unfold endptOfSlot at h
  split_ifs at h with hlt
  · injection h with he; subst he
    unfold slotOfEndpt
    have hfin : (⟨(Fintype.equivFin (ctx.GoodEndpt gb a j)
        ((Fintype.equivFin (ctx.GoodEndpt gb a j)).symm ⟨(Fintype.equivFin (ctx.GoodSlot gb a j) sl).1, hlt⟩)).1,
        lt_of_lt_of_le (Fintype.equivFin _ _).2 (ctx.card_goodEndpt_le_slot gb a j)⟩ :
        Fin (Fintype.card (ctx.GoodSlot gb a j))) = Fintype.equivFin (ctx.GoodSlot gb a j) sl := by
      apply Fin.ext; simp [Equiv.apply_symm_apply]
    rw [hfin, Equiv.symm_apply_apply]

private noncomputable def bvnPermEquiv (gb : ctx.GoodBase) (l : Fin ctx.L_slices) :
    Equiv.Perm (Fin ctx.Y) :=
  Equiv.ofBijective _ (ctx.hBvnBij gb.1.1 ⟨_, ctx.pFullOf_lt gb.1.1 gb.1.2.2 gb.2.2.1⟩ gb.2.1 gb.2.2.2 l)

/-! Active unit endpoint coordinates -/

private abbrev uEdge (U : ctx.ActUnit) : Fin ctx.E := U.1.1
private abbrev uXSrc (U : ctx.ActUnit) : Fin ctx.μ → Bool := U.1.2.1
private abbrev uCh (U : ctx.ActUnit) : Fin ctx.B := U.1.2.2
private abbrev uPos (U : ctx.ActUnit) (isDst : Bool) : Fin ctx.H :=
  if isDst then ctx.dst U.1.1 else ctx.src U.1.1
private abbrev uBlk (U : ctx.ActUnit) (isDst : Bool) : Fin ctx.μ → Bool :=
  if isDst then xorVec U.1.2.1 (ctx.shift U.1.1) else U.1.2.1
private abbrev uXOut (U : ctx.ActUnit) (isDst : Bool) : Fin ctx.μ_out → Bool :=
  ctx.xOutOf (ctx.uBlk U isDst)
private abbrev uBaseP (U : ctx.ActUnit) (isDst : Bool) : ℕ :=
  ctx.bxOf (ctx.uBlk U isDst) >>> ctx.eV (ctx.uPos U isDst)
private abbrev uIsBad (U : ctx.ActUnit) (isDst : Bool) : Bool :=
  ctx.isBad (ctx.uPos U isDst) (ctx.uBaseP U isDst)
private abbrev uPLo (U : ctx.ActUnit) (isDst : Bool) : Fin ctx.r :=
  ⟨(ctx.bxOf (ctx.uBlk U isDst) >>> ctx.eV (ctx.uPos U isDst)) % 2 ^ ctx.jV (ctx.uPos U isDst),
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩
private abbrev uSubC (U : ctx.ActUnit) (isDst : Bool) : ℕ :=
  (ctx.bxOf (ctx.uBlk U isDst) >>> ctx.eMinEdge U.1.1) % 2 ^ (ctx.eV (ctx.uPos U isDst) - ctx.eMinEdge U.1.1)
private abbrev uJUnm (U : ctx.ActUnit) (isDst : Bool) : ℕ :=
  ctx.jUnm (ctx.uPos U isDst) (ctx.uBlk U isDst)
private abbrev uPref (U : ctx.ActUnit) (isDst : Bool) : ℕ :=
  (ctx.bxOf (ctx.uBlk U isDst) >>> (ctx.ϱ - ctx.uJUnm U isDst)) % 2 ^ ctx.uJUnm U isDst
private def uColSlot (U : ctx.ActUnit) (isDst : Bool) : Fin (2 * ctx.r) :=
  ⟨colSlot (ctx.uJUnm U isDst) (ctx.uPref U isDst),
    (depth_prefix_colSlot (ctx.hjUnm_bounds _ _).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))).2.2⟩
private noncomputable abbrev uActIdx (U : ctx.ActUnit) (isDst : Bool) : Fin ctx.Δ :=
  ctx.actIdxEnd U.1.1 U.2.1 isDst
private abbrev uRelCode (U : ctx.ActUnit) (isDst : Bool) : ℕ :=
  relCodeOf ctx.ϱ ctx.s_c (ctx.uJUnm U isDst) (ctx.uJUnm U (!isDst)) (ctx.uPref U (!isDst)) (ctx.τLo U.1.1)
private abbrev uRank (U : ctx.ActUnit) : ℕ := ctx.unitRank U.1.1 U.1.2.1 U.1.2.2.1
private abbrev uOutSlotOff (U : ctx.ActUnit) : ℕ := ctx.uRank U / ctx.C_out

private lemma uPos_not_frozen (U : ctx.ActUnit) (isDst : Bool) :
    ctx.isFrozen (ctx.uPos U isDst) = false := by
  cases isDst
  · exact (ctx.isFrozen_of_actEdge U.2.1).1
  · exact (ctx.isFrozen_of_actEdge U.2.1).2

private lemma uIsZeroAct_false (U : ctx.ActUnit) (isDst : Bool) :
    ctx.isZeroAct (ctx.uPos U isDst) (ctx.uBlk U isDst) = false := by
  have hwpos : 0 < ctx.width U.1.1 U.1.2.1 := by
    have hch := U.2.2; have hu := ctx.hu1
    by_contra h0; have : ctx.width U.1.1 U.1.2.1 = 0 := by omega
    rw [this, Nat.zero_div] at hch; omega
  dsimp only [isZeroAct]
  rw [ctx.uPos_not_frozen U isDst]; simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
  cases isDst
  · have hle : ctx.width U.1.1 U.1.2.1 ≤ ctx.outWidth (ctx.src U.1.1) U.1.2.1 :=
      Finset.single_le_sum (f := fun e' => ctx.width e' U.1.2.1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ U.1.1, rfl⟩)
    simp only [uPos, uBlk, Bool.false_eq_true, ↓reduceIte]; omega
  · have hle : ctx.width U.1.1 U.1.2.1 ≤ ctx.inWidth (ctx.dst U.1.1) (xorVec U.1.2.1 (ctx.shift U.1.1)) := by
      have h1 := Finset.single_le_sum
        (s := Finset.univ.filter (fun e' : Fin ctx.E => ctx.dst e' = ctx.dst U.1.1))
        (f := fun e' => ctx.width e' (xorVec (xorVec U.1.2.1 (ctx.shift U.1.1)) (ctx.shift e')))
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ U.1.1, rfl⟩)
      rw [xorVec_invol] at h1; exact h1
    simp only [uPos, uBlk, ↓reduceIte]; omega

private lemma uRelCode_spec (U : ctx.ActUnit) (isDst : Bool) :
    ctx.uRelCode U isDst < K_rc ctx.s_c ∧
    applyRelCode ctx.ϱ ctx.s_c (ctx.uJUnm U isDst) (ctx.uPref U isDst) (ctx.τLo U.1.1) (ctx.uRelCode U isDst) =
      some (ctx.uJUnm U (!isDst), ctx.uPref U (!isDst)) := by
  have hnotTeth : ctx.isTether U.1.1 = false := by
    have ⟨h1, h2⟩ := ctx.isFrozen_of_actEdge U.2.1; simp [isTether, h1, h2]
  have hsm := ctx.hjUnm_smooth U.1.1 U.1.2.1
  dsimp only at hsm
  have hst : (if (ctx.isFrozen (ctx.src U.1.1) != ctx.isFrozen (ctx.dst U.1.1)) then
      64 * Nat.clog 2 (4 * ctx.D_full) else scOf ctx.Δ) = ctx.s_c := by
    dsimp only [isTether] at hnotTeth; rw [hnotTeth]; rfl
  rw [hst] at hsm
  cases isDst
  · exact ⟨hsm.2.2.1, hsm.2.2.2.1⟩
  · exact ⟨hsm.2.2.2.2.1, hsm.2.2.2.2.2⟩

private def uGoodBase (U : ctx.ActUnit) (isDst : Bool) (hg : ctx.uIsBad U isDst = false) :
    ctx.GoodBase :=
  ⟨(ctx.uPos U isDst, ctx.uPLo U isDst, ctx.uXOut U isDst),
    ctx.uPos_not_frozen U isDst, Nat.mod_lt _ (Nat.two_pow_pos _), by
      rw [ctx.pFullOf_eq_bx_shift]; exact hg⟩

private lemma uOutTerm_good_spec (U : ctx.ActUnit) (isDst : Bool) (hg : ctx.uIsBad U isDst = false) :
    ctx.uOutSlotOff U < ctx.qOfEdge U.1.1 ∧
    (ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1).1 =
      ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst) + ctx.uOutSlotOff U ∧
    ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst) + ctx.uOutSlotOff U < ctx.Y / 2 := by
  have hact := ctx.actIdxEnd_spec U.1.1 U.2.1 isDst
  have hch : U.1.2.2.1 < (if isDst then ctx.width U.1.1 (xorVec (ctx.uBlk U isDst) (ctx.shift U.1.1))
      else ctx.width U.1.1 (ctx.uBlk U isDst)) / ctx.u := by
    cases isDst
    · exact U.2.2
    · simp only [uBlk, ↓reduceIte, xorVec_invol]; exact U.2.2
  have h := ctx.hOutTerm_eq (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) (U.1.1, isDst)
    U.1.2.2.1 (ctx.uPos_not_frozen U isDst) hg hact hch
  cases isDst
  · simpa only [uPos, uBlk, uOutSlotOff, uRank, uSubC, eMinEdge, C_out, bxOf, F, Y, Bool.false_eq_true, ↓reduceIte] using h
  · simpa only [uPos, uBlk, uOutSlotOff, uRank, uSubC, eMinEdge, C_out, bxOf, F, Y, ↓reduceIte, xorVec_invol] using h

private noncomputable def uGoodEndpt (U : ctx.ActUnit) (isDst : Bool) (hg : ctx.uIsBad U isDst = false) :
    ctx.GoodEndpt (ctx.uGoodBase U isDst hg)
      (ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst))
      (ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1) :=
  ⟨(ctx.uBlk U isDst, ctx.uActIdx U isDst, U.1.2.2),
    ctx.uIsZeroAct_false U isDst,
    (ctx.pFullOf_eq_bx_shift (ctx.uPos U isDst) (ctx.uBlk U isDst)).symm,
    rfl,
    (U.1.1, isDst), ctx.actIdxEnd_spec U.1.1 U.2.1 isDst,
    by cases isDst
       · exact U.2.2
       · simp only [edgeWidthAt, uBlk, ↓reduceIte, xorVec_invol]; exact U.2.2,
    rfl⟩

private noncomputable def endptToUnit (gb : ctx.GoodBase) (a j : Fin ctx.Y)
    (ep : ctx.GoodEndpt gb a j) : ctx.ActUnit × Bool :=
  let pr := ep.2.2.2.2.choose
  let hpr := ep.2.2.2.2.choose_spec
  let xSrc := if pr.2 then xorVec ep.1.1 (ctx.shift pr.1) else ep.1.1
  (⟨(pr.1, xSrc, ep.1.2.2),
    (ctx.isActEdge_of_actInc gb.2.1 hpr.1).1,
    by cases hp2 : pr.2
       · dsimp only [xSrc]; rw [hp2] at hpr ⊢; exact hpr.2.1
       · dsimp only [xSrc]; rw [hp2] at hpr ⊢; exact hpr.2.1⟩,
   pr.2)

private lemma endptToUnit_uGoodEndpt (U : ctx.ActUnit) (isDst : Bool) (hg : ctx.uIsBad U isDst = false) :
    ctx.endptToUnit _ _ _ (ctx.uGoodEndpt U isDst hg) = (U, isDst) := by
  have hpr_eq : (ctx.uGoodEndpt U isDst hg).2.2.2.2.choose = (U.1.1, isDst) := by
    have h1 := (ctx.uGoodEndpt U isDst hg).2.2.2.2.choose_spec.1
    dsimp only [uGoodBase, uGoodEndpt, uPos, uActIdx] at h1
    have h2 := ctx.actIdxEnd_spec U.1.1 U.2.1 isDst
    rw [h1] at h2; exact Option.some.inj h2
  have he1 : (ctx.uGoodEndpt U isDst hg).2.2.2.2.choose.1 = U.1.1 := congrArg Prod.fst hpr_eq
  have he2 : (ctx.uGoodEndpt U isDst hg).2.2.2.2.choose.2 = isDst := congrArg Prod.snd hpr_eq
  unfold endptToUnit; dsimp only
  refine Prod.ext (Subtype.ext (Prod.ext he1 (Prod.ext ?_ rfl))) he2
  dsimp only; rw [he1, he2]; cases isDst
  · rfl
  · dsimp only [uGoodEndpt, uBlk]; exact xorVec_invol _ _

private lemma endptToUnit_good_props (gb : ctx.GoodBase) (a j : Fin ctx.Y) (ep : ctx.GoodEndpt gb a j) :
    let ui := ctx.endptToUnit gb a j ep
    ctx.uPos ui.1 ui.2 = gb.1.1 ∧
    ctx.uBlk ui.1 ui.2 = ep.1.1 ∧
    ctx.uActIdx ui.1 ui.2 = ep.1.2.1 ∧
    ctx.uIsBad ui.1 ui.2 = false ∧
    ctx.uGoodBase ui.1 ui.2 (by
      have hpr := ep.2.2.2.2.choose_spec
      have hpos : ctx.uPos ui.1 ui.2 = gb.1.1 := by
        have h2 := (ctx.isActEdge_of_actInc gb.2.1 hpr.1).2
        dsimp only [ui, endptToUnit, uPos]; cases hp2 : ep.2.2.2.2.choose.2 <;> simpa [hp2] using h2
      have hblk : ctx.uBlk ui.1 ui.2 = ep.1.1 := by
        dsimp only [ui, endptToUnit, uBlk]; cases ep.2.2.2.2.choose.2
        · rfl
        · exact xorVec_invol _ _
      dsimp only [uIsBad, uBaseP]; rw [hpos, hblk, ep.2.2.1]; exact gb.2.2.2) = gb ∧
    ctx.termOf (ctx.uPos ui.1 ui.2) (ctx.uBlk ui.1 ui.2) = a ∧
    ctx.unitOutTerm (ctx.uPos ui.1 ui.2) (ctx.uBlk ui.1 ui.2) (ctx.uActIdx ui.1 ui.2) ui.1.1.2.2.1 = j := by
  set ui := ctx.endptToUnit gb a j ep
  have hpr := ep.2.2.2.2.choose_spec
  have hpos : ctx.uPos ui.1 ui.2 = gb.1.1 := by
    have h2 := (ctx.isActEdge_of_actInc gb.2.1 hpr.1).2
    dsimp only [ui, endptToUnit, uPos]; cases hp2 : ep.2.2.2.2.choose.2 <;> simpa [hp2] using h2
  have hblk : ctx.uBlk ui.1 ui.2 = ep.1.1 := by
    dsimp only [ui, endptToUnit, uBlk]; cases ep.2.2.2.2.choose.2
    · rfl
    · exact xorVec_invol _ _
  have haidx : ctx.uActIdx ui.1 ui.2 = ep.1.2.1 := by
    symm; apply ctx.actIdxEnd_unique
    change ctx.actInc (ctx.uPos ui.1 ui.2) ep.1.2.1 = some (ep.2.2.2.2.choose.1, ep.2.2.2.2.choose.2)
    rw [hpos]; exact hpr.1
  have hgood : ctx.uIsBad ui.1 ui.2 = false := by
    dsimp only [uIsBad, uBaseP]; rw [hpos, hblk, ep.2.2.1]; exact gb.2.2.2
  refine ⟨hpos, hblk, haidx, hgood, ?_, ?_, ?_⟩
  · apply Subtype.ext; apply Prod.ext hpos; apply Prod.ext
    · apply Fin.ext; dsimp only [uGoodBase, uPLo]
      rw [hpos, hblk, ep.2.2.1]; dsimp only [pFullOf]
      rw [Nat.shiftLeft_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt gb.2.2.1]
    · dsimp only [uGoodBase, uXOut]
      have hbx_eq : ctx.bxOf ep.1.1 >>> ctx.eV gb.1.1 = ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1 := ep.2.2.1
      have hdiv : bitsToNat gb.1.2.2 = bitsToNat (ctx.xOutOf ep.1.1) := by
        calc bitsToNat gb.1.2.2
            = (bitsToNat gb.1.2.2 * 2 ^ ctx.jV gb.1.1 + gb.1.2.1.1) / 2 ^ ctx.jV gb.1.1 := by
                rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt gb.2.2.1, add_zero]
          _ = ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1 >>> ctx.jV gb.1.1 := by
                rw [Nat.shiftRight_eq_div_pow]; dsimp only [pFullOf]; rw [Nat.shiftLeft_eq]
          _ = (ctx.bxOf ep.1.1 >>> ctx.eV gb.1.1) >>> ctx.jV gb.1.1 :=
                congrArg (· >>> ctx.jV gb.1.1) hbx_eq.symm
          _ = bitsToNat (ctx.xOutOf ep.1.1) := ctx.bx_shift_div_eq_xOut gb.1.1 ep.1.1
      rw [hblk]
      exact (natToBits_bitsToNat _).symm.trans
        ((congrArg natToBits hdiv.symm).trans (natToBits_bitsToNat _))
  · rw [hpos, hblk]; exact ep.2.2.2.1
  · rw [hpos, hblk, haidx]; exact hpr.2.2

/-! Host graph (`HostEdge`) and atomic outer wires (`AtomWire`) -/

private abbrev BgGuard (e : Fin ctx.E) (sl₁ : Fin (2 * ctx.r)) (rc₁ : Fin (K_rc ctx.s_c)) : Prop :=
  ctx.isActEdge e = true ∧
  ctx.jV (ctx.src e) ≤ depthOfSlot sl₁.1 ∧ depthOfSlot sl₁.1 ≤ ctx.ϱ ∧
  ∃ p₂ : ℕ, p₂ < 2 ^ ctx.jV (ctx.dst e) ∧
    applyRelCode ctx.ϱ ctx.s_c (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1) (ctx.τLo e) rc₁.1 =
      some (ctx.jV (ctx.dst e), p₂)

private abbrev GbGuard (e : Fin ctx.E) (sl₂ : Fin (2 * ctx.r)) (rc₂ : Fin (K_rc ctx.s_c)) : Prop :=
  ctx.isActEdge e = true ∧
  ctx.jV (ctx.dst e) ≤ depthOfSlot sl₂.1 ∧ depthOfSlot sl₂.1 ≤ ctx.ϱ ∧
  ∃ p₁ : ℕ, p₁ < 2 ^ ctx.jV (ctx.src e) ∧
    applyRelCode ctx.ϱ ctx.s_c (depthOfSlot sl₂.1) (prefixOfSlot sl₂.1) (ctx.τLo e) rc₂.1 =
      some (ctx.jV (ctx.src e), p₁)

private abbrev BbGuard (e : Fin ctx.E) (sl₁ : Fin (2 * ctx.r)) (rc₁ : Fin (K_rc ctx.s_c)) : Prop :=
  ctx.isActEdge e = true ∧ depthOfSlot sl₁.1 ≤ ctx.ϱ ∧
  ∃ jp : ℕ × ℕ,
    applyRelCode ctx.ϱ ctx.s_c (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1) (ctx.τLo e) rc₁.1 = some jp

private abbrev TethGuard (e : Fin ctx.E) (sl_f : Fin (2 * ctx.r)) (rc_f : Fin (K_rc ctx.s_teth))
    (kind : Option (Fin ctx.Y)) : Prop :=
  ctx.isTether e = true ∧ depthOfSlot sl_f.1 ≤ ctx.ϱ ∧
  ∃ jp : ℕ × ℕ,
    applyRelCode ctx.ϱ ctx.s_teth (depthOfSlot sl_f.1) (prefixOfSlot sl_f.1) (ctx.τLo e) rc_f.1 = some jp ∧
    (∀ a : Fin ctx.Y, kind = some a → jp.1 = ctx.jV (ctx.tethActPos e))

private abbrev GgGuard (e : Fin ctx.E) (p_lo₁ subC₁ : Fin ctx.r) (t : Fin ctx.Y) : Prop :=
  ctx.isActEdge e = true ∧ p_lo₁.1 < 2 ^ ctx.jV (ctx.src e) ∧
  subC₁.1 < 2 ^ (ctx.eV (ctx.src e) - ctx.eMinEdge e) ∧ t.1 < ctx.qOfEdge e

private abbrev ContUpAttGuard (v : Fin ctx.H) (aIdx : Fin ctx.Δ) (subC : Fin ctx.r) (t : Fin ctx.Y) : Prop :=
  ctx.isFrozen v = false ∧
  ∃ pr : Fin ctx.E × Bool, ctx.actInc v aIdx = some pr ∧
    subC.1 < 2 ^ (ctx.eV v - ctx.eMinEdge pr.1) ∧ t.1 < ctx.qOfEdge pr.1

private def ActPos := { v : Fin ctx.H // ctx.isFrozen v = false }
private def ContUpAttData :=
  { t : Fin ctx.H × Fin ctx.r × Fin ctx.Δ × Fin ctx.r × Fin ctx.Y //
    ctx.ContUpAttGuard t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 }
private def GgData :=
  { t : Fin ctx.E × Fin ctx.r × Fin ctx.r × Fin ctx.Y //
    ctx.GgGuard t.1 t.2.1 t.2.2.1 t.2.2.2 }
private def BgData :=
  { t : Fin ctx.E × Fin (2 * ctx.r) × Fin (K_rc ctx.s_c) //
    ctx.BgGuard t.1 t.2.1 t.2.2 }
private def GbData :=
  { t : Fin ctx.E × Fin (2 * ctx.r) × Fin (K_rc ctx.s_c) //
    ctx.GbGuard t.1 t.2.1 t.2.2 }
private def BbData :=
  { t : Fin ctx.E × Fin (2 * ctx.r) × Fin (K_rc ctx.s_c) //
    ctx.BbGuard t.1 t.2.1 t.2.2 }
private def TethData :=
  { t : Fin ctx.E × Fin (2 * ctx.r) × Fin (K_rc ctx.s_teth) × Option (Fin ctx.Y) //
    ctx.TethGuard t.1 t.2.1 t.2.2.1 t.2.2.2 }

private noncomputable instance : Fintype ctx.ActPos := Subtype.fintype _
private noncomputable instance : Fintype ctx.ContUpAttData := Subtype.fintype _
private noncomputable instance : Fintype ctx.GgData := Subtype.fintype _
private noncomputable instance : Fintype ctx.BgData := Subtype.fintype _
private noncomputable instance : Fintype ctx.GbData := Subtype.fintype _
private noncomputable instance : Fintype ctx.BbData := Subtype.fintype _
private noncomputable instance : Fintype ctx.TethData := Subtype.fintype _

private abbrev HostEdge :=
  HostEdgeRaw ctx.ActPos ctx.OuterRotInt ctx.ContUpAttData ctx.GgData ctx.BgData ctx.GbData
    ctx.BbData ctx.TethData ctx.r ctx.Y ctx.w₀ ctx.h_row ctx.y ctx.h_rc ctx.h_bad

private noncomputable def hostSrcSlot : ctx.HostEdge → Fin ctx.H × ctx.LSlot
  | .inRowRoot v p a => (v.1, .inTerm p a)
  | .inRowTree v p a e => (v.1, .inRowT p a (treeEdgeSrc ctx.h_row e))
  | .inRowAtt v p a lane => (v.1, .inRowT p a (treeLeafNode ctx.h_row ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩))
  | .rotInt v p ie => (v.1, .rotVert p (rotIntV1 ctx.ℛ ctx.hℛ_touch ie.1))
  | .outRowAtt v p j lane =>
      let huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.2
      (v.1, .rotVert p (outPayPort ctx.ℛ huniq j lane).1)
  | .outRowTree v p j e => (v.1, .outRowT p j (treeEdgeSrc ctx.h_row e))
  | .outRowRoot v p j => (v.1, .outRowT p j ⟨0, by dsimp only [treeNumNodes]; have : 1 ≤ 2 ^ (ctx.h_row + 1) := Nat.one_le_two_pow; omega⟩)
  | .contUpAtt d =>
      let hpr := d.2.2.choose_spec
      let jVal := ctx.contactOff d.1.1 d.1.2.2.1 d.1.2.2.2.1.1 + d.1.2.2.2.2.1
      (d.1.1, .outTerm d.1.2.1 ⟨jVal, lt_of_lt_of_le (ctx.contactOff_add_lt_Y d.1.1 d.2.1 d.1.2.2.1 _ hpr.1 _ _ hpr.2.1 hpr.2.2) (Nat.div_le_self _ _)⟩)
  | .contUpTree v p c e => (v.1, .contUpT p c (treeEdgeSrc ctx.y e))
  | .contBridge v p c => (v.1, .contUpT p c ⟨0, by dsimp only [treeNumNodes]; have : 1 ≤ 2 ^ (ctx.y + 1) := Nat.one_le_two_pow; omega⟩)
  | .contLoTree v p c e => (v.1, .contLoT p c (treeEdgeSrc ctx.h_rc e))
  | .badTreeRoot v sl => (v.1, .colSlot sl)
  | .badTreeEdge v sl e => (v.1, .badTree sl (treeEdgeSrc ctx.h_bad e))
  | .ggEdge d =>
      let e := d.1.1; let he := d.2.1; let aIdx₁ := ctx.actIdxEnd e he false
      let j₁ := ctx.contactOff (ctx.src e) aIdx₁ d.1.2.2.1.1 + d.1.2.2.2.1
      (ctx.src e, .outTerm d.1.2.1 ⟨j₁, lt_of_lt_of_le
        (ctx.contactOff_add_lt_Y (ctx.src e) (ctx.isFrozen_of_actEdge he).1 aIdx₁ (e, false)
          (ctx.actIdxEnd_spec e he false) _ _ d.2.2.2.1 d.2.2.2.2) (Nat.div_le_self _ _)⟩)
  | .bgEdge d =>
      let e := d.1.1; let he := d.2.1; let aIdx₁ := ctx.actIdxEnd e he false
      let leaf₁ := aIdx₁.1 * K_rc ctx.s_c + d.1.2.2.1
      (ctx.src e, .badTree d.1.2.1 (treeLeafNode ctx.h_bad ⟨leaf₁, lt_of_lt_of_le
        (by have h1 : (aIdx₁.1 + 1) * K_rc ctx.s_c ≤ ctx.Δ * K_rc ctx.s_c := Nat.mul_le_mul_right _ aIdx₁.2
            rw [Nat.succ_mul] at h1; have := d.1.2.2.2; omega) ctx.delta_Krc_le_pow_hBad⟩))
  | .gbEdge d =>
      let e := d.1.1; let he := d.2.1; let aIdx₁ := ctx.actIdxEnd e he false
      let sl₂ := d.1.2.1; let rc₂ := d.1.2.2
      let p₁ := d.2.2.2.2.choose; let hp₁ := d.2.2.2.2.choose_spec
      let hsym := applyRelCode_symm d.2.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hp₁.2
      let subC₁ := subCOfBad ctx.ϱ (ctx.eV (ctx.dst e)) (ctx.eV (ctx.src e)) (depthOfSlot sl₂.1) (prefixOfSlot sl₂.1) (ctx.τLo e)
      let cIdx₁ := ctx.contactOff (ctx.src e) aIdx₁ subC₁
      let rc₁ := relCodeOf ctx.ϱ ctx.s_c (ctx.jV (ctx.src e)) (depthOfSlot sl₂.1) (prefixOfSlot sl₂.1) (ctx.τLo e)
      have hsub1 : subC₁ < 2 ^ (ctx.eV (ctx.src e) - ctx.eMinEdge e) := by
        simpa only [eMinEdge, min_comm (ctx.eV (ctx.dst e))] using
          subCOfBad_lt ctx.ϱ (ctx.eV (ctx.dst e)) (ctx.eV (ctx.src e)) (depthOfSlot sl₂.1) (prefixOfSlot sl₂.1) (ctx.τLo e)
      (ctx.src e, .contLoT
        ⟨p₁, lt_of_lt_of_le hp₁.1 (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩
        ⟨cIdx₁, lt_of_lt_of_le (by
          have h := ctx.contactOff_add_lt_Y (ctx.src e) (ctx.isFrozen_of_actEdge he).1 aIdx₁ (e, false)
            (ctx.actIdxEnd_spec e he false) subC₁ 0 hsub1 (ctx.hq_pos e)
          omega) (Nat.div_le_self _ _)⟩
        (treeLeafNode ctx.h_rc ⟨rc₁, lt_of_lt_of_le hsym.2.2.1 ctx.Krc_le_pow_hRc⟩))
  | .bbEdge d =>
      let e := d.1.1; let he := d.2.1; let aIdx₁ := ctx.actIdxEnd e he false
      let leaf₁ := aIdx₁.1 * K_rc ctx.s_c + d.1.2.2.1
      (ctx.src e, .badTree d.1.2.1 (treeLeafNode ctx.h_bad ⟨leaf₁, lt_of_lt_of_le
        (by have h1 : (aIdx₁.1 + 1) * K_rc ctx.s_c ≤ ctx.Δ * K_rc ctx.s_c := Nat.mul_le_mul_right _ aIdx₁.2
            rw [Nat.succ_mul] at h1; have := d.1.2.2.2; omega) ctx.delta_Krc_le_pow_hBad⟩))
  | .tethEdge d =>
      let e := d.1.1; let sl_f := d.1.2.1; let kind := d.1.2.2.2
      let jp := d.2.2.2.choose; let hjp := d.2.2.2.choose_spec
      let hsym := applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hjp.1
      if ctx.isFrozen (ctx.src e) then
        (ctx.src e, .colSlot sl_f)
      else
        (ctx.src e, Option.elim kind
          (.colSlot ⟨colSlot jp.1 jp.2, (depth_prefix_colSlot hsym.1 hsym.2.1).2.2⟩)
          (fun a => .inTerm ⟨jp.2, lt_of_lt_of_le hsym.2.1 (Nat.pow_le_pow_right (by omega) hsym.1)⟩ a))

private noncomputable def hostDstSlot : ctx.HostEdge → Fin ctx.H × ctx.LSlot
  | .inRowRoot v p a => (v.1, .inRowT p a ⟨0, by dsimp only [treeNumNodes]; have : 1 ≤ 2 ^ (ctx.h_row + 1) := Nat.one_le_two_pow; omega⟩)
  | .inRowTree v p a e => (v.1, .inRowT p a (treeEdgeDst ctx.h_row e))
  | .inRowAtt v p a lane =>
      let huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.1
      (v.1, .rotVert p (inPayPort ctx.ℛ huniq a lane).1)
  | .rotInt v p ie => (v.1, .rotVert p (rotIntV2 ctx.ℛ ctx.hℛ_touch ie.1))
  | .outRowAtt v p j lane => (v.1, .outRowT p j (treeLeafNode ctx.h_row ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩))
  | .outRowTree v p j e => (v.1, .outRowT p j (treeEdgeDst ctx.h_row e))
  | .outRowRoot v p j => (v.1, .outTerm p j)
  | .contUpAtt d =>
      let hpr := d.2.2.choose_spec
      let cIdx := ctx.contactOff d.1.1 d.1.2.2.1 d.1.2.2.2.1.1
      (d.1.1, .contUpT d.1.2.1
        ⟨cIdx, lt_of_lt_of_le (by
          have h := ctx.contactOff_add_lt_Y d.1.1 d.2.1 d.1.2.2.1 _ hpr.1 _ 0 hpr.2.1 (ctx.hq_pos _)
          omega) (Nat.div_le_self _ _)⟩
        (treeLeafNode ctx.y d.1.2.2.2.2))
  | .contUpTree v p c e => (v.1, .contUpT p c (treeEdgeDst ctx.y e))
  | .contBridge v p c => (v.1, .contLoT p c ⟨0, by dsimp only [treeNumNodes]; have : 1 ≤ 2 ^ (ctx.h_rc + 1) := Nat.one_le_two_pow; omega⟩)
  | .contLoTree v p c e => (v.1, .contLoT p c (treeEdgeDst ctx.h_rc e))
  | .badTreeRoot v sl => (v.1, .badTree sl ⟨0, by dsimp only [treeNumNodes]; have : 1 ≤ 2 ^ (ctx.h_bad + 1) := Nat.one_le_two_pow; omega⟩)
  | .badTreeEdge v sl e => (v.1, .badTree sl (treeEdgeDst ctx.h_bad e))
  | .ggEdge d =>
      let e := d.1.1; let he := d.2.1; let aIdx₂ := ctx.actIdxEnd e he true
      let pr := ggPartner ctx.ϱ (ctx.eV (ctx.src e)) (ctx.eV (ctx.dst e)) d.1.2.1.1 d.1.2.2.1.1 (ctx.τLo e)
      let hb := ggPartner_bounds (ctx.heV_bounds (ctx.src e)).2 (ctx.heV_bounds (ctx.dst e)).2 d.2.2.1 d.2.2.2.1
      have hsub2 : pr.2 < 2 ^ (ctx.eV (ctx.dst e) - ctx.eMinEdge e) := hb.2
      let j₂ := ctx.contactOff (ctx.dst e) aIdx₂ pr.2 + d.1.2.2.2.1
      (ctx.dst e, .outTerm
        ⟨pr.1, lt_of_lt_of_le hb.1 (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩
        ⟨j₂, lt_of_lt_of_le (ctx.contactOff_add_lt_Y (ctx.dst e) (ctx.isFrozen_of_actEdge he).2 aIdx₂ (e, true)
          (ctx.actIdxEnd_spec e he true) pr.2 d.1.2.2.2.1 hsub2 d.2.2.2.2) (Nat.div_le_self _ _)⟩)
  | .bgEdge d =>
      let e := d.1.1; let he := d.2.1; let aIdx₂ := ctx.actIdxEnd e he true
      let sl₁ := d.1.2.1
      let p₂ := d.2.2.2.2.choose; let hp₂ := d.2.2.2.2.choose_spec
      let hsym := applyRelCode_symm d.2.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hp₂.2
      let subC₂ := subCOfBad ctx.ϱ (ctx.eV (ctx.src e)) (ctx.eV (ctx.dst e)) (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1) (ctx.τLo e)
      let cIdx₂ := ctx.contactOff (ctx.dst e) aIdx₂ subC₂
      let rc₂ := relCodeOf ctx.ϱ ctx.s_c (ctx.jV (ctx.dst e)) (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1) (ctx.τLo e)
      have hsub2 : subC₂ < 2 ^ (ctx.eV (ctx.dst e) - ctx.eMinEdge e) :=
        subCOfBad_lt ctx.ϱ (ctx.eV (ctx.src e)) (ctx.eV (ctx.dst e)) (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1) (ctx.τLo e)
      (ctx.dst e, .contLoT
        ⟨p₂, lt_of_lt_of_le hp₂.1 (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩
        ⟨cIdx₂, lt_of_lt_of_le (by
          have h := ctx.contactOff_add_lt_Y (ctx.dst e) (ctx.isFrozen_of_actEdge he).2 aIdx₂ (e, true)
            (ctx.actIdxEnd_spec e he true) subC₂ 0 hsub2 (ctx.hq_pos e)
          omega) (Nat.div_le_self _ _)⟩
        (treeLeafNode ctx.h_rc ⟨rc₂, lt_of_lt_of_le hsym.2.2.1 ctx.Krc_le_pow_hRc⟩))
  | .gbEdge d =>
      let e := d.1.1; let he := d.2.1; let aIdx₂ := ctx.actIdxEnd e he true
      let leaf₂ := aIdx₂.1 * K_rc ctx.s_c + d.1.2.2.1
      (ctx.dst e, .badTree d.1.2.1 (treeLeafNode ctx.h_bad ⟨leaf₂, lt_of_lt_of_le
        (by have h1 : (aIdx₂.1 + 1) * K_rc ctx.s_c ≤ ctx.Δ * K_rc ctx.s_c := Nat.mul_le_mul_right _ aIdx₂.2
            rw [Nat.succ_mul] at h1; have := d.1.2.2.2; omega) ctx.delta_Krc_le_pow_hBad⟩))
  | .bbEdge d =>
      let e := d.1.1; let he := d.2.1; let aIdx₂ := ctx.actIdxEnd e he true
      let sl₁ := d.1.2.1
      let jp := d.2.2.2.choose; let hjp := d.2.2.2.choose_spec
      let hsym := applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hjp
      let sl₂ : Fin (2 * ctx.r) := ⟨colSlot jp.1 jp.2, (depth_prefix_colSlot hsym.1 hsym.2.1).2.2⟩
      let rc₂ := relCodeOf ctx.ϱ ctx.s_c jp.1 (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1) (ctx.τLo e)
      let leaf₂ := aIdx₂.1 * K_rc ctx.s_c + rc₂
      (ctx.dst e, .badTree sl₂ (treeLeafNode ctx.h_bad ⟨leaf₂, lt_of_lt_of_le
        (by have h1 : (aIdx₂.1 + 1) * K_rc ctx.s_c ≤ ctx.Δ * K_rc ctx.s_c := Nat.mul_le_mul_right _ aIdx₂.2
            rw [Nat.succ_mul] at h1
            have hrc2 : rc₂ < K_rc ctx.s_c := hsym.2.2.1
            omega) ctx.delta_Krc_le_pow_hBad⟩))
  | .tethEdge d =>
      let e := d.1.1; let sl_f := d.1.2.1; let kind := d.1.2.2.2
      let jp := d.2.2.2.choose; let hjp := d.2.2.2.choose_spec
      let hsym := applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hjp.1
      if ctx.isFrozen (ctx.src e) then
        (ctx.dst e, Option.elim kind
          (.colSlot ⟨colSlot jp.1 jp.2, (depth_prefix_colSlot hsym.1 hsym.2.1).2.2⟩)
          (fun a => .inTerm ⟨jp.2, lt_of_lt_of_le hsym.2.1 (Nat.pow_le_pow_right (by omega) hsym.1)⟩ a))
      else
        (ctx.dst e, .colSlot sl_f)

private def hostShift : ctx.HostEdge → (Fin ctx.μ_out → Bool)
  | .ggEdge d => ctx.shiftOutOf d.1.1
  | .bgEdge d => ctx.shiftOutOf d.1.1
  | .gbEdge d => ctx.shiftOutOf d.1.1
  | .bbEdge d => ctx.shiftOutOf d.1.1
  | .tethEdge d => ctx.shiftOutOf d.1.1
  | _ => fun _ => false

private noncomputable def hostSrc (he : ctx.HostEdge) : Fin (ctx.c_H_res * ctx.r * ctx.H) :=
  ctx.posEquiv (ctx.hostSrcSlot he)

private noncomputable def hostDst (he : ctx.HostEdge) : Fin (ctx.c_H_res * ctx.r * ctx.H) :=
  ctx.posEquiv (ctx.hostDstSlot he)

/-! Atomic outer wires (`AtomWire`) -/

private inductive UnitStep (h_bad h_rc y : ℕ) where
  | ggCross
  | badRoot    (isDst : Bool)
  | badTree    (isDst : Bool) (lev : Fin h_bad)
  | bgCross
  | gbCross
  | bbCross
  | contLo     (isDst : Bool) (lev : Fin h_rc)
  | contBridge (isDst : Bool)
  | contUp     (isDst : Bool) (lev : Fin y)
  | contUpAtt  (isDst : Bool)
  deriving DecidableEq

private def unitStepSumEquiv (h_bad h_rc y : ℕ) :
    UnitStep h_bad h_rc y ≃
      (Unit ⊕ Bool ⊕ (Bool × Fin h_bad) ⊕ Unit ⊕ Unit ⊕ Unit ⊕
       (Bool × Fin h_rc) ⊕ Bool ⊕ (Bool × Fin y) ⊕ Bool) where
  toFun
    | .ggCross => Sum.inl ()
    | .badRoot b => Sum.inr (Sum.inl b)
    | .badTree b l => Sum.inr (Sum.inr (Sum.inl (b, l)))
    | .bgCross => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .gbCross => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | .bbCross => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    | .contLo b l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, l)))))))
    | .contBridge b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))))))
    | .contUp b l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, l)))))))))
    | .contUpAtt b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))))))
  invFun
    | Sum.inl () => .ggCross
    | Sum.inr (Sum.inl b) => .badRoot b
    | Sum.inr (Sum.inr (Sum.inl (b, l))) => .badTree b l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .bgCross
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .gbCross
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => .bbCross
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, l))))))) => .contLo b l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))))) => .contBridge b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, l))))))))) => .contUp b l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))))))) => .contUpAtt b
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with s | s | s | s | s | s | s | s | s | s <;> rfl

private instance instFintypeUnitStep (h_bad h_rc y : ℕ) : Fintype (UnitStep h_bad h_rc y) :=
  Fintype.ofEquiv _ (unitStepSumEquiv h_bad h_rc y).symm

private def unitStepValid {h_bad h_rc y : ℕ} (bSrc bDst : Bool) : UnitStep h_bad h_rc y → Bool
  | .ggCross => !bSrc && !bDst
  | .badRoot false => bSrc
  | .badRoot true => bDst
  | .badTree false _ => bSrc
  | .badTree true _ => bDst
  | .bgCross => bSrc && !bDst
  | .gbCross => !bSrc && bDst
  | .bbCross => bSrc && bDst
  | .contLo false _ => !bSrc && bDst
  | .contLo true _ => bSrc && !bDst
  | .contBridge false => !bSrc && bDst
  | .contBridge true => bSrc && !bDst
  | .contUp false _ => !bSrc && bDst
  | .contUp true _ => bSrc && !bDst
  | .contUpAtt false => !bSrc && bDst
  | .contUpAtt true => bSrc && !bDst

private def UnitWireData :=
  { p : ctx.ActUnit × UnitStep ctx.h_bad ctx.h_rc ctx.y //
    unitStepValid (ctx.uIsBad p.1 false) (ctx.uIsBad p.1 true) p.2 = true }

private noncomputable instance : Fintype ctx.UnitWireData := Subtype.fintype _

private abbrev AtomWire :=
  AtomWireRaw ctx.GoodBase ctx.OuterRotInt ctx.UnitWireData ctx.TethInst
    ctx.Y ctx.L_slices ctx.w₀ ctx.h_row

private def atomWWidth : ctx.AtomWire → ℕ
  | .tethW T => ctx.width T.1.1 T.1.2
  | _ => ctx.u

private noncomputable def tethHostOf (e : Fin ctx.E) (he : ctx.isTether e = true) (xSrc : Fin ctx.μ → Bool) :
    ctx.HostEdge :=
  let xDst := xorVec xSrc (ctx.shift e)
  let xF := if ctx.isFrozen (ctx.src e) then xSrc else xDst
  let xA := if ctx.isFrozen (ctx.src e) then xDst else xSrc
  let vF := ctx.tethFrozPos e
  let vA := ctx.tethActPos e
  let jF := ctx.jUnm vF xF
  let pF := (ctx.bxOf xF >>> (ctx.ϱ - jF)) % 2 ^ jF
  let jA := ctx.jUnm vA xA
  let pA := (ctx.bxOf xA >>> (ctx.ϱ - jA)) % 2 ^ jA
  let slF : Fin (2 * ctx.r) := ⟨colSlot jF pF,
    (depth_prefix_colSlot (ctx.hjUnm_bounds vF xF).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))).2.2⟩
  let rcF_val := relCodeOf ctx.ϱ ctx.s_teth jF jA pA (ctx.τLo e)
  have hsm := ctx.hjUnm_smooth e xSrc
  have hst : (if (ctx.isFrozen (ctx.src e) != ctx.isFrozen (ctx.dst e)) then
      64 * Nat.clog 2 (4 * ctx.D_full) else scOf ctx.Δ) = ctx.s_teth := by
    dsimp only [isTether] at he; rw [he]; rfl
  have hrc_spec : rcF_val < K_rc ctx.s_teth ∧ applyRelCode ctx.ϱ ctx.s_teth jF pF (ctx.τLo e) rcF_val = some (jA, pA) := by
    dsimp only at hsm; rw [hst] at hsm
    rcases ctx.isTether_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [rcF_val, jF, pF, jA, pA, vF, vA, xF, xA, tethFrozPos, tethActPos, h1, ↓reduceIte]
      exact ⟨hsm.2.2.1, hsm.2.2.2.1⟩
    · simp only [rcF_val, jF, pF, jA, pA, vF, vA, xF, xA, tethFrozPos, tethActPos, h1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hsm.2.2.2.2.1, hsm.2.2.2.2.2⟩
  let kind : Option (Fin ctx.Y) :=
    if ctx.isBad vA (ctx.bxOf xA >>> ctx.eV vA) = false then some (ctx.termOf vA xA) else none
  have hdpF := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := jF) (p := pF)
    (ctx.hjUnm_bounds vF xF).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
  .tethEdge ⟨(e, slF, ⟨rcF_val, hrc_spec.1⟩, kind), he,
    by dsimp only [slF]; rw [hdpF.1]; exact (ctx.hjUnm_bounds vF xF).2.1,
    (jA, pA),
    by dsimp only [slF]; rw [hdpF.1, hdpF.2.1]; exact hrc_spec.2,
    fun _ ha => by
      dsimp only [kind] at ha; split_ifs at ha with hg
      · exact ctx.hjUnm_good vA xA hg⟩

private noncomputable def atomWHost : ctx.AtomWire → ctx.HostEdge
  | .inRowRootW gb a _ _ => .inRowRoot ⟨gb.1.1, gb.2.1⟩ gb.1.2.1 a
  | .inRowTreeW gb a _ lane lev =>
      .inRowTree ⟨gb.1.1, gb.2.1⟩ gb.1.2.1 a (treeStepEdge ctx.h_row ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩ lev)
  | .inRowAttW gb a _ lane => .inRowAtt ⟨gb.1.1, gb.2.1⟩ gb.1.2.1 a lane
  | .rotIntW gb _ ie => .rotInt ⟨gb.1.1, gb.2.1⟩ gb.1.2.1 ie
  | .outRowAttW gb j _ lane => .outRowAtt ⟨gb.1.1, gb.2.1⟩ gb.1.2.1 j lane
  | .outRowTreeW gb j _ lane lev =>
      .outRowTree ⟨gb.1.1, gb.2.1⟩ gb.1.2.1 j (treeStepEdge ctx.h_row ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩ lev)
  | .outRowRootW gb j _ _ => .outRowRoot ⟨gb.1.1, gb.2.1⟩ gb.1.2.1 j
  | .tethW T => ctx.tethHostOf T.1.1 T.2.1 T.1.2
  | .unitW d =>
      let U := d.1.1; let e := U.1.1; let he := U.2.1; let hval := d.2
      match hs : d.1.2 with
      | .ggCross =>
          have hb : ctx.uIsBad U false = false := by
            rw [hs] at hval; simp only [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hval; exact hval.1
          have hout := ctx.uOutTerm_good_spec U false hb
          .ggEdge ⟨(e, ctx.uPLo U false,
              ⟨ctx.uSubC U false, lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
                (Nat.pow_le_pow_right (by omega) (le_trans (Nat.sub_le _ _) (ctx.heV_bounds _).2))⟩,
              ⟨ctx.uOutSlotOff U, lt_trans hout.1 (ctx.qOfEdge_lt_Y e he)⟩),
            he, Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _), hout.1⟩
      | .badRoot isDst =>
          .badTreeRoot ⟨ctx.uPos U isDst, ctx.uPos_not_frozen U isDst⟩ (ctx.uColSlot U isDst)
      | .badTree isDst lev =>
          let rc := ctx.uRelCode U isDst
          let leaf : Fin (2 ^ ctx.h_bad) :=
            ⟨(ctx.uActIdx U isDst).1 * K_rc ctx.s_c + rc, lt_of_lt_of_le
              (by have h1 : ((ctx.uActIdx U isDst).1 + 1) * K_rc ctx.s_c ≤ ctx.Δ * K_rc ctx.s_c :=
                    Nat.mul_le_mul_right _ (ctx.uActIdx U isDst).2
                  rw [Nat.succ_mul] at h1; have := (ctx.uRelCode_spec U isDst).1; omega)
              ctx.delta_Krc_le_pow_hBad⟩
          .badTreeEdge ⟨ctx.uPos U isDst, ctx.uPos_not_frozen U isDst⟩ (ctx.uColSlot U isDst)
            (treeStepEdge ctx.h_bad leaf lev)
      | .bgCross =>
          have hbd : ctx.uIsBad U true = false := by
            rw [hs] at hval; simp only [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hval; exact hval.2
          have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.uJUnm U false) (p := ctx.uPref U false)
            (ctx.hjUnm_bounds (ctx.src e) U.1.2.1).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
          have hrc := ctx.uRelCode_spec U false
          have hj2 : ctx.uJUnm U true = ctx.jV (ctx.dst e) := ctx.hjUnm_good _ _ hbd
          .bgEdge ⟨(e, ctx.uColSlot U false, ⟨ctx.uRelCode U false, hrc.1⟩),
            he, by dsimp only [uColSlot]; rw [hdp.1]; exact (ctx.hjUnm_bounds _ _).1,
            by dsimp only [uColSlot]; rw [hdp.1]; exact (ctx.hjUnm_bounds _ _).2.1,
            ctx.uPref U true, by rw [← hj2]; exact Nat.mod_lt _ (Nat.two_pow_pos _),
            by dsimp only [uColSlot]; rw [hdp.1, hdp.2.1, ← hj2]; exact hrc.2⟩
      | .gbCross =>
          have hbs : ctx.uIsBad U false = false := by
            rw [hs] at hval; simp only [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hval; exact hval.1
          have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.uJUnm U true) (p := ctx.uPref U true)
            (ctx.hjUnm_bounds (ctx.dst e) (ctx.uBlk U true)).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
          have hrc := ctx.uRelCode_spec U true
          have hj1 : ctx.uJUnm U false = ctx.jV (ctx.src e) := ctx.hjUnm_good _ _ hbs
          .gbEdge ⟨(e, ctx.uColSlot U true, ⟨ctx.uRelCode U true, hrc.1⟩),
            he, by dsimp only [uColSlot]; rw [hdp.1]; exact (ctx.hjUnm_bounds _ _).1,
            by dsimp only [uColSlot]; rw [hdp.1]; exact (ctx.hjUnm_bounds _ _).2.1,
            ctx.uPref U false, by rw [← hj1]; exact Nat.mod_lt _ (Nat.two_pow_pos _),
            by dsimp only [uColSlot]; rw [hdp.1, hdp.2.1, ← hj1]; exact hrc.2⟩
      | .bbCross =>
          have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.uJUnm U false) (p := ctx.uPref U false)
            (ctx.hjUnm_bounds (ctx.src e) U.1.2.1).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
          have hrc := ctx.uRelCode_spec U false
          .bbEdge ⟨(e, ctx.uColSlot U false, ⟨ctx.uRelCode U false, hrc.1⟩),
            he, by dsimp only [uColSlot]; rw [hdp.1]; exact (ctx.hjUnm_bounds _ _).2.1,
            (ctx.uJUnm U true, ctx.uPref U true),
            by dsimp only [uColSlot]; rw [hdp.1, hdp.2.1]; exact hrc.2⟩
      | .contLo isDst lev =>
          have hg : ctx.uIsBad U isDst = false := by
            rw [hs] at hval; cases isDst <;>
              (simp only [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hval; first | exact hval.1 | exact hval.2)
          have hout := ctx.uOutTerm_good_spec U isDst hg
          let cIdx : Fin ctx.Y := ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
            lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hout.2.2) (Nat.div_le_self _ _)⟩
          let rcLeaf : Fin (2 ^ ctx.h_rc) :=
            ⟨ctx.uRelCode U isDst, lt_of_lt_of_le (ctx.uRelCode_spec U isDst).1 ctx.Krc_le_pow_hRc⟩
          .contLoTree ⟨ctx.uPos U isDst, ctx.uPos_not_frozen U isDst⟩ (ctx.uPLo U isDst) cIdx
            (treeStepEdge ctx.h_rc rcLeaf lev)
      | .contBridge isDst =>
          have hg : ctx.uIsBad U isDst = false := by
            rw [hs] at hval; cases isDst <;>
              (simp only [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hval; first | exact hval.1 | exact hval.2)
          have hout := ctx.uOutTerm_good_spec U isDst hg
          let cIdx : Fin ctx.Y := ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
            lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hout.2.2) (Nat.div_le_self _ _)⟩
          .contBridge ⟨ctx.uPos U isDst, ctx.uPos_not_frozen U isDst⟩ (ctx.uPLo U isDst) cIdx
      | .contUp isDst lev =>
          have hg : ctx.uIsBad U isDst = false := by
            rw [hs] at hval; cases isDst <;>
              (simp only [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hval; first | exact hval.1 | exact hval.2)
          have hout := ctx.uOutTerm_good_spec U isDst hg
          let cIdx : Fin ctx.Y := ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
            lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hout.2.2) (Nat.div_le_self _ _)⟩
          let tLeaf : Fin ctx.Y := ⟨ctx.uOutSlotOff U, lt_trans hout.1 (ctx.qOfEdge_lt_Y e he)⟩
          .contUpTree ⟨ctx.uPos U isDst, ctx.uPos_not_frozen U isDst⟩ (ctx.uPLo U isDst) cIdx
            (treeStepEdge ctx.y tLeaf lev)
      | .contUpAtt isDst =>
          have hg : ctx.uIsBad U isDst = false := by
            rw [hs] at hval; cases isDst <;>
              (simp only [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] at hval; first | exact hval.1 | exact hval.2)
          have hout := ctx.uOutTerm_good_spec U isDst hg
          .contUpAtt ⟨(ctx.uPos U isDst, ctx.uPLo U isDst, ctx.uActIdx U isDst,
              ⟨ctx.uSubC U isDst, lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
                (Nat.pow_le_pow_right (by omega) (le_trans (Nat.sub_le _ _) (ctx.heV_bounds _).2))⟩,
              ⟨ctx.uOutSlotOff U, lt_trans hout.1 (ctx.qOfEdge_lt_Y e he)⟩),
            ctx.uPos_not_frozen U isDst, (e, isDst), ctx.actIdxEnd_spec e he isDst,
            Nat.mod_lt _ (Nat.two_pow_pos _), hout.1⟩

private def atomWSrcBlk : ctx.AtomWire → (Fin ctx.μ_out → Bool)
  | .inRowRootW gb _ _ _ => gb.1.2.2
  | .inRowTreeW gb _ _ _ _ => gb.1.2.2
  | .inRowAttW gb _ _ _ => gb.1.2.2
  | .rotIntW gb _ _ => gb.1.2.2
  | .outRowAttW gb _ _ _ => gb.1.2.2
  | .outRowTreeW gb _ _ _ _ => gb.1.2.2
  | .outRowRootW gb _ _ _ => gb.1.2.2
  | .tethW T => ctx.xOutOf T.1.2
  | .unitW d =>
      match d.1.2 with
      | .ggCross => ctx.uXOut d.1.1 false
      | .bgCross => ctx.uXOut d.1.1 false
      | .gbCross => ctx.uXOut d.1.1 false
      | .bbCross => ctx.uXOut d.1.1 false
      | .badRoot isDst => ctx.uXOut d.1.1 isDst
      | .badTree isDst _ => ctx.uXOut d.1.1 isDst
      | .contLo isDst _ => ctx.uXOut d.1.1 isDst
      | .contBridge isDst => ctx.uXOut d.1.1 isDst
      | .contUp isDst _ => ctx.uXOut d.1.1 isDst
      | .contUpAtt isDst => ctx.uXOut d.1.1 isDst

/-! ## Section 3c: Atomic Wire Concatenation, Cell Decomposition, and Port Maps -/

private noncomputable abbrev hostEquiv : ctx.HostEdge ≃ Fin (Fintype.card ctx.HostEdge) :=
  Fintype.equivFin ctx.HostEdge

private noncomputable abbrev atomEquiv : ctx.AtomWire ≃ Fin (Fintype.card ctx.AtomWire) :=
  Fintype.equivFin ctx.AtomWire

private noncomputable abbrev E_out : ℕ := Fintype.card ctx.HostEdge
private noncomputable abbrev numAtomOuter : ℕ := Fintype.card ctx.AtomWire

private noncomputable def src_out (e' : Fin ctx.E_out) : Fin (ctx.c_H_res * ctx.r * ctx.H) :=
  ctx.hostSrc (ctx.hostEquiv.symm e')

private noncomputable def dst_out (e' : Fin ctx.E_out) : Fin (ctx.c_H_res * ctx.r * ctx.H) :=
  ctx.hostDst (ctx.hostEquiv.symm e')

private noncomputable def shift_out (e' : Fin ctx.E_out) : Fin ctx.μ_out → Bool :=
  ctx.hostShift (ctx.hostEquiv.symm e')

private noncomputable def width_out (e' : Fin ctx.E_out) (x' : Fin ctx.μ_out → Bool) : ℕ :=
  concatWidth (fun ao => ctx.hostEquiv (ctx.atomWHost ao)) ctx.atomWSrcBlk ctx.atomWWidth e' x'

private noncomputable def atomWOff (ao : ctx.AtomWire) : ℕ :=
  concatOff (fun a => ctx.hostEquiv (ctx.atomWHost a)) ctx.atomWSrcBlk ctx.atomWWidth ao

private noncomputable def atomWSrc (ao : ctx.AtomWire) :
    Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool) :=
  (ctx.hostSrc (ctx.atomWHost ao), ctx.atomWSrcBlk ao)

private noncomputable def atomWDst (ao : ctx.AtomWire) :
    Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool) :=
  (ctx.hostDst (ctx.atomWHost ao), xorVec (ctx.atomWSrcBlk ao) (ctx.hostShift (ctx.atomWHost ao)))

private abbrev OutPort (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :=
  (Σ' (e' : Fin ctx.E_out) (_ : ctx.src_out e' = v'), Fin (ctx.width_out e' x')) ⊕
  (Σ' (e' : Fin ctx.E_out) (_ : ctx.dst_out e' = v'), Fin (ctx.width_out e' (xorVec x' (ctx.shift_out e'))))

private noncomputable def outPortOfAtom (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (ao : ctx.AtomWire)
    (h : ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x'))
    (off : Fin (ctx.atomWWidth ao)) : ctx.OutPort v' x' :=
  let e' := ctx.hostEquiv (ctx.atomWHost ao)
  have hle : ctx.atomWOff ao + ctx.atomWWidth ao ≤ ctx.width_out e' (ctx.atomWSrcBlk ao) :=
    concatOff_add_le (fun a => ctx.hostEquiv (ctx.atomWHost a)) ctx.atomWSrcBlk ctx.atomWWidth ao
  if hsrc : ctx.atomWSrc ao = (v', x') then
    Sum.inl ⟨e',
      by dsimp only [src_out, e']; rw [Equiv.symm_apply_apply]; exact congrArg Prod.fst hsrc,
      ⟨ctx.atomWOff ao + off.1, by
        have hx : ctx.atomWSrcBlk ao = x' := congrArg Prod.snd hsrc
        rw [← hx]; exact lt_of_lt_of_le (Nat.add_lt_add_left off.2 _) hle⟩⟩
  else
    have hdst : ctx.atomWDst ao = (v', x') := h.resolve_left hsrc
    Sum.inr ⟨e',
      by dsimp only [dst_out, e']; rw [Equiv.symm_apply_apply]; exact congrArg Prod.fst hdst,
      ⟨ctx.atomWOff ao + off.1, by
        have hx : xorVec x' (ctx.shift_out e') = ctx.atomWSrcBlk ao := by
          have h2 : xorVec (ctx.atomWSrcBlk ao) (ctx.hostShift (ctx.atomWHost ao)) = x' :=
            congrArg Prod.snd hdst
          dsimp only [shift_out, e']; rw [Equiv.symm_apply_apply, ← h2, xorVec_invol]
        rw [hx]; exact lt_of_lt_of_le (Nat.add_lt_add_left off.2 _) hle⟩⟩

private lemma outPortOfAtom_spec (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (ao : ctx.AtomWire)
    (h : ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x'))
    (off : Fin (ctx.atomWWidth ao)) :
    Sum.casesOn (motive := fun _ => Prop) (ctx.outPortOfAtom v' x' ao h off)
      (fun p => p.1 = ctx.hostEquiv (ctx.atomWHost ao) ∧ p.2.2.1 = ctx.atomWOff ao + off.1)
      (fun p => p.1 = ctx.hostEquiv (ctx.atomWHost ao) ∧ p.2.2.1 = ctx.atomWOff ao + off.1) := by
  unfold outPortOfAtom; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

private lemma eval_outPortOfAtom (atomA : (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool)
    (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) (ao : ctx.AtomWire)
    (h : ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x'))
    (off : Fin (ctx.atomWWidth ao)) :
    let assign' := concatAssignEquiv (fun a => ctx.hostEquiv (ctx.atomWHost a)) ctx.atomWSrcBlk ctx.atomWWidth atomA
    Sum.casesOn (motive := fun _ => Bool) (ctx.outPortOfAtom v' x' ao h off)
      (fun p => assign' p.1 x' p.2.2)
      (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2) = atomA ao off := by
  intro assign'
  unfold outPortOfAtom; dsimp only
  set e' := ctx.hostEquiv (ctx.atomWHost ao)
  have hce : ∀ (x'' : Fin ctx.μ_out → Bool) (hx : ctx.atomWSrcBlk ao = x'')
      (hlt : ctx.atomWOff ao + off.1 < ctx.width_out e' x''),
      assign' e' x'' ⟨ctx.atomWOff ao + off.1, hlt⟩ = atomA ao off := by
    intro x'' hx hlt
    subst hx
    have hrec : concatEquiv (fun a => ctx.hostEquiv (ctx.atomWHost a)) ctx.atomWSrcBlk ctx.atomWWidth
        e' (ctx.atomWSrcBlk ao) ⟨⟨ao, rfl, rfl⟩, off⟩ = ⟨ctx.atomWOff ao + off.1, hlt⟩ := rfl
    dsimp only [assign', concatAssignEquiv, Equiv.coe_fn_mk]
    rw [← hrec, Equiv.symm_apply_apply]
  split_ifs with hsrc
  · exact hce x' (congrArg Prod.snd hsrc) _
  · have hdst : ctx.atomWDst ao = (v', x') := h.resolve_left hsrc
    have hx : ctx.atomWSrcBlk ao = xorVec x' (ctx.shift_out e') := by
      have h2 : xorVec (ctx.atomWSrcBlk ao) (ctx.hostShift (ctx.atomWHost ao)) = x' := congrArg Prod.snd hdst
      dsimp only [shift_out, e']; rw [Equiv.symm_apply_apply, ← h2, xorVec_invol]
    exact hce (xorVec x' (ctx.shift_out e')) hx _

/-! Frozen placement and active cell placement -/

private abbrev FrozenOcc := { vx : Fin ctx.H × (Fin ctx.μ → Bool) // ctx.isFrozen vx.1 = true }

private def colSlotOf (v : Fin ctx.H) (x : Fin ctx.μ → Bool) : Fin (2 * ctx.r) :=
  let j := ctx.jUnm v x
  let p := (ctx.bxOf x >>> (ctx.ϱ - j)) % 2 ^ j
  ⟨colSlot j p, (depth_prefix_colSlot (ctx.hjUnm_bounds v x).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))).2.2⟩

private noncomputable def frozenPos_out (vx : ctx.FrozenOcc) :
    Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool) :=
  (ctx.encPos vx.1.1 (.colSlot (ctx.colSlotOf vx.1.1 vx.1.2)), ctx.xOutOf vx.1.2)

private noncomputable def cellOfIn (v : Fin ctx.H) (x : Fin ctx.μ → Bool) :
    Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool) :=
  let x' := ctx.xOutOf x
  if ctx.isFrozen v then
    (ctx.encPos v (.colSlot (ctx.colSlotOf v x)), x')
  else if ctx.isZeroAct v x then
    (ctx.encPos v (.zeroAct ⟨ctx.bxOf x % ctx.r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩), x')
  else if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) = false then
    let pLo : Fin ctx.r := ⟨(ctx.bxOf x >>> ctx.eV v) % 2 ^ ctx.jV v,
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩
    (ctx.encPos v (.inTerm pLo (ctx.termOf v x)), x')
  else
    (ctx.encPos v (.colSlot (ctx.colSlotOf v x)), x')

private lemma cellOfIn_origin_and_blk (v : Fin ctx.H) (x : Fin ctx.μ → Bool) :
    ctx.originPos (ctx.cellOfIn v x).1 = v ∧ (ctx.cellOfIn v x).2 = ctx.xOutOf x := by
  unfold cellOfIn; split_ifs <;>
    exact ⟨originPos_posSlotEquiv _ _ _ _ _ _ _ _ v _, rfl⟩

private def CellMember (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :=
  { vx : Fin ctx.H × (Fin ctx.μ → Bool) // ctx.isFrozen vx.1 = false ∧ ctx.cellOfIn vx.1 vx.2 = (v', x') }

private noncomputable instance (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    Fintype (ctx.CellMember v' x') := Subtype.fintype _

private noncomputable def cellNumIn (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) : ℕ :=
  Fintype.card (ctx.CellMember v' x')

private noncomputable def cellInList (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool)
    (q : Fin (ctx.cellNumIn v' x')) : Fin ctx.H × (Fin ctx.μ → Bool) :=
  ((Fintype.equivFin (ctx.CellMember v' x')).symm q).1

/-! Auxiliary tables, internal bundles, and attachments per cell -/

private def auxPortCount (t : Fin ctx.numAuxTypes) : ℕ :=
  if h3 : t.1 < 3 then (if t.1 = 2 then 2 else 1)
  else ctx.ℛ.deg ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩

private lemma auxPortCount_rotVert (rv : Fin ctx.ℛ.numVerts) :
    ctx.auxPortCount ⟨3 + rv.1, by dsimp only [numAuxTypes]; have := rv.2; omega⟩ = ctx.ℛ.deg rv := by
  unfold auxPortCount; rw [dif_neg (by dsimp only; omega)]
  exact congrArg ctx.ℛ.deg (Fin.ext (by dsimp only; omega))

private def auxArity (t : Fin ctx.numAuxTypes) : ℕ :=
  if h3 : t.1 < 3 then (if t.1 = 2 then 2 * ctx.u else ctx.u)
  else ctx.ℛ.deg ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩ * ctx.u

private lemma auxArity_eq_mul (t : Fin ctx.numAuxTypes) :
    ctx.auxArity t = ctx.auxPortCount t * ctx.u := by
  unfold auxArity auxPortCount
  split_ifs <;> simp

private def isRotTagPort (rv : Fin ctx.ℛ.numVerts) (p : Fin (ctx.ℛ.deg rv)) : Bool :=
  match ctx.ℛ.wire rv p with
  | Sum.inl _ => false
  | Sum.inr extBit => decide ((finProdFinEquiv.symm extBit).2.1 < ctx.y)

private abbrev isGoodAt (v : Fin ctx.H) (p_lo : Fin ctx.r) (x' : Fin ctx.μ_out → Bool) : Prop :=
  ctx.isFrozen v = false ∧ p_lo.1 < 2 ^ ctx.jV v ∧ ctx.isBad v (ctx.pFullOf v x' p_lo.1) = false

private noncomputable def inSlotEndpt (gb : ctx.GoodBase) (a : Fin ctx.Y)
    (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) :
    Option (ctx.GoodEndpt gb a (ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) l a)) :=
  ctx.endptOfSlot gb a _ ⟨(l, lane), rfl⟩

private noncomputable def outSlotEndpt (gb : ctx.GoodBase) (j : Fin ctx.Y)
    (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) :
    Option (ctx.GoodEndpt gb ((ctx.bvnPermEquiv gb l).symm j) j) :=
  ctx.endptOfSlot gb ((ctx.bvnPermEquiv gb l).symm j) j
    ⟨(l, lane), (ctx.bvnPermEquiv gb l).apply_symm_apply j⟩

private noncomputable def uBadLeaf (U : ctx.ActUnit) (isDst : Bool) : Fin (2 ^ ctx.h_bad) :=
  ⟨(ctx.uActIdx U isDst).1 * K_rc ctx.s_c + ctx.uRelCode U isDst, lt_of_lt_of_le
    (by have h1 : ((ctx.uActIdx U isDst).1 + 1) * K_rc ctx.s_c ≤ ctx.Δ * K_rc ctx.s_c :=
          Nat.mul_le_mul_right _ (ctx.uActIdx U isDst).2
        rw [Nat.succ_mul] at h1; have := (ctx.uRelCode_spec U isDst).1; omega)
    ctx.delta_Krc_le_pow_hBad⟩

private def RotTagPort (rv : Fin ctx.ℛ.numVerts) :=
  { p : Fin (ctx.ℛ.deg rv) // ctx.isRotTagPort rv p = true }

private def RotLocInt (rv : Fin ctx.ℛ.numVerts) :=
  { ie : Fin ctx.ℛ.numIntEdges // rotIntIsLocal ctx.ℛ ie = true ∧ rotIntV1 ctx.ℛ ctx.hℛ_touch ie = rv }

private noncomputable instance (rv : Fin ctx.ℛ.numVerts) : Fintype (ctx.RotTagPort rv) := Subtype.fintype _
private noncomputable instance (rv : Fin ctx.ℛ.numVerts) : Fintype (ctx.RotLocInt rv) := Subtype.fintype _

private def RotIntBundle (rv : Fin ctx.ℛ.numVerts) :=
  (Fin ctx.L_slices × ctx.RotTagPort rv) ⊕ (Fin ctx.L_slices × ctx.RotLocInt rv)

private noncomputable instance (rv : Fin ctx.ℛ.numVerts) : Fintype (ctx.RotIntBundle rv) :=
  instFintypeSum _ _

private noncomputable def CellIntAt (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool) : Type :=
  match ls with
  | .rotVert p_lo rv => if ctx.isGoodAt v p_lo x' then ctx.RotIntBundle rv else Fin 0
  | _ => Fin 0

private noncomputable instance instFintypeCellIntAt (v : Fin ctx.H) (ls : ctx.LSlot)
    (x' : Fin ctx.μ_out → Bool) : Fintype (ctx.CellIntAt v ls x') := by
  cases ls <;> dsimp only [CellIntAt] <;> try exact Fin.fintype 0
  split_ifs <;> infer_instance

private noncomputable abbrev CellInt (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) : Type :=
  ctx.CellIntAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'

private noncomputable def cellNumIntBundles (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) : ℕ :=
  Fintype.card (ctx.CellInt v' x')

private noncomputable def cellIntBundleWidth (_v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (_x' : Fin ctx.μ_out → Bool) (_ib : Fin (ctx.cellNumIntBundles _v' _x')) : ℕ :=
  ctx.u

private def InTermAux (gb : ctx.GoodBase) (a : Fin ctx.Y) :=
  { s : Fin ctx.L_slices × Fin ctx.w₀ // ctx.inSlotEndpt gb a s.1 s.2 = none }

private def RowTreeAux (m : Fin (treeNumNodes ctx.h_row)) :=
  { s : Fin ctx.L_slices × Fin ctx.w₀ //
    treeNodeAt ctx.h_row ⟨s.2.1, lt_of_lt_of_le s.2.2 ctx.w0_le_pow_hRow⟩ (treeNodeLev ctx.h_row m) = m }

private def RotVertAux (rv : Fin ctx.ℛ.numVerts) :=
  Fin ctx.L_slices ⊕ (Fin ctx.L_slices × ctx.RotTagPort rv)

private def ContUpAux (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.y)) (x' : Fin ctx.μ_out → Bool) :=
  { ui : ctx.ActUnit × Bool //
    ∃ hg : ctx.uIsBad ui.1 ui.2 = false,
      ctx.uIsBad ui.1 (!ui.2) = true ∧
      ctx.uPos ui.1 ui.2 = v ∧ ctx.uPLo ui.1 ui.2 = p_lo ∧ ctx.uXOut ui.1 ui.2 = x' ∧
      ctx.contactOff v (ctx.uActIdx ui.1 ui.2) (ctx.uSubC ui.1 ui.2) = cIdx.1 ∧
      treeNodeAt ctx.y ⟨ctx.uOutSlotOff ui.1,
        lt_trans (ctx.uOutTerm_good_spec ui.1 ui.2 hg).1 (ctx.qOfEdge_lt_Y ui.1.1.1 ui.1.2.1)⟩
        (treeNodeLev ctx.y m) = m }

private def ContLoAux (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_rc)) (x' : Fin ctx.μ_out → Bool) :=
  { ui : ctx.ActUnit × Bool //
    ctx.uIsBad ui.1 ui.2 = false ∧ ctx.uIsBad ui.1 (!ui.2) = true ∧
    ctx.uPos ui.1 ui.2 = v ∧ ctx.uPLo ui.1 ui.2 = p_lo ∧ ctx.uXOut ui.1 ui.2 = x' ∧
    ctx.contactOff v (ctx.uActIdx ui.1 ui.2) (ctx.uSubC ui.1 ui.2) = cIdx.1 ∧
    treeNodeAt ctx.h_rc ⟨ctx.uRelCode ui.1 ui.2,
      lt_of_lt_of_le (ctx.uRelCode_spec ui.1 ui.2).1 ctx.Krc_le_pow_hRc⟩
      (treeNodeLev ctx.h_rc m) = m }

private def BadTreeAux (v : Fin ctx.H) (sl : Fin (2 * ctx.r))
    (m : Fin (treeNumNodes ctx.h_bad)) (x' : Fin ctx.μ_out → Bool) :=
  { ui : ctx.ActUnit × Bool //
    ctx.uIsBad ui.1 ui.2 = true ∧ ctx.uPos ui.1 ui.2 = v ∧
    ctx.uColSlot ui.1 ui.2 = sl ∧ ctx.uXOut ui.1 ui.2 = x' ∧
    treeNodeAt ctx.h_bad (ctx.uBadLeaf ui.1 ui.2) (treeNodeLev ctx.h_bad m) = m }

private noncomputable instance (gb : ctx.GoodBase) (a : Fin ctx.Y) : Fintype (ctx.InTermAux gb a) := Subtype.fintype _
private noncomputable instance (m : Fin (treeNumNodes ctx.h_row)) : Fintype (ctx.RowTreeAux m) := Subtype.fintype _
private noncomputable instance (rv : Fin ctx.ℛ.numVerts) : Fintype (ctx.RotVertAux rv) := instFintypeSum _ _
private noncomputable instance (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.y)) (x' : Fin ctx.μ_out → Bool) : Fintype (ctx.ContUpAux v p_lo cIdx m x') := Subtype.fintype _
private noncomputable instance (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_rc)) (x' : Fin ctx.μ_out → Bool) : Fintype (ctx.ContLoAux v p_lo cIdx m x') := Subtype.fintype _
private noncomputable instance (v : Fin ctx.H) (sl : Fin (2 * ctx.r))
    (m : Fin (treeNumNodes ctx.h_bad)) (x' : Fin ctx.μ_out → Bool) : Fintype (ctx.BadTreeAux v sl m x') := Subtype.fintype _

private noncomputable def CellAuxAt (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool) : Type :=
  if ctx.isFrozen v then Fin 0
  else match ls with
  | .colSlot _ => Fin 0
  | .zeroAct _ => Fin 0
  | .inTerm p_lo a => if hg : ctx.isGoodAt v p_lo x' then ctx.InTermAux ⟨(v, p_lo, x'), hg⟩ a else Fin 0
  | .inRowT p_lo _ m => if ctx.isGoodAt v p_lo x' then ctx.RowTreeAux m else Fin 0
  | .rotVert p_lo rv => if ctx.isGoodAt v p_lo x' then ctx.RotVertAux rv else Fin 0
  | .outRowT p_lo _ m => if ctx.isGoodAt v p_lo x' then ctx.RowTreeAux m else Fin 0
  | .outTerm p_lo _ => if ctx.isGoodAt v p_lo x' then Fin ctx.L_slices × Fin ctx.w₀ else Fin 0
  | .contUpT p_lo cIdx m => ctx.ContUpAux v p_lo cIdx m x'
  | .contLoT p_lo cIdx m => ctx.ContLoAux v p_lo cIdx m x'
  | .badTree sl m => ctx.BadTreeAux v sl m x'

private noncomputable instance instFintypeCellAuxAt (v : Fin ctx.H) (ls : ctx.LSlot)
    (x' : Fin ctx.μ_out → Bool) : Fintype (ctx.CellAuxAt v ls x') := by
  unfold CellAuxAt; split_ifs
  · exact Fin.fintype 0
  · cases ls with
    | colSlot _ => exact Fin.fintype 0
    | zeroAct _ => exact Fin.fintype 0
    | inTerm _ _ => dsimp only; split_ifs <;> first | exact Subtype.fintype _ | exact Fin.fintype 0
    | outTerm _ _ => dsimp only; split_ifs <;> first | exact instFintypeProd _ _ | exact Fin.fintype 0
    | rotVert _ _ => dsimp only; split_ifs <;> first | exact instFintypeSum _ _ | exact Fin.fintype 0
    | inRowT _ _ _ => dsimp only; split_ifs <;> first | exact Subtype.fintype _ | exact Fin.fintype 0
    | outRowT _ _ _ => dsimp only; split_ifs <;> first | exact Subtype.fintype _ | exact Fin.fintype 0
    | contUpT _ _ _ => exact Subtype.fintype _
    | contLoT _ _ _ => exact Subtype.fintype _
    | badTree _ _ => exact Subtype.fintype _

private noncomputable abbrev CellAux (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) : Type :=
  ctx.CellAuxAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'

private noncomputable def cellNumAux (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) : ℕ :=
  Fintype.card (ctx.CellAux v' x')

private noncomputable def rotVertAuxType (v : Fin ctx.H) (p_lo : Fin ctx.r) (rv : Fin ctx.ℛ.numVerts)
    (x' : Fin ctx.μ_out → Bool) : ctx.RotVertAux rv → Fin ctx.numAuxTypes
  | Sum.inl _ => ⟨3 + rv.1, by dsimp only [numAuxTypes]; have := rv.2; omega⟩
  | Sum.inr lp =>
    let bit : Bool :=
      match ctx.ℛ.wire rv lp.2.1 with
      | Sum.inl _ => false
      | Sum.inr extBit =>
        let ep := finProdFinEquiv.symm extBit
        Nat.testBit (ctx.bvnPerm v (ctx.pFullOf v x' p_lo.1) lp.1 ep.1).1 ep.2.1
    if bit then ⟨1, by dsimp only [numAuxTypes]; omega⟩ else ⟨0, by dsimp only [numAuxTypes]; omega⟩

private noncomputable def cellAuxTypeAt (v : Fin ctx.H) (ls : ctx.LSlot)
    (x' : Fin ctx.μ_out → Bool) : ctx.CellAuxAt v ls x' → Fin ctx.numAuxTypes :=
  if hf : ctx.isFrozen v then
    fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_pos hf]) ax)
  else match ls with
  | .colSlot _ => fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]) ax)
  | .zeroAct _ => fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]) ax)
  | .inTerm p_lo a =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun _ => ⟨0, by dsimp only [numAuxTypes]; omega⟩
    else fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [dif_neg hg]) ax)
  | .inRowT p_lo _ m =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun _ => ⟨2, by dsimp only [numAuxTypes]; omega⟩
    else fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
  | .rotVert p_lo rv =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun ax =>
        ctx.rotVertAuxType v p_lo rv x' (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]) ax)
    else fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
  | .outRowT p_lo _ m =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun _ => ⟨2, by dsimp only [numAuxTypes]; omega⟩
    else fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
  | .outTerm p_lo j =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun ax =>
        let s : Fin ctx.L_slices × Fin ctx.w₀ := cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]) ax
        let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
        Option.elim (ctx.outSlotEndpt gb j s.1 s.2)
          ⟨0, by dsimp only [numAuxTypes]; omega⟩
          (fun _ => ⟨2, by dsimp only [numAuxTypes]; omega⟩)
    else fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
  | .contUpT _ _ _ => fun _ => ⟨2, by dsimp only [numAuxTypes]; omega⟩
  | .contLoT _ _ _ => fun _ => ⟨2, by dsimp only [numAuxTypes]; omega⟩
  | .badTree _ _ => fun _ => ⟨2, by dsimp only [numAuxTypes]; omega⟩

private noncomputable abbrev cellAuxTypeOf (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (ax : ctx.CellAux v' x') : Fin ctx.numAuxTypes :=
  ctx.cellAuxTypeAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ax

private noncomputable def cellAuxType (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (a : Fin (ctx.cellNumAux v' x')) : Fin ctx.numAuxTypes :=
  ctx.cellAuxTypeOf v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a)

/-! ## Section 3d: Exact Cross-Edge Endpoints, Target Wire Maps, and Attachments -/

private lemma encPos_eq {v₁ v₂ : Fin ctx.H} {ls₁ ls₂ : ctx.LSlot}
    (hv : v₁ = v₂) (hl : ls₁ = ls₂) : ctx.encPos v₁ ls₁ = ctx.encPos v₂ ls₂ := by
  subst hv; subst hl; rfl

private lemma ggCross_dst_eq (U : ctx.ActUnit)
    (hvalid : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.ggCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true) :
    ctx.atomWDst (.unitW ⟨(U, .ggCross), hvalid⟩) =
      (ctx.encPos (ctx.dst U.1.1) (.outTerm (ctx.uPLo U true)
        (ctx.unitOutTerm (ctx.dst U.1.1) (ctx.uBlk U true) (ctx.uActIdx U true) U.1.2.2.1)),
       ctx.uXOut U true) := by
  have hb : ctx.uIsBad U false = false ∧ ctx.uIsBad U true = false := by
    simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hvalid
  have hout2 := ctx.uOutTerm_good_spec U true hb.2
  have hgg := ggPartner_eq_bx (ϱ := ctx.ϱ) (bx₁ := ctx.bxOf U.1.2.1) (τ := ctx.bxOf (ctx.shift U.1.1))
    (ctx.heV_bounds (ctx.src U.1.1)).2 (ctx.heV_bounds (ctx.dst U.1.1)).2
  have hbx2 : ctx.bxOf (ctx.uBlk U true) = ctx.bxOf U.1.2.1 ^^^ ctx.bxOf (ctx.shift U.1.1) :=
    ctx.bxOf_xor U.1.2.1 (ctx.shift U.1.1)
  apply Prod.ext
  · dsimp only [atomWDst, atomWHost, hostDst, hostDstSlot]
    apply ctx.encPos_eq rfl
    congr 1
    · apply Fin.ext; dsimp only [uPLo, uPos, uBlk, jV, τLo, r, uSubC, eMinEdge]
      rw [hbx2]; exact congrArg Prod.fst hgg
    · apply Fin.ext
      have hsub2 : (ggPartner ctx.ϱ (ctx.eV (ctx.src U.1.1)) (ctx.eV (ctx.dst U.1.1))
          (ctx.uPLo U false).1 (ctx.uSubC U false) (ctx.τLo U.1.1)).2 = ctx.uSubC U true := by
        dsimp only [uPLo, uPos, uBlk, uSubC, eMinEdge, τLo, r]; rw [hbx2]; exact congrArg Prod.snd hgg
      dsimp only [uPos, uActIdx] at hout2; simp only [↓reduceIte] at hout2
      dsimp only; rw [hsub2, ← hout2.2.1]
  · dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift, uXOut, uBlk]
    exact (ctx.xOutOf_xor U.1.2.1 U.1.1).symm

private lemma bgCross_dst_eq (U : ctx.ActUnit)
    (hvalid : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.bgCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true) :
    have hbd : ctx.uIsBad U true = false :=
      (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hvalid :
        ctx.uIsBad U false = true ∧ ctx.uIsBad U true = false).2
    let hout2 := ctx.uOutTerm_good_spec U true hbd
    ctx.atomWDst (.unitW ⟨(U, .bgCross), hvalid⟩) =
      (ctx.encPos (ctx.dst U.1.1) (.contLoT (ctx.uPLo U true)
        ⟨ctx.contactOff (ctx.dst U.1.1) (ctx.uActIdx U true) (ctx.uSubC U true),
          lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hout2.2.2) (Nat.div_le_self _ _)⟩
        (treeLeafNode ctx.h_rc ⟨ctx.uRelCode U true, lt_of_lt_of_le (ctx.uRelCode_spec U true).1 ctx.Krc_le_pow_hRc⟩)),
       ctx.uXOut U true) := by
  intro hbd hout2
  have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.uJUnm U false) (p := ctx.uPref U false)
    (ctx.hjUnm_bounds (ctx.src U.1.1) U.1.2.1).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have hj2 : ctx.uJUnm U true = ctx.jV (ctx.dst U.1.1) := ctx.hjUnm_good _ _ hbd
  have hbx2 : ctx.bxOf (xorVec U.1.2.1 (ctx.shift U.1.1)) = ctx.bxOf U.1.2.1 ^^^ ctx.bxOf (ctx.shift U.1.1) :=
    ctx.bxOf_xor U.1.2.1 (ctx.shift U.1.1)
  have hsub2 : subCOfBad ctx.ϱ (ctx.eV (ctx.src U.1.1)) (ctx.eV (ctx.dst U.1.1))
      (depthOfSlot (ctx.uColSlot U false).1) (prefixOfSlot (ctx.uColSlot U false).1) (ctx.τLo U.1.1) =
      ctx.uSubC U true := by
    dsimp only [uColSlot]; rw [hdp.1, hdp.2.1]
    have h := subCOfBad_eq (ϱ := ctx.ϱ) (e₁ := ctx.eV (ctx.src U.1.1)) (e₂ := ctx.eV (ctx.dst U.1.1))
      (j₁ := ctx.uJUnm U false) (bx₁ := ctx.bxOf U.1.2.1) (τ := ctx.bxOf (ctx.shift U.1.1))
      (ctx.heV_bounds _).2 (ctx.heV_bounds _).2 (ctx.hjUnm_bounds _ _).1 (ctx.hjUnm_bounds _ _).2.1
    dsimp only [uSubC, uPos, uPref, uBlk, eMinEdge, τLo, r]
    simp only [Bool.false_eq_true, ↓reduceIte, hbx2]
    exact h
  apply Prod.ext
  · dsimp only [atomWDst, atomWHost, hostDst, hostDstSlot]
    apply ctx.encPos_eq rfl
    congr 1
    · apply Fin.ext
      have hp2_eq : ∀ p₂, applyRelCode ctx.ϱ ctx.s_c (depthOfSlot (ctx.uColSlot U false).1)
          (prefixOfSlot (ctx.uColSlot U false).1) (ctx.τLo U.1.1) (ctx.uRelCode U false) =
          some (ctx.jV (ctx.dst U.1.1), p₂) → p₂ = (ctx.uPLo U true).1 := by
        intro p₂ hp2
        have hrc := (ctx.uRelCode_spec U false).2
        dsimp only [uColSlot] at hp2; rw [hdp.1, hdp.2.1, hrc] at hp2
        have hp_eq : p₂ = ctx.uPref U true := (Prod.mk.inj (Option.some.inj hp2)).2.symm
        rw [hp_eq]; dsimp only [uPref, uPLo, uPos]
        rw [hj2]; dsimp only [jV]
        have hev := (ctx.heV_bounds (ctx.dst U.1.1)).2
        have : ctx.ϱ - (ctx.ϱ - ctx.eV (ctx.dst U.1.1)) = ctx.eV (ctx.dst U.1.1) := by omega
        rw [this]; rfl
      generalize_proofs hex
      exact hp2_eq hex.choose hex.choose_spec.2
    · apply Fin.ext; dsimp only; rw [hsub2]
    · congr 1; apply Fin.ext; dsimp only [uColSlot, uRelCode]
      change relCodeOf ctx.ϱ ctx.s_c (ctx.jV (ctx.dst U.1.1)) (depthOfSlot (ctx.uColSlot U false).1)
        (prefixOfSlot (ctx.uColSlot U false).1) (ctx.τLo U.1.1) = _
      dsimp only [uColSlot]; rw [hdp.1, hdp.2.1, ← hj2]; rfl
  · dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift, uXOut, uBlk]
    exact (ctx.xOutOf_xor U.1.2.1 U.1.1).symm

private lemma gbCross_src_eq (U : ctx.ActUnit)
    (hvalid : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.gbCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true) :
    have hbs : ctx.uIsBad U false = false :=
      (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hvalid :
        ctx.uIsBad U false = false ∧ ctx.uIsBad U true = true).1
    let hout1 := ctx.uOutTerm_good_spec U false hbs
    ctx.atomWSrc (.unitW ⟨(U, .gbCross), hvalid⟩) =
      (ctx.encPos (ctx.src U.1.1) (.contLoT (ctx.uPLo U false)
        ⟨ctx.contactOff (ctx.src U.1.1) (ctx.uActIdx U false) (ctx.uSubC U false),
          lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hout1.2.2) (Nat.div_le_self _ _)⟩
        (treeLeafNode ctx.h_rc ⟨ctx.uRelCode U false, lt_of_lt_of_le (ctx.uRelCode_spec U false).1 ctx.Krc_le_pow_hRc⟩)),
       ctx.uXOut U false) := by
  intro hbs hout1
  have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.uJUnm U true) (p := ctx.uPref U true)
    (ctx.hjUnm_bounds (ctx.dst U.1.1) (ctx.uBlk U true)).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have hj1 : ctx.uJUnm U false = ctx.jV (ctx.src U.1.1) := ctx.hjUnm_good _ _ hbs
  have hbx1 : ctx.bxOf U.1.2.1 = ctx.bxOf (xorVec U.1.2.1 (ctx.shift U.1.1)) ^^^ ctx.bxOf (ctx.shift U.1.1) := by
    rw [ctx.bxOf_xor U.1.2.1 (ctx.shift U.1.1), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hsub1 : subCOfBad ctx.ϱ (ctx.eV (ctx.dst U.1.1)) (ctx.eV (ctx.src U.1.1))
      (depthOfSlot (ctx.uColSlot U true).1) (prefixOfSlot (ctx.uColSlot U true).1) (ctx.τLo U.1.1) =
      ctx.uSubC U false := by
    dsimp only [uColSlot]; rw [hdp.1, hdp.2.1]
    have h := subCOfBad_eq (ϱ := ctx.ϱ) (e₁ := ctx.eV (ctx.dst U.1.1)) (e₂ := ctx.eV (ctx.src U.1.1))
      (j₁ := ctx.uJUnm U true) (bx₁ := ctx.bxOf (xorVec U.1.2.1 (ctx.shift U.1.1))) (τ := ctx.bxOf (ctx.shift U.1.1))
      (ctx.heV_bounds _).2 (ctx.heV_bounds _).2 (ctx.hjUnm_bounds _ _).1 (ctx.hjUnm_bounds _ _).2.1
    rw [min_comm] at h
    dsimp only [uSubC, uPos, uPref, uBlk, eMinEdge, τLo, r]
    simp only [Bool.false_eq_true, ↓reduceIte, hbx1]
    exact h
  apply Prod.ext
  · dsimp only [atomWSrc, atomWHost, hostSrc, hostSrcSlot]
    apply ctx.encPos_eq rfl
    congr 1
    · apply Fin.ext
      have hp1_eq : ∀ p₁, applyRelCode ctx.ϱ ctx.s_c (depthOfSlot (ctx.uColSlot U true).1)
          (prefixOfSlot (ctx.uColSlot U true).1) (ctx.τLo U.1.1) (ctx.uRelCode U true) =
          some (ctx.jV (ctx.src U.1.1), p₁) → p₁ = (ctx.uPLo U false).1 := by
        intro p₁ hp1
        have hrc := (ctx.uRelCode_spec U true).2
        dsimp only [uColSlot] at hp1; rw [hdp.1, hdp.2.1, hrc] at hp1
        have hp_eq : p₁ = ctx.uPref U false := (Prod.mk.inj (Option.some.inj hp1)).2.symm
        rw [hp_eq]; dsimp only [uPref, uPLo, uPos]
        rw [hj1]; dsimp only [jV]
        have hev := (ctx.heV_bounds (ctx.src U.1.1)).2
        have : ctx.ϱ - (ctx.ϱ - ctx.eV (ctx.src U.1.1)) = ctx.eV (ctx.src U.1.1) := by omega
        rw [this]; rfl
      generalize_proofs hex
      exact hp1_eq hex.choose hex.choose_spec.2
    · apply Fin.ext; dsimp only; rw [hsub1]
    · congr 1; apply Fin.ext; dsimp only [uColSlot, uRelCode]
      change relCodeOf ctx.ϱ ctx.s_c (ctx.jV (ctx.src U.1.1)) (depthOfSlot (ctx.uColSlot U true).1)
        (prefixOfSlot (ctx.uColSlot U true).1) (ctx.τLo U.1.1) = _
      dsimp only [uColSlot]; rw [hdp.1, hdp.2.1, ← hj1]; rfl
  · rfl

private lemma bbCross_dst_eq (U : ctx.ActUnit)
    (hvalid : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.bbCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true) :
    ctx.atomWDst (.unitW ⟨(U, .bbCross), hvalid⟩) =
      (ctx.encPos (ctx.dst U.1.1) (.badTree (ctx.uColSlot U true) (treeLeafNode ctx.h_bad (ctx.uBadLeaf U true))),
       ctx.uXOut U true) := by
  have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.uJUnm U false) (p := ctx.uPref U false)
    (ctx.hjUnm_bounds (ctx.src U.1.1) U.1.2.1).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have hjp : ∀ jp, applyRelCode ctx.ϱ ctx.s_c (depthOfSlot (ctx.uColSlot U false).1)
      (prefixOfSlot (ctx.uColSlot U false).1) (ctx.τLo U.1.1) (ctx.uRelCode U false) = some jp →
      jp = (ctx.uJUnm U true, ctx.uPref U true) := by
    intro jp h; dsimp only [uColSlot] at h; rw [hdp.1, hdp.2.1, (ctx.uRelCode_spec U false).2] at h
    exact (Option.some.inj h).symm
  apply Prod.ext
  · dsimp only [atomWDst, atomWHost, hostDst, hostDstSlot]
    apply ctx.encPos_eq rfl
    generalize_proofs hex
    have heq := hjp hex.choose hex.choose_spec
    congr 1
    · apply Fin.ext; dsimp only [uColSlot]
      exact congrArg₂ colSlot (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · congr 1; apply Fin.ext; dsimp only [uBadLeaf, uColSlot, uRelCode]
      exact congrArg₂ (· + ·) rfl
        ((congrArg (fun j => relCodeOf ctx.ϱ ctx.s_c j _ _ _) (congrArg Prod.fst heq)).trans
          (congrArg₂ (fun a b => relCodeOf ctx.ϱ ctx.s_c (ctx.uJUnm U true) a b (ctx.τLo U.1.1)) hdp.1 hdp.2.1))
  · dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift, uXOut, uBlk]
    exact (ctx.xOutOf_xor U.1.2.1 U.1.1).symm

private lemma tethW_ends_eq (T : ctx.TethInst) :
    (∀ hsf : ctx.isFrozen (ctx.src T.1.1) = true,
      ctx.atomWSrc (.tethW T) = ctx.frozenPos_out ⟨(ctx.src T.1.1, T.1.2), hsf⟩ ∧
      ctx.atomWDst (.tethW T) = ctx.cellOfIn (ctx.dst T.1.1) (xorVec T.1.2 (ctx.shift T.1.1))) ∧
    (∀ hsf : ctx.isFrozen (ctx.src T.1.1) = false,
      ctx.atomWSrc (.tethW T) = ctx.cellOfIn (ctx.src T.1.1) T.1.2 ∧
      ctx.atomWDst (.tethW T) = ctx.frozenPos_out ⟨(ctx.dst T.1.1, xorVec T.1.2 (ctx.shift T.1.1)),
        by rcases ctx.isTether_ends T.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
           · rw [hsf] at h1; cases h1
           · exact h2⟩) := by
  set e := T.1.1; set xSrc := T.1.2; set xDst := xorVec xSrc (ctx.shift e)
  have hpos : 0 < ctx.width e xSrc := T.2.2
  have hdst_blk : xorVec (ctx.xOutOf xSrc) (ctx.shiftOutOf e) = ctx.xOutOf xDst :=
    (ctx.xOutOf_xor xSrc e).symm
  have hnotZero_src : ctx.isFrozen (ctx.src e) = false → ctx.isZeroAct (ctx.src e) xSrc = false := by
    intro hf; dsimp only [isZeroAct]; rw [hf]; simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
    have hle : ctx.width e xSrc ≤ ctx.outWidth (ctx.src e) xSrc :=
      Finset.single_le_sum (f := fun e' => ctx.width e' xSrc) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
    omega
  have hnotZero_dst : ctx.isFrozen (ctx.dst e) = false → ctx.isZeroAct (ctx.dst e) xDst = false := by
    intro hf; dsimp only [isZeroAct]; rw [hf]; simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
    have hle : ctx.width e xSrc ≤ ctx.inWidth (ctx.dst e) xDst := by
      have h1 := Finset.single_le_sum
        (s := Finset.univ.filter (fun e' : Fin ctx.E => ctx.dst e' = ctx.dst e))
        (f := fun e' => ctx.width e' (xorVec xDst (ctx.shift e'))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
      dsimp only [xDst] at h1; rw [xorVec_invol] at h1; exact h1
    omega
  constructor
  · intro hsf
    have hdf : ctx.isFrozen (ctx.dst e) = false := by
      rcases ctx.isTether_ends T.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · rw [hsf] at h1; cases h1
    constructor
    · apply Prod.ext
      · dsimp only [atomWSrc, atomWHost, tethHostOf, hostSrc, hostSrcSlot, frozenPos_out, encPos, colSlotOf, tethFrozPos]
        simp only [hsf, ↓reduceIte]
      · rfl
    · have hcell : ctx.cellOfIn (ctx.dst e) xDst =
          if ctx.isBad (ctx.dst e) (ctx.bxOf xDst >>> ctx.eV (ctx.dst e)) = false then
            (ctx.encPos (ctx.dst e) (.inTerm ⟨(ctx.bxOf xDst >>> ctx.eV (ctx.dst e)) % 2 ^ ctx.jV (ctx.dst e),
              lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩
              (ctx.termOf (ctx.dst e) xDst)), ctx.xOutOf xDst)
          else (ctx.encPos (ctx.dst e) (.colSlot (ctx.colSlotOf (ctx.dst e) xDst)), ctx.xOutOf xDst) := by
        unfold cellOfIn; dsimp only; rw [if_neg (by rw [hdf]; decide), if_neg (by rw [hnotZero_dst hdf]; decide)]
      rw [hcell]
      have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.jUnm (ctx.src e) xSrc)
        (p := (ctx.bxOf xSrc >>> (ctx.ϱ - ctx.jUnm (ctx.src e) xSrc)) % 2 ^ ctx.jUnm (ctx.src e) xSrc)
        (ctx.hjUnm_bounds _ _).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
      have hsm := ctx.hjUnm_smooth e xSrc
      have hst : (if (ctx.isFrozen (ctx.src e) != ctx.isFrozen (ctx.dst e)) then
          64 * Nat.clog 2 (4 * ctx.D_full) else scOf ctx.Δ) = ctx.s_teth := by
        have ht := T.2.1; dsimp only [isTether] at ht; rw [ht]; rfl
      dsimp only at hsm; rw [hst] at hsm
      have hjp_eq : ∀ jp, applyRelCode ctx.ϱ ctx.s_teth
          (depthOfSlot (ctx.colSlotOf (ctx.src e) xSrc).1)
          (prefixOfSlot (ctx.colSlotOf (ctx.src e) xSrc).1) (ctx.τLo e)
          (relCodeOf ctx.ϱ ctx.s_teth (ctx.jUnm (ctx.src e) xSrc) (ctx.jUnm (ctx.dst e) xDst)
            ((ctx.bxOf xDst >>> (ctx.ϱ - ctx.jUnm (ctx.dst e) xDst)) % 2 ^ ctx.jUnm (ctx.dst e) xDst) (ctx.τLo e)) =
          some jp → jp = (ctx.jUnm (ctx.dst e) xDst,
            (ctx.bxOf xDst >>> (ctx.ϱ - ctx.jUnm (ctx.dst e) xDst)) % 2 ^ ctx.jUnm (ctx.dst e) xDst) := by
        intro jp h; dsimp only [colSlotOf] at h; rw [hdp.1, hdp.2.1, hsm.2.2.2.1] at h
        exact (Option.some.inj h).symm
      apply Prod.ext
      · dsimp only [atomWDst, atomWHost, tethHostOf, hostDst, hostDstSlot, tethActPos, tethFrozPos]
        simp only [hsf, ↓reduceIte]
        split_ifs with hgood
        · simp only [Option.elim_some]; apply ctx.encPos_eq rfl; congr 1; apply Fin.ext
          have hj := ctx.hjUnm_good (ctx.dst e) xDst hgood
          have hev := (ctx.heV_bounds (ctx.dst e)).2
          have hsub : ctx.ϱ - (ctx.ϱ - ctx.eV (ctx.dst e)) = ctx.eV (ctx.dst e) := by omega
          generalize_proofs hex
          have heq := hjp_eq hex.choose hex.choose_spec.1
          dsimp only; rw [congrArg Prod.snd heq, hj, hsub]
        · simp only [Option.elim_none]; apply ctx.encPos_eq rfl; congr 1; apply Fin.ext
          generalize_proofs hex
          have heq := hjp_eq hex.choose hex.choose_spec.1
          dsimp only [colSlotOf]; rw [congrArg Prod.fst heq, congrArg Prod.snd heq]
      · dsimp only [atomWDst, atomWSrcBlk, atomWHost, tethHostOf, hostShift]
        split_ifs <;> exact hdst_blk
  · intro hsf
    have hdf : ctx.isFrozen (ctx.dst e) = true := by
      rcases ctx.isTether_ends T.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hsf] at h1; cases h1
      · exact h2
    constructor
    · have hcell : ctx.cellOfIn (ctx.src e) xSrc =
          if ctx.isBad (ctx.src e) (ctx.bxOf xSrc >>> ctx.eV (ctx.src e)) = false then
            (ctx.encPos (ctx.src e) (.inTerm ⟨(ctx.bxOf xSrc >>> ctx.eV (ctx.src e)) % 2 ^ ctx.jV (ctx.src e),
              lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩
              (ctx.termOf (ctx.src e) xSrc)), ctx.xOutOf xSrc)
          else (ctx.encPos (ctx.src e) (.colSlot (ctx.colSlotOf (ctx.src e) xSrc)), ctx.xOutOf xSrc) := by
        unfold cellOfIn; dsimp only; rw [if_neg (by rw [hsf]; decide), if_neg (by rw [hnotZero_src hsf]; decide)]
      rw [hcell]
      have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.jUnm (ctx.dst e) xDst)
        (p := (ctx.bxOf xDst >>> (ctx.ϱ - ctx.jUnm (ctx.dst e) xDst)) % 2 ^ ctx.jUnm (ctx.dst e) xDst)
        (ctx.hjUnm_bounds _ _).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
      have hsm := ctx.hjUnm_smooth e xSrc
      have hst : (if (ctx.isFrozen (ctx.src e) != ctx.isFrozen (ctx.dst e)) then
          64 * Nat.clog 2 (4 * ctx.D_full) else scOf ctx.Δ) = ctx.s_teth := by
        have ht := T.2.1; dsimp only [isTether] at ht; rw [ht]; rfl
      dsimp only at hsm; rw [hst] at hsm
      have hjp_eq : ∀ jp, applyRelCode ctx.ϱ ctx.s_teth
          (depthOfSlot (ctx.colSlotOf (ctx.dst e) xDst).1)
          (prefixOfSlot (ctx.colSlotOf (ctx.dst e) xDst).1) (ctx.τLo e)
          (relCodeOf ctx.ϱ ctx.s_teth (ctx.jUnm (ctx.dst e) xDst) (ctx.jUnm (ctx.src e) xSrc)
            ((ctx.bxOf xSrc >>> (ctx.ϱ - ctx.jUnm (ctx.src e) xSrc)) % 2 ^ ctx.jUnm (ctx.src e) xSrc) (ctx.τLo e)) =
          some jp → jp = (ctx.jUnm (ctx.src e) xSrc,
            (ctx.bxOf xSrc >>> (ctx.ϱ - ctx.jUnm (ctx.src e) xSrc)) % 2 ^ ctx.jUnm (ctx.src e) xSrc) := by
        intro jp h; dsimp only [colSlotOf] at h; rw [hdp.1, hdp.2.1, hsm.2.2.2.2.2] at h
        exact (Option.some.inj h).symm
      apply Prod.ext
      · dsimp only [atomWSrc, atomWHost, tethHostOf, hostSrc, hostSrcSlot, tethActPos, tethFrozPos]
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hgood
        · simp only [Option.elim_some]; apply ctx.encPos_eq rfl; congr 1; apply Fin.ext
          have hj := ctx.hjUnm_good (ctx.src e) xSrc hgood
          have hev := (ctx.heV_bounds (ctx.src e)).2
          have hsub : ctx.ϱ - (ctx.ϱ - ctx.eV (ctx.src e)) = ctx.eV (ctx.src e) := by omega
          generalize_proofs hex
          have heq := hjp_eq hex.choose hex.choose_spec.1
          dsimp only; rw [congrArg Prod.snd heq, hj, hsub]
        · simp only [Option.elim_none]; apply ctx.encPos_eq rfl; congr 1; apply Fin.ext
          generalize_proofs hex
          have heq := hjp_eq hex.choose hex.choose_spec.1
          dsimp only [colSlotOf]; rw [congrArg Prod.fst heq, congrArg Prod.snd heq]
      · dsimp only [atomWSrc, atomWSrcBlk]; split_ifs <;> rfl
    · apply Prod.ext
      · dsimp only [atomWDst, atomWHost, tethHostOf, hostDst, hostDstSlot, frozenPos_out, encPos, colSlotOf, tethFrozPos]
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]; rfl
      · dsimp only [atomWDst, atomWSrcBlk, atomWHost, tethHostOf, hostShift, frozenPos_out]
        exact hdst_blk

/-! Target wire maps for member active chunks, member tethers, and auxiliary table slots -/

private noncomputable def memActTarget (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (q : ctx.CellMember v' x')
    (e : Fin ctx.E) (isDst : Bool)
    (he : ctx.isActEdge e = true)
    (hend : if isDst then ctx.dst e = q.1.1 else ctx.src e = q.1.1)
    (ch : Fin ctx.B) (hch : ch.1 < ctx.edgeWidthAt e isDst q.1.2 / ctx.u) :
    { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x')) } :=
  let xSrc := if isDst then xorVec q.1.2 (ctx.shift e) else q.1.2
  let U : ctx.ActUnit := ⟨(e, xSrc, ch), he, by cases isDst <;> exact hch⟩
  have hposU : ctx.uPos U isDst = q.1.1 := by
    dsimp only [uPos, U]; cases isDst <;> simpa using hend
  have hblkU : ctx.uBlk U isDst = q.1.2 := by
    dsimp only [uBlk, U, xSrc]; cases isDst
    · rfl
    · exact xorVec_invol _ _
  have hnotZero : ctx.isZeroAct q.1.1 q.1.2 = false := by
    have h := ctx.uIsZeroAct_false U isDst; rwa [hposU, hblkU] at h
  if hb : ctx.uIsBad U isDst = false then
    let gb := ctx.uGoodBase U isDst hb
    let a := ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst)
    let j := ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1
    let sl := ctx.slotOfEndpt gb a j (ctx.uGoodEndpt U isDst hb)
    ⟨.inRowRootW gb a sl.1.1 sl.1.2, rfl, Or.inl (by
      have hcell : ctx.cellOfIn q.1.1 q.1.2 =
          (ctx.encPos (ctx.uPos U isDst) (.inTerm (ctx.uPLo U isDst) a), ctx.uXOut U isDst) := by
        unfold cellOfIn; dsimp only
        rw [if_neg (by rw [q.2.1]; decide), if_neg (by rw [hnotZero]; decide)]
        have hbad_q : ctx.isBad q.1.1 (ctx.bxOf q.1.2 >>> ctx.eV q.1.1) = false := by
          dsimp only [uIsBad, uBaseP] at hb; rwa [hposU, hblkU] at hb
        rw [if_pos hbad_q]
        apply Prod.ext
        · apply ctx.encPos_eq hposU.symm
          congr 1
          · apply Fin.ext; dsimp only [uPLo]; rw [hposU, hblkU]
          · dsimp only [a]; rw [hposU, hblkU]
        · dsimp only [uXOut]; rw [hblkU]
      rw [← q.2.2, hcell]; rfl)⟩
  else
    have hbt : ctx.uIsBad U isDst = true := Bool.eq_true_of_not_eq_false hb
    have hval : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true)
        (.badRoot isDst : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
      cases isDst <;> exact hbt
    ⟨.unitW ⟨(U, .badRoot isDst), hval⟩, rfl, Or.inl (by
      have hcell : ctx.cellOfIn q.1.1 q.1.2 =
          (ctx.encPos (ctx.uPos U isDst) (.colSlot (ctx.uColSlot U isDst)), ctx.uXOut U isDst) := by
        unfold cellOfIn; dsimp only
        rw [if_neg (by rw [q.2.1]; decide), if_neg (by rw [hnotZero]; decide)]
        have hbad_q : ctx.isBad q.1.1 (ctx.bxOf q.1.2 >>> ctx.eV q.1.1) = true := by
          dsimp only [uIsBad, uBaseP] at hbt; rwa [hposU, hblkU] at hbt
        rw [if_neg (by rw [hbad_q]; decide)]
        apply Prod.ext
        · apply ctx.encPos_eq hposU.symm
          congr 1; apply Fin.ext; dsimp only [uColSlot, colSlotOf, uJUnm, uPref]; rw [hposU, hblkU]
        · dsimp only [uXOut]; rw [hblkU]
      rw [← q.2.2, hcell]; rfl)⟩

private noncomputable def memTethTarget (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (q : ctx.CellMember v' x')
    (e : Fin ctx.E) (isDst : Bool)
    (he : ctx.isTether e = true)
    (hend : if isDst then ctx.dst e = q.1.1 else ctx.src e = q.1.1)
    (hw : 0 < ctx.edgeWidthAt e isDst q.1.2) :
    { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.edgeWidthAt e isDst q.1.2 ∧
      (ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x')) } :=
  let xSrc := if isDst then xorVec q.1.2 (ctx.shift e) else q.1.2
  let T : ctx.TethInst := ⟨(e, xSrc), he, by cases isDst <;> exact hw⟩
  ⟨.tethW T,
    by dsimp only [atomWWidth, T, xSrc, edgeWidthAt]; cases isDst <;> rfl,
    by cases isDst
       · have hsrc : ctx.src e = q.1.1 := by simpa using hend
         have hsf : ctx.isFrozen (ctx.src e) = false := hsrc ▸ q.2.1
         refine Or.inl ?_
         have h := (ctx.tethW_ends_eq T).2 hsf
         rw [h.1]; simp only [T, xSrc, Bool.false_eq_true, ↓reduceIte, hsrc]; exact q.2.2
       · have hdst : ctx.dst e = q.1.1 := by simpa using hend
         have hdf : ctx.isFrozen (ctx.dst e) = false := hdst ▸ q.2.1
         have hsf : ctx.isFrozen (ctx.src e) = true := by
           rcases ctx.isTether_ends he with ⟨h1, _⟩ | ⟨_, h2⟩
           · exact h1
           · rw [hdf] at h2; cases h2
         refine Or.inr ?_
         have h := (ctx.tethW_ends_eq T).1 hsf
         rw [h.2]; simp only [T, xSrc, ↓reduceIte, xorVec_invol, hdst]; exact q.2.2⟩

private abbrev AuxTarget (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :=
  ctx.CellInt v' x' ⊕
    { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x')) }

private abbrev AuxTargetAt (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool) :=
  ctx.CellIntAt v ls x' ⊕
    { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (ctx.encPos v ls, x') ∨ ctx.atomWDst ao = (ctx.encPos v ls, x')) }

private noncomputable def auxTarget_inRowT (v : Fin ctx.H) (p_lo : Fin ctx.r) (a : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_row)) (x' : Fin ctx.μ_out → Bool)
    (hg : ctx.isGoodAt v p_lo x') (ax' : ctx.RowTreeAux m) (slotVal : ℕ) :
    ctx.AuxTargetAt v (.inRowT p_lo a m) x' :=
  let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
  let lev := treeNodeLev ctx.h_row m
  let leaf : Fin (2 ^ ctx.h_row) := ⟨ax'.1.2.1, lt_of_lt_of_le ax'.1.2.2 ctx.w0_le_pow_hRow⟩
  if slotVal = 0 then
    if h0 : lev.1 = 0 then
      Sum.inr ⟨.inRowRootW gb a ax'.1.1 ax'.1.2, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.inRowT p_lo a) (Fin.ext ((treeNodeLev_eq_zero_iff ctx.h_row m).mp h0).symm)))
        (xorVec_zero_right x'))⟩
    else
      let lev' : Fin ctx.h_row := ⟨lev.1 - 1, by have := lev.2; omega⟩
      Sum.inr ⟨.inRowTreeW gb a ax'.1.1 ax'.1.2 lev', rfl, Or.inr (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.inRowT p_lo a) (by
          rw [(treeStepEdge_src_dst ctx.h_row leaf lev').2]
          have hlv : (⟨lev'.1 + 1, Nat.succ_lt_succ lev'.2⟩ : Fin (ctx.h_row + 1)) = lev :=
            Fin.ext (by dsimp only [lev']; omega)
          rw [hlv]; exact ax'.2)))
        (xorVec_zero_right x'))⟩
  else
    if hl : lev.1 < ctx.h_row then
      let lev' : Fin ctx.h_row := ⟨lev.1, hl⟩
      Sum.inr ⟨.inRowTreeW gb a ax'.1.1 ax'.1.2 lev', rfl, Or.inl (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.inRowT p_lo a) (by
          rw [(treeStepEdge_src_dst ctx.h_row leaf lev').1]; exact ax'.2))) rfl)⟩
    else
      Sum.inr ⟨.inRowAttW gb a ax'.1.1 ax'.1.2, rfl, Or.inl (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.inRowT p_lo a) (by
          have hlast : lev = ⟨ctx.h_row, Nat.lt_succ_self ctx.h_row⟩ :=
            Fin.ext (by dsimp only; have h1 : lev.1 < ctx.h_row + 1 := lev.2; omega)
          rw [← treeNodeAt_last ctx.h_row leaf, ← hlast]; exact ax'.2))) rfl)⟩

private noncomputable def auxTarget_outRowT (v : Fin ctx.H) (p_lo : Fin ctx.r) (j : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_row)) (x' : Fin ctx.μ_out → Bool)
    (hg : ctx.isGoodAt v p_lo x') (ax' : ctx.RowTreeAux m) (slotVal : ℕ) :
    ctx.AuxTargetAt v (.outRowT p_lo j m) x' :=
  let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
  let lev := treeNodeLev ctx.h_row m
  let leaf : Fin (2 ^ ctx.h_row) := ⟨ax'.1.2.1, lt_of_lt_of_le ax'.1.2.2 ctx.w0_le_pow_hRow⟩
  if slotVal = 0 then
    if h0 : lev.1 = 0 then
      Sum.inr ⟨.outRowRootW gb j ax'.1.1 ax'.1.2, rfl, Or.inl (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.outRowT p_lo j) (Fin.ext ((treeNodeLev_eq_zero_iff ctx.h_row m).mp h0).symm))) rfl)⟩
    else
      let lev' : Fin ctx.h_row := ⟨lev.1 - 1, by have := lev.2; omega⟩
      Sum.inr ⟨.outRowTreeW gb j ax'.1.1 ax'.1.2 lev', rfl, Or.inr (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.outRowT p_lo j) (by
          rw [(treeStepEdge_src_dst ctx.h_row leaf lev').2]
          have hlv : (⟨lev'.1 + 1, Nat.succ_lt_succ lev'.2⟩ : Fin (ctx.h_row + 1)) = lev :=
            Fin.ext (by dsimp only [lev']; omega)
          rw [hlv]; exact ax'.2)))
        (xorVec_zero_right x'))⟩
  else
    if hl : lev.1 < ctx.h_row then
      let lev' : Fin ctx.h_row := ⟨lev.1, hl⟩
      Sum.inr ⟨.outRowTreeW gb j ax'.1.1 ax'.1.2 lev', rfl, Or.inl (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.outRowT p_lo j) (by
          rw [(treeStepEdge_src_dst ctx.h_row leaf lev').1]; exact ax'.2))) rfl)⟩
    else
      Sum.inr ⟨.outRowAttW gb j ax'.1.1 ax'.1.2, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.outRowT p_lo j) (by
          have hlast : lev = ⟨ctx.h_row, Nat.lt_succ_self ctx.h_row⟩ :=
            Fin.ext (by dsimp only; have h1 : lev.1 < ctx.h_row + 1 := lev.2; omega)
          rw [← treeNodeAt_last ctx.h_row leaf, ← hlast]; exact ax'.2)))
        (xorVec_zero_right x'))⟩

private noncomputable def auxTarget_rotVert (v : Fin ctx.H) (p_lo : Fin ctx.r) (rv : Fin ctx.ℛ.numVerts)
    (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x')
    (l : Fin ctx.L_slices) (p : Fin (ctx.ℛ.deg rv)) :
    ctx.AuxTargetAt v (.rotVert p_lo rv) x' :=
  let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
  have hIntEq : ctx.RotIntBundle rv = ctx.CellIntAt v (.rotVert p_lo rv) x' := by
    unfold CellIntAt; dsimp only; rw [if_pos hg]
  match hw : ctx.ℛ.wire rv p with
  | Sum.inl ie =>
    if hloc : rotIntIsLocal ctx.ℛ ie = true then
      Sum.inl (cast hIntEq (Sum.inr (l, ⟨ie, hloc, (rotInt_local_owner ctx.ℛ ctx.hℛ_touch ie hloc rv p hw).symm⟩)))
    else
      have hlocF : rotIntIsLocal ctx.ℛ ie = false := Bool.eq_false_iff.mpr hloc
      Sum.inr ⟨.rotIntW gb l ⟨ie, hlocF⟩, rfl, by
        rcases (rotInt_outer_endpoints ctx.ℛ ctx.hℛ_touch ie hlocF).2.2.2 rv p hw with h1 | h2
        · exact Or.inl (Prod.ext (ctx.encPos_eq rfl (congrArg (LocalSlot.rotVert p_lo) h1.symm)) rfl)
        · exact Or.inr (Prod.ext (ctx.encPos_eq rfl (congrArg (LocalSlot.rotVert p_lo) h2.symm)) (xorVec_zero_right x'))⟩
  | Sum.inr extBit =>
    let ep := finProdFinEquiv.symm extBit
    if h1 : ep.2.1 < ctx.y then
      have htp : ctx.isRotTagPort rv p = true := by
        unfold isRotTagPort; rw [hw]; exact decide_eq_true h1
      Sum.inl (cast hIntEq (Sum.inl (l, ⟨p, htp⟩)))
    else if h2 : ep.2.1 < ctx.y + ctx.w₀ then
      let lane : Fin ctx.w₀ := ⟨ep.2.1 - ctx.y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
      Sum.inr ⟨.inRowAttW gb ep.1 l lane, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.rotVert p_lo) (by
          have huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.1
          have hspec := (huniq ep.1 lane).choose_spec
          have hlt2 : ctx.y + lane.1 < ctx.y + 2 * ctx.w₀ := by
            have hl2 : lane.1 < ctx.w₀ := lane.2; omega
          have hext_eq : finProdFinEquiv (ep.1, ⟨ctx.y + lane.1, hlt2⟩) = extBit := by
            have hpair : (ep.1, (⟨ctx.y + lane.1, hlt2⟩ : Fin (ctx.y + 2 * ctx.w₀))) = ep :=
              Prod.ext rfl (Fin.ext (by dsimp only [lane]; omega))
            rw [hpair]; exact Equiv.apply_symm_apply _ _
          have hvp : (⟨rv, p⟩ : Σ v : Fin ctx.ℛ.numVerts, Fin (ctx.ℛ.deg v)) = inPayPort ctx.ℛ huniq ep.1 lane :=
            hspec.2 ⟨rv, p⟩ (hw.trans (congrArg Sum.inr hext_eq.symm))
          exact (congrArg Sigma.fst hvp).symm)))
        (xorVec_zero_right x'))⟩
    else
      let lane : Fin ctx.w₀ := ⟨ep.2.1 - (ctx.y + ctx.w₀), by
        have hep2 : ep.2.1 < ctx.y + 2 * ctx.w₀ := ep.2.2; omega⟩
      Sum.inr ⟨.outRowAttW gb ep.1 l lane, rfl, Or.inl (Prod.ext
        (ctx.encPos_eq rfl (congrArg (LocalSlot.rotVert p_lo) (by
          have huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.2
          have hspec := (huniq ep.1 lane).choose_spec
          have hlt2 : ctx.y + ctx.w₀ + lane.1 < ctx.y + 2 * ctx.w₀ := by
            have hl2 : lane.1 < ctx.w₀ := lane.2; omega
          have hext_eq : finProdFinEquiv (ep.1, ⟨ctx.y + ctx.w₀ + lane.1, hlt2⟩) = extBit := by
            have hpair : (ep.1, (⟨ctx.y + ctx.w₀ + lane.1, hlt2⟩ : Fin (ctx.y + 2 * ctx.w₀))) = ep :=
              Prod.ext rfl (Fin.ext (by dsimp only [lane]; omega))
            rw [hpair]; exact Equiv.apply_symm_apply _ _
          have hvp : (⟨rv, p⟩ : Σ v : Fin ctx.ℛ.numVerts, Fin (ctx.ℛ.deg v)) = outPayPort ctx.ℛ huniq ep.1 lane :=
            hspec.2 ⟨rv, p⟩ (hw.trans (congrArg Sum.inr hext_eq.symm))
          exact (congrArg Sigma.fst hvp).symm))) rfl)⟩

private noncomputable def auxTarget_outTerm_used (v : Fin ctx.H) (p_lo : Fin ctx.r) (j : Fin ctx.Y)
    (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x') (l : Fin ctx.L_slices)
    (ep : ctx.GoodEndpt ⟨(v, p_lo, x'), hg⟩ ((ctx.bvnPermEquiv ⟨(v, p_lo, x'), hg⟩ l).symm j) j) :
    ctx.AuxTargetAt v (.outTerm p_lo j) x' :=
  let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
  let ui := ctx.endptToUnit gb ((ctx.bvnPermEquiv gb l).symm j) j ep
  have hprops := ctx.endptToUnit_good_props gb ((ctx.bvnPermEquiv gb l).symm j) j ep
  have hpos : ctx.uPos ui.1 ui.2 = v := hprops.1
  have hbadSelf : ctx.uIsBad ui.1 ui.2 = false := hprops.2.2.2.1
  have hgb : ctx.uGoodBase ui.1 ui.2 hbadSelf = gb := hprops.2.2.2.2.1
  have hplo : ctx.uPLo ui.1 ui.2 = p_lo := congrArg (fun g => g.1.2.1) hgb
  have hxout : ctx.uXOut ui.1 ui.2 = x' := congrArg (fun g => g.1.2.2) hgb
  have hj_eq : ctx.unitOutTerm (ctx.uPos ui.1 ui.2) (ctx.uBlk ui.1 ui.2) (ctx.uActIdx ui.1 ui.2) ui.1.1.2.2.1 = j :=
    hprops.2.2.2.2.2.2
  if hopp : ctx.uIsBad ui.1 (!ui.2) = false then
    have hval : unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true)
        (.ggCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
      cases h2 : ui.2
      · rw [h2] at hbadSelf hopp; simp only [Bool.not_false] at hopp; simp [unitStepValid, hbadSelf, hopp]
      · rw [h2] at hbadSelf hopp; simp only [Bool.not_true] at hopp; simp [unitStepValid, hbadSelf, hopp]
    Sum.inr ⟨.unitW ⟨(ui.1, .ggCross), hval⟩, rfl, by
      cases h2 : ui.2
      · rw [h2] at hpos hplo hxout hj_eq hbadSelf
        have hout1 := ctx.uOutTerm_good_spec ui.1 false hbadSelf
        dsimp only [uPos, uActIdx] at hout1; simp only [Bool.false_eq_true, ↓reduceIte] at hout1
        refine Or.inl (Prod.ext (ctx.encPos_eq hpos ?_) hxout)
        congr 1; apply Fin.ext; dsimp only; rw [← hout1.2.1]; exact congrArg Fin.val hj_eq
      · rw [h2] at hpos hplo hxout hj_eq
        refine Or.inr ?_
        rw [ctx.ggCross_dst_eq ui.1 hval]
        exact Prod.ext (ctx.encPos_eq hpos (by congr 1)) hxout⟩
  else
    have hoppT : ctx.uIsBad ui.1 (!ui.2) = true := Bool.eq_true_of_not_eq_false hopp
    have hval : unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true)
        (.contUpAtt ui.2 : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
      cases h2 : ui.2
      · rw [h2] at hbadSelf hoppT; simp only [Bool.not_false] at hoppT; simp [unitStepValid, hbadSelf, hoppT]
      · rw [h2] at hbadSelf hoppT; simp only [Bool.not_true] at hoppT; simp [unitStepValid, hbadSelf, hoppT]
    Sum.inr ⟨.unitW ⟨(ui.1, .contUpAtt ui.2), hval⟩, rfl, Or.inl (by
      have hout := ctx.uOutTerm_good_spec ui.1 ui.2 hbadSelf
      refine Prod.ext (ctx.encPos_eq hpos ?_) hxout
      congr 1; apply Fin.ext; dsimp only; rw [← hout.2.1]; exact congrArg Fin.val hj_eq)⟩

private noncomputable def auxTarget_contUpT (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.y)) (x' : Fin ctx.μ_out → Bool)
    (ax' : ctx.ContUpAux v p_lo cIdx m x') (slotVal : ℕ) :
    ctx.AuxTargetAt v (.contUpT p_lo cIdx m) x' :=
  let ui := ax'.1
  have hg : ctx.uIsBad ui.1 ui.2 = false := ax'.2.choose
  have hp := ax'.2.choose_spec
  have hoppT : ctx.uIsBad ui.1 (!ui.2) = true := hp.1
  have hpos : ctx.uPos ui.1 ui.2 = v := hp.2.1
  have hplo : ctx.uPLo ui.1 ui.2 = p_lo := hp.2.2.1
  have hxout : ctx.uXOut ui.1 ui.2 = x' := hp.2.2.2.1
  have hcoff : ctx.contactOff v (ctx.uActIdx ui.1 ui.2) (ctx.uSubC ui.1 ui.2) = cIdx.1 := hp.2.2.2.2.1
  have hm : treeNodeAt ctx.y ⟨ctx.uOutSlotOff ui.1,
      lt_trans (ctx.uOutTerm_good_spec ui.1 ui.2 hg).1 (ctx.qOfEdge_lt_Y ui.1.1.1 ui.1.2.1)⟩
      (treeNodeLev ctx.y m) = m := hp.2.2.2.2.2
  let lev := treeNodeLev ctx.y m
  let tLeaf : Fin (2 ^ ctx.y) := ⟨ctx.uOutSlotOff ui.1, lt_trans (ctx.uOutTerm_good_spec ui.1 ui.2 hg).1 (ctx.qOfEdge_lt_Y ui.1.1.1 ui.1.2.1)⟩
  have hgb_valid : ∀ st : UnitStep ctx.h_bad ctx.h_rc ctx.y,
      (st = .contBridge ui.2 ∨ st = .contUpAtt ui.2 ∨ ∃ l, st = .contUp ui.2 l) →
      unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true) st = true := by
    intro st hst; rcases hst with rfl | rfl | ⟨l, rfl⟩ <;>
      (cases h2 : ui.2 <;> rw [h2] at hg hoppT <;> simp only [Bool.not_false, Bool.not_true] at hoppT <;>
        simp [unitStepValid, hg, hoppT])
  have hc_eq : (⟨ctx.contactOff (ctx.uPos ui.1 ui.2) (ctx.uActIdx ui.1 ui.2) (ctx.uSubC ui.1 ui.2),
      lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ctx.uOutTerm_good_spec ui.1 ui.2 hg).2.2)
        (Nat.div_le_self _ _)⟩ : Fin ctx.Y) = cIdx :=
    Fin.ext (by dsimp only; rw [hpos]; exact hcoff)
  if slotVal = 0 then
    if h0 : lev.1 = 0 then
      Sum.inr ⟨.unitW ⟨(ui.1, .contBridge ui.2), hgb_valid _ (Or.inl rfl)⟩, rfl, Or.inl (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.contUpT (ctx.uPLo ui.1 ui.2) _ ⟨0, _⟩ = LocalSlot.contUpT p_lo cIdx m
          rw [hplo, hc_eq]; exact congrArg (LocalSlot.contUpT p_lo cIdx) (Fin.ext ((treeNodeLev_eq_zero_iff ctx.y m).mp h0).symm)))
        hxout)⟩
    else
      let lev' : Fin ctx.y := ⟨lev.1 - 1, by have := lev.2; omega⟩
      Sum.inr ⟨.unitW ⟨(ui.1, .contUp ui.2 lev'), hgb_valid _ (Or.inr (Or.inr ⟨lev', rfl⟩))⟩, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.contUpT (ctx.uPLo ui.1 ui.2) _ (treeEdgeDst ctx.y (treeStepEdge ctx.y tLeaf lev')) =
            LocalSlot.contUpT p_lo cIdx m
          rw [hplo, hc_eq, (treeStepEdge_src_dst ctx.y tLeaf lev').2]
          have hlv : (⟨lev'.1 + 1, Nat.succ_lt_succ lev'.2⟩ : Fin (ctx.y + 1)) = lev := Fin.ext (by dsimp only [lev']; omega)
          rw [hlv]; exact congrArg (LocalSlot.contUpT p_lo cIdx) hm))
        (by dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift]; rw [hxout]; exact xorVec_zero_right x'))⟩
  else
    if hl : lev.1 < ctx.y then
      let lev' : Fin ctx.y := ⟨lev.1, hl⟩
      Sum.inr ⟨.unitW ⟨(ui.1, .contUp ui.2 lev'), hgb_valid _ (Or.inr (Or.inr ⟨lev', rfl⟩))⟩, rfl, Or.inl (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.contUpT (ctx.uPLo ui.1 ui.2) _ (treeEdgeSrc ctx.y (treeStepEdge ctx.y tLeaf lev')) =
            LocalSlot.contUpT p_lo cIdx m
          rw [hplo, hc_eq, (treeStepEdge_src_dst ctx.y tLeaf lev').1]
          have hlv : (⟨lev'.1, Nat.lt_succ_of_lt lev'.2⟩ : Fin (ctx.y + 1)) = lev := Fin.ext rfl
          rw [hlv]; exact congrArg (LocalSlot.contUpT p_lo cIdx) hm))
        hxout)⟩
    else
      Sum.inr ⟨.unitW ⟨(ui.1, .contUpAtt ui.2), hgb_valid _ (Or.inr (Or.inl rfl))⟩, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.contUpT (ctx.uPLo ui.1 ui.2) _ (treeLeafNode ctx.y tLeaf) =
            LocalSlot.contUpT p_lo cIdx m
          have hlast : lev = ⟨ctx.y, Nat.lt_succ_self ctx.y⟩ :=
            Fin.ext (by dsimp only; have h1 : lev.1 < ctx.y + 1 := lev.2; omega)
          rw [hplo, hc_eq, ← treeNodeAt_last ctx.y tLeaf, ← hlast]
          exact congrArg (LocalSlot.contUpT p_lo cIdx) hm))
        (by dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift]; rw [hxout]; exact xorVec_zero_right x'))⟩

private noncomputable def auxTarget_contLoT (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_rc)) (x' : Fin ctx.μ_out → Bool)
    (ax' : ctx.ContLoAux v p_lo cIdx m x') (slotVal : ℕ) :
    ctx.AuxTargetAt v (.contLoT p_lo cIdx m) x' :=
  let ui := ax'.1
  have hg : ctx.uIsBad ui.1 ui.2 = false := ax'.2.1
  have hoppT : ctx.uIsBad ui.1 (!ui.2) = true := ax'.2.2.1
  have hpos : ctx.uPos ui.1 ui.2 = v := ax'.2.2.2.1
  have hplo : ctx.uPLo ui.1 ui.2 = p_lo := ax'.2.2.2.2.1
  have hxout : ctx.uXOut ui.1 ui.2 = x' := ax'.2.2.2.2.2.1
  have hcoff : ctx.contactOff v (ctx.uActIdx ui.1 ui.2) (ctx.uSubC ui.1 ui.2) = cIdx.1 := ax'.2.2.2.2.2.2.1
  have hm : treeNodeAt ctx.h_rc ⟨ctx.uRelCode ui.1 ui.2,
      lt_of_lt_of_le (ctx.uRelCode_spec ui.1 ui.2).1 ctx.Krc_le_pow_hRc⟩
      (treeNodeLev ctx.h_rc m) = m := ax'.2.2.2.2.2.2.2
  let lev := treeNodeLev ctx.h_rc m
  let rcLeaf : Fin (2 ^ ctx.h_rc) := ⟨ctx.uRelCode ui.1 ui.2, lt_of_lt_of_le (ctx.uRelCode_spec ui.1 ui.2).1 ctx.Krc_le_pow_hRc⟩
  have hgb_valid : ∀ st : UnitStep ctx.h_bad ctx.h_rc ctx.y,
      (st = .contBridge ui.2 ∨ ∃ l, st = .contLo ui.2 l) →
      unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true) st = true := by
    intro st hst; rcases hst with rfl | ⟨l, rfl⟩ <;>
      (cases h2 : ui.2 <;> rw [h2] at hg hoppT <;> simp only [Bool.not_false, Bool.not_true] at hoppT <;>
        simp [unitStepValid, hg, hoppT])
  have hc_eq : (⟨ctx.contactOff (ctx.uPos ui.1 ui.2) (ctx.uActIdx ui.1 ui.2) (ctx.uSubC ui.1 ui.2),
      lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ctx.uOutTerm_good_spec ui.1 ui.2 hg).2.2)
        (Nat.div_le_self _ _)⟩ : Fin ctx.Y) = cIdx :=
    Fin.ext (by dsimp only; rw [hpos]; exact hcoff)
  if slotVal = 0 then
    if h0 : lev.1 = 0 then
      Sum.inr ⟨.unitW ⟨(ui.1, .contBridge ui.2), hgb_valid _ (Or.inl rfl)⟩, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.contLoT (ctx.uPLo ui.1 ui.2) _ ⟨0, _⟩ = LocalSlot.contLoT p_lo cIdx m
          rw [hplo, hc_eq]; exact congrArg (LocalSlot.contLoT p_lo cIdx) (Fin.ext ((treeNodeLev_eq_zero_iff ctx.h_rc m).mp h0).symm)))
        (by dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift]; rw [hxout]; exact xorVec_zero_right x'))⟩
    else
      let lev' : Fin ctx.h_rc := ⟨lev.1 - 1, by have := lev.2; omega⟩
      Sum.inr ⟨.unitW ⟨(ui.1, .contLo ui.2 lev'), hgb_valid _ (Or.inr ⟨lev', rfl⟩)⟩, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.contLoT (ctx.uPLo ui.1 ui.2) _ (treeEdgeDst ctx.h_rc (treeStepEdge ctx.h_rc rcLeaf lev')) =
            LocalSlot.contLoT p_lo cIdx m
          rw [hplo, hc_eq, (treeStepEdge_src_dst ctx.h_rc rcLeaf lev').2]
          have hlv : (⟨lev'.1 + 1, Nat.succ_lt_succ lev'.2⟩ : Fin (ctx.h_rc + 1)) = lev := Fin.ext (by dsimp only [lev']; omega)
          rw [hlv, hm]))
        (by dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift]; rw [hxout]; exact xorVec_zero_right x'))⟩
  else
    if hl : lev.1 < ctx.h_rc then
      let lev' : Fin ctx.h_rc := ⟨lev.1, hl⟩
      Sum.inr ⟨.unitW ⟨(ui.1, .contLo ui.2 lev'), hgb_valid _ (Or.inr ⟨lev', rfl⟩)⟩, rfl, Or.inl (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.contLoT (ctx.uPLo ui.1 ui.2) _ (treeEdgeSrc ctx.h_rc (treeStepEdge ctx.h_rc rcLeaf lev')) =
            LocalSlot.contLoT p_lo cIdx m
          rw [hplo, hc_eq, (treeStepEdge_src_dst ctx.h_rc rcLeaf lev').1, hm]))
        hxout)⟩
    else
      have hlast : lev = ⟨ctx.h_rc, Nat.lt_succ_self ctx.h_rc⟩ :=
        Fin.ext (by dsimp only; have h1 : lev.1 < ctx.h_rc + 1 := lev.2; omega)
      if hdst : ui.2 = true then
        have hval : unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true)
            (.bgCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
          rw [hdst] at hg hoppT; simp only [Bool.not_true] at hoppT; simp [unitStepValid, hg, hoppT]
        Sum.inr ⟨.unitW ⟨(ui.1, .bgCross), hval⟩, rfl, Or.inr (by
          rw [ctx.bgCross_dst_eq ui.1 hval]
          rw [hdst] at hpos hplo hxout hcoff hm
          refine Prod.ext (ctx.encPos_eq hpos ?_) hxout
          rw [hplo]
          exact congrArg₂ (LocalSlot.contLoT p_lo)
            (Fin.ext (by dsimp only; rw [show ctx.dst ui.1.1.1 = v from hpos]; exact hcoff))
            (by rw [← treeNodeAt_last ctx.h_rc, ← hlast]; exact hm))⟩
      else
        have hsrc : ui.2 = false := Bool.eq_false_iff.mpr hdst
        have hval : unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true)
            (.gbCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
          rw [hsrc] at hg hoppT; simp only [Bool.not_false] at hoppT; simp [unitStepValid, hg, hoppT]
        Sum.inr ⟨.unitW ⟨(ui.1, .gbCross), hval⟩, rfl, Or.inl (by
          rw [ctx.gbCross_src_eq ui.1 hval]
          rw [hsrc] at hpos hplo hxout hcoff hm
          refine Prod.ext (ctx.encPos_eq hpos ?_) hxout
          rw [hplo]
          exact congrArg₂ (LocalSlot.contLoT p_lo)
            (Fin.ext (by dsimp only; rw [show ctx.src ui.1.1.1 = v from hpos]; exact hcoff))
            (by rw [← treeNodeAt_last ctx.h_rc, ← hlast]; exact hm))⟩

private noncomputable def auxTarget_badTree (v : Fin ctx.H) (sl : Fin (2 * ctx.r))
    (m : Fin (treeNumNodes ctx.h_bad)) (x' : Fin ctx.μ_out → Bool)
    (ax' : ctx.BadTreeAux v sl m x') (slotVal : ℕ) :
    ctx.AuxTargetAt v (.badTree sl m) x' :=
  let ui := ax'.1
  have hbad : ctx.uIsBad ui.1 ui.2 = true := ax'.2.1
  have hpos : ctx.uPos ui.1 ui.2 = v := ax'.2.2.1
  have hsl : ctx.uColSlot ui.1 ui.2 = sl := ax'.2.2.2.1
  have hxout : ctx.uXOut ui.1 ui.2 = x' := ax'.2.2.2.2.1
  have hm : treeNodeAt ctx.h_bad (ctx.uBadLeaf ui.1 ui.2) (treeNodeLev ctx.h_bad m) = m := ax'.2.2.2.2.2
  let lev := treeNodeLev ctx.h_bad m
  have hb_valid : ∀ st : UnitStep ctx.h_bad ctx.h_rc ctx.y,
      (st = .badRoot ui.2 ∨ ∃ l, st = .badTree ui.2 l) →
      unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true) st = true := by
    intro st hst; rcases hst with rfl | ⟨l, rfl⟩ <;>
      (cases h2 : ui.2 <;> rw [h2] at hbad <;> exact hbad)
  if slotVal = 0 then
    if h0 : lev.1 = 0 then
      Sum.inr ⟨.unitW ⟨(ui.1, .badRoot ui.2), hb_valid _ (Or.inl rfl)⟩, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.badTree (ctx.uColSlot ui.1 ui.2) ⟨0, _⟩ = LocalSlot.badTree sl m
          rw [hsl]; exact congrArg (LocalSlot.badTree sl) (Fin.ext ((treeNodeLev_eq_zero_iff ctx.h_bad m).mp h0).symm)))
        (by dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift]; rw [hxout]; exact xorVec_zero_right x'))⟩
    else
      let lev' : Fin ctx.h_bad := ⟨lev.1 - 1, by have := lev.2; omega⟩
      Sum.inr ⟨.unitW ⟨(ui.1, .badTree ui.2 lev'), hb_valid _ (Or.inr ⟨lev', rfl⟩)⟩, rfl, Or.inr (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.badTree (ctx.uColSlot ui.1 ui.2) (treeEdgeDst ctx.h_bad (treeStepEdge ctx.h_bad (ctx.uBadLeaf ui.1 ui.2) lev')) =
            LocalSlot.badTree sl m
          rw [hsl, (treeStepEdge_src_dst ctx.h_bad (ctx.uBadLeaf ui.1 ui.2) lev').2]
          have hlv : (⟨lev'.1 + 1, Nat.succ_lt_succ lev'.2⟩ : Fin (ctx.h_bad + 1)) = lev := Fin.ext (by dsimp only [lev']; omega)
          rw [hlv, hm]))
        (by dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift]; rw [hxout]; exact xorVec_zero_right x'))⟩
  else
    if hl : lev.1 < ctx.h_bad then
      let lev' : Fin ctx.h_bad := ⟨lev.1, hl⟩
      Sum.inr ⟨.unitW ⟨(ui.1, .badTree ui.2 lev'), hb_valid _ (Or.inr ⟨lev', rfl⟩)⟩, rfl, Or.inl (Prod.ext
        (ctx.encPos_eq hpos (by
          change LocalSlot.badTree (ctx.uColSlot ui.1 ui.2) (treeEdgeSrc ctx.h_bad (treeStepEdge ctx.h_bad (ctx.uBadLeaf ui.1 ui.2) lev')) =
            LocalSlot.badTree sl m
          rw [hsl, (treeStepEdge_src_dst ctx.h_bad (ctx.uBadLeaf ui.1 ui.2) lev').1, hm]))
        hxout)⟩
    else
      have hlast : lev = ⟨ctx.h_bad, Nat.lt_succ_self ctx.h_bad⟩ :=
        Fin.ext (by dsimp only; have h1 : lev.1 < ctx.h_bad + 1 := lev.2; omega)
      if hopp : ctx.uIsBad ui.1 (!ui.2) = true then
        have hval : unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true)
            (.bbCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
          cases h2 : ui.2 <;> rw [h2] at hbad hopp <;> simp only [Bool.not_false, Bool.not_true] at hopp <;>
            simp [unitStepValid, hbad, hopp]
        Sum.inr ⟨.unitW ⟨(ui.1, .bbCross), hval⟩, rfl, by
          cases h2 : ui.2
          · rw [h2] at hpos hsl hxout hm
            refine Or.inl (Prod.ext (ctx.encPos_eq hpos ?_) hxout)
            change LocalSlot.badTree (ctx.uColSlot ui.1 false) (treeLeafNode ctx.h_bad (ctx.uBadLeaf ui.1 false)) = LocalSlot.badTree sl m
            rw [hsl, ← treeNodeAt_last ctx.h_bad, ← hlast, hm]
          · rw [h2] at hpos hsl hxout hm
            refine Or.inr ?_; rw [ctx.bbCross_dst_eq ui.1 hval]
            refine Prod.ext (ctx.encPos_eq hpos ?_) hxout
            rw [hsl, ← treeNodeAt_last ctx.h_bad, ← hlast, hm]⟩
      else
        have hoppF : ctx.uIsBad ui.1 (!ui.2) = false := Bool.eq_false_iff.mpr hopp
        if hdst : ui.2 = true then
          have hval : unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true)
              (.gbCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
            rw [hdst] at hbad hoppF; simp only [Bool.not_true] at hoppF; simp [unitStepValid, hbad, hoppF]
          Sum.inr ⟨.unitW ⟨(ui.1, .gbCross), hval⟩, rfl, Or.inr (by
            rw [hdst] at hpos hsl hxout hm
            refine Prod.ext (ctx.encPos_eq hpos ?_) ?_
            · change LocalSlot.badTree (ctx.uColSlot ui.1 true) (treeLeafNode ctx.h_bad (ctx.uBadLeaf ui.1 true)) = LocalSlot.badTree sl m
              rw [hsl, ← treeNodeAt_last ctx.h_bad, ← hlast, hm]
            · dsimp only [atomWDst, atomWSrcBlk, atomWHost, hostShift, uXOut, uBlk]
              dsimp only [uXOut, uBlk] at hxout; simp only [↓reduceIte, Bool.false_eq_true] at hxout ⊢
              rw [← ctx.xOutOf_xor ui.1.1.2.1 ui.1.1.1]; exact hxout)⟩
        else
          have hsrc : ui.2 = false := Bool.eq_false_iff.mpr hdst
          have hval : unitStepValid (ctx.uIsBad ui.1 false) (ctx.uIsBad ui.1 true)
              (.bgCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
            rw [hsrc] at hbad hoppF; simp only [Bool.not_false] at hoppF; simp [unitStepValid, hbad, hoppF]
          Sum.inr ⟨.unitW ⟨(ui.1, .bgCross), hval⟩, rfl, Or.inl (by
            rw [hsrc] at hpos hsl hxout hm
            refine Prod.ext (ctx.encPos_eq hpos ?_) hxout
            change LocalSlot.badTree (ctx.uColSlot ui.1 false) (treeLeafNode ctx.h_bad (ctx.uBadLeaf ui.1 false)) = LocalSlot.badTree sl m
            rw [hsl, ← treeNodeAt_last ctx.h_bad, ← hlast, hm])⟩

private noncomputable def auxSlotTargetAt (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool) :
    (ax : ctx.CellAuxAt v ls x') →
    Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) →
    ctx.AuxTargetAt v ls x' :=
  if hf : ctx.isFrozen v then
    fun ax _ => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_pos hf]) ax)
  else match ls with
  | .colSlot _ => fun ax _ => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]) ax)
  | .zeroAct _ => fun ax _ => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]) ax)
  | .inTerm p_lo a =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun ax _ =>
        let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
        let ax' : ctx.InTermAux gb a := cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [dif_pos hg]) ax
        Sum.inr ⟨.inRowRootW gb a ax'.1.1 ax'.1.2, rfl, Or.inl rfl⟩
    else fun ax _ => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [dif_neg hg]) ax)
  | .inRowT p_lo a m =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun ax slot =>
        let ax' : ctx.RowTreeAux m := cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]) ax
        ctx.auxTarget_inRowT v p_lo a m x' hg ax' slot.1
    else fun ax _ => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
  | .rotVert p_lo rv =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun ax slot =>
        let ax' : ctx.RotVertAux rv := cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]) ax
        have hIntEq : ctx.RotIntBundle rv = ctx.CellIntAt v (.rotVert p_lo rv) x' := by
          unfold CellIntAt; dsimp only; rw [if_pos hg]
        match hax : ax' with
        | Sum.inr lp => Sum.inl (cast hIntEq (Sum.inl lp))
        | Sum.inl l =>
          have hslot_deg : slot.1 < ctx.ℛ.deg rv := by
            have htp : ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax =
                ⟨3 + rv.1, by dsimp only [numAuxTypes]; have := rv.2; omega⟩ := by
              unfold cellAuxTypeAt; rw [dif_neg hf]; dsimp only; rw [dif_pos hg]
              change ctx.rotVertAuxType v p_lo rv x' ax' = _; rw [hax]; rfl
            have h1 : slot.1 < ctx.auxPortCount ⟨3 + rv.1, by dsimp only [numAuxTypes]; have := rv.2; omega⟩ :=
              Nat.lt_of_lt_of_eq slot.2 (congrArg ctx.auxPortCount htp)
            exact Nat.lt_of_lt_of_eq h1 (ctx.auxPortCount_rotVert rv)
          ctx.auxTarget_rotVert v p_lo rv x' hg l ⟨slot.1, hslot_deg⟩
    else fun ax _ => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
  | .outRowT p_lo j m =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun ax slot =>
        let ax' : ctx.RowTreeAux m := cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]) ax
        ctx.auxTarget_outRowT v p_lo j m x' hg ax' slot.1
    else fun ax _ => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
  | .outTerm p_lo j =>
    if hg : ctx.isGoodAt v p_lo x' then
      fun ax slot =>
        let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
        let s : Fin ctx.L_slices × Fin ctx.w₀ := cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]) ax
        if hslot0 : slot.1 = 0 then
          Sum.inr ⟨.outRowRootW gb j s.1 s.2, rfl, Or.inr (Prod.ext rfl (xorVec_zero_right x'))⟩
        else
          match ho : ctx.outSlotEndpt gb j s.1 s.2 with
          | none =>
            False.elim (by
              have htp : ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax = ⟨0, by dsimp only [numAuxTypes]; omega⟩ := by
                unfold cellAuxTypeAt; rw [dif_neg hf]; dsimp only; rw [dif_pos hg]
                change Option.elim (ctx.outSlotEndpt gb j s.1 s.2) _ _ = _; rw [ho]; rfl
              have h1 : slot.1 < ctx.auxPortCount ⟨0, by dsimp only [numAuxTypes]; omega⟩ :=
                Nat.lt_of_lt_of_eq slot.2 (congrArg ctx.auxPortCount htp)
              have hpc : ctx.auxPortCount ⟨0, by dsimp only [numAuxTypes]; omega⟩ = 1 := by
                unfold auxPortCount; rw [dif_pos (by dsimp only; omega)]; rfl
              have hlt1 : slot.1 < 1 := Nat.lt_of_lt_of_eq h1 hpc
              omega)
          | some ep => ctx.auxTarget_outTerm_used v p_lo j x' hg s.1 ep
    else fun ax _ => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
  | .contUpT p_lo cIdx m =>
    fun ax slot =>
      let ax' : ctx.ContUpAux v p_lo cIdx m x' := cast (by unfold CellAuxAt; rw [if_neg hf]) ax
      ctx.auxTarget_contUpT v p_lo cIdx m x' ax' slot.1
  | .contLoT p_lo cIdx m =>
    fun ax slot =>
      let ax' : ctx.ContLoAux v p_lo cIdx m x' := cast (by unfold CellAuxAt; rw [if_neg hf]) ax
      ctx.auxTarget_contLoT v p_lo cIdx m x' ax' slot.1
  | .badTree sl m =>
    fun ax slot =>
      let ax' : ctx.BadTreeAux v sl m x' := cast (by unfold CellAuxAt; rw [if_neg hf]) ax
      ctx.auxTarget_badTree v sl m x' ax' slot.1

private noncomputable def auxSlotTarget (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (ax : ctx.CellAux v' x')
    (slot : Fin (ctx.auxPortCount (ctx.cellAuxTypeOf v' x' ax))) : ctx.AuxTarget v' x' :=
  have hv' : ctx.encPos (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 = v' :=
    ctx.posEquiv.apply_symm_apply v'
  match ctx.auxSlotTargetAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ax slot with
  | Sum.inl ib => Sum.inl ib
  | Sum.inr ⟨ao, hw, hend⟩ => Sum.inr ⟨ao, hw, by rwa [hv'] at hend⟩

/-! Cell attachments and the 7 wire/tether maps -/

private def MemActAtt (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :=
  { t : Fin (ctx.cellNumIn v' x') × Fin ctx.E × Bool × Fin ctx.B //
    ctx.isActEdge t.2.1 = true ∧
    (if t.2.2.1 then ctx.dst t.2.1 = (ctx.cellInList v' x' t.1).1 else ctx.src t.2.1 = (ctx.cellInList v' x' t.1).1) ∧
    t.2.2.2.1 < ctx.edgeWidthAt t.2.1 t.2.2.1 (ctx.cellInList v' x' t.1).2 / ctx.u }

private def MemTethAtt (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :=
  { t : Fin (ctx.cellNumIn v' x') × Fin ctx.E × Bool //
    ctx.isTether t.2.1 = true ∧
    (if t.2.2 then ctx.dst t.2.1 = (ctx.cellInList v' x' t.1).1 else ctx.src t.2.1 = (ctx.cellInList v' x' t.1).1) ∧
    0 < ctx.edgeWidthAt t.2.1 t.2.2 (ctx.cellInList v' x' t.1).2 }

private def AuxPortAtt (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :=
  Σ a : Fin (ctx.cellNumAux v' x'), Fin (ctx.auxPortCount (ctx.cellAuxType v' x' a))

private noncomputable instance (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    Fintype (ctx.MemActAtt v' x') := Subtype.fintype _
private noncomputable instance (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    Fintype (ctx.MemTethAtt v' x') := Subtype.fintype _
private noncomputable instance (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    Fintype (ctx.AuxPortAtt v' x') := Sigma.instFintype

private abbrev CellAtt (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :=
  ctx.MemActAtt v' x' ⊕ ctx.MemTethAtt v' x' ⊕ ctx.AuxPortAtt v' x'

private noncomputable def cellNumAtt (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) : ℕ :=
  Fintype.card (ctx.CellAtt v' x')

private noncomputable def cellAttFields (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) : ctx.CellAtt v' x' → Fin 7 → ℕ
  | Sum.inl ma =>
    let q := ma.1.1; let e := ma.1.2.1; let isDst := ma.1.2.2.1; let ch := ma.1.2.2.2
    let tgt := ctx.memActTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst
      ma.2.1 ma.2.2.1 ch ma.2.2.2
    ![0, q.1, e.1, if isDst then 1 else 0, ch.1 * ctx.u, 1, (ctx.atomEquiv tgt.1).1]
  | Sum.inr (Sum.inl mt) =>
    let q := mt.1.1; let e := mt.1.2.1; let isDst := mt.1.2.2
    let tgt := ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst
      mt.2.1 mt.2.2.1 mt.2.2.2
    ![0, q.1, e.1, if isDst then 1 else 0, 0, 1, (ctx.atomEquiv tgt.1).1]
  | Sum.inr (Sum.inr ⟨a, slot⟩) =>
    let ax := (Fintype.equivFin (ctx.CellAux v' x')).symm a
    match ctx.auxSlotTarget v' x' ax slot with
    | Sum.inl ib => ![1, a.1, 0, 0, slot.1 * ctx.u, 0, (Fintype.equivFin (ctx.CellInt v' x') ib).1]
    | Sum.inr tgt => ![1, a.1, 0, 0, slot.1 * ctx.u, 1, (ctx.atomEquiv tgt.1).1]

private noncomputable def cellAtt (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (j : Fin (ctx.cellNumAtt v' x')) : Fin 7 → ℕ :=
  ctx.cellAttFields v' x' ((Fintype.equivFin (ctx.CellAtt v' x')).symm j)

private noncomputable def inPortWireDir (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (q : Fin (ctx.cellNumIn v' x'))
    (e : Fin ctx.E) (isDst : Bool)
    (he : if isDst then ctx.dst e = (ctx.cellInList v' x' q).1 else ctx.src e = (ctx.cellInList v' x' q).1)
    (bit : Fin (ctx.edgeWidthAt e isDst (ctx.cellInList v' x' q).2)) :
    (Σ ib : Fin (ctx.cellNumIntBundles v' x'), Fin (ctx.cellIntBundleWidth v' x' ib)) ⊕ ctx.OutPort v' x' :=
  let mem := (Fintype.equivFin (ctx.CellMember v' x')).symm q
  if hact : ctx.isActEdge e = true then
    have hdiv := ctx.hDiv e (if isDst then xorVec mem.1.2 (ctx.shift e) else mem.1.2) hact
    have hw_eq : ctx.edgeWidthAt e isDst mem.1.2 = ctx.u * (ctx.edgeWidthAt e isDst mem.1.2 / ctx.u) := by
      have h' : ctx.u ∣ ctx.edgeWidthAt e isDst mem.1.2 := by cases isDst <;> exact hdiv
      exact (Nat.mul_div_cancel' h').symm
    have hch_lt : bit.1 / ctx.u < ctx.edgeWidthAt e isDst mem.1.2 / ctx.u :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq bit.2 hw_eq)
    have hch_B : bit.1 / ctx.u < ctx.B := by
      cases isDst
      · exact ctx.width_div_u_lt_B e mem.1.2 hact hch_lt
      · exact ctx.width_div_u_lt_B e (xorVec mem.1.2 (ctx.shift e)) hact hch_lt
    let tgt := ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt
    Sum.inr (ctx.outPortOfAtom v' x' tgt.1 tgt.2.2
      ⟨bit.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩)
  else
    have hteth : ctx.isTether e = true := by
      have hf : ctx.isFrozen (if isDst then ctx.dst e else ctx.src e) = false := by
        have h : (if isDst then ctx.dst e else ctx.src e) = mem.1.1 := by cases isDst <;> exact he
        rw [h]; exact mem.2.1
      cases isDst <;> dsimp only [isActEdge, isTether] at hact ⊢ <;>
        (cases h1 : ctx.isFrozen (ctx.src e) <;> cases h2 : ctx.isFrozen (ctx.dst e) <;> simp [h1, h2] at hf hact ⊢)
    have hwpos : 0 < ctx.edgeWidthAt e isDst mem.1.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
    let tgt := ctx.memTethTarget v' x' mem e isDst hteth he hwpos
    Sum.inr (ctx.outPortOfAtom v' x' tgt.1 tgt.2.2 ⟨bit.1, by rw [tgt.2.1]; exact bit.2⟩)

private noncomputable def inPortWireOut (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (q : Fin (ctx.cellNumIn v' x'))
    (e : Fin ctx.E) (he : ctx.src e = (ctx.cellInList v' x' q).1)
    (bit : Fin (ctx.width e (ctx.cellInList v' x' q).2)) :
    (Σ ib : Fin (ctx.cellNumIntBundles v' x'), Fin (ctx.cellIntBundleWidth v' x' ib)) ⊕ ctx.OutPort v' x' :=
  ctx.inPortWireDir v' x' q e false he bit

private noncomputable def inPortWireIn (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (q : Fin (ctx.cellNumIn v' x'))
    (e : Fin ctx.E) (he : ctx.dst e = (ctx.cellInList v' x' q).1)
    (bit : Fin (ctx.width e (xorVec (ctx.cellInList v' x' q).2 (ctx.shift e)))) :
    (Σ ib : Fin (ctx.cellNumIntBundles v' x'), Fin (ctx.cellIntBundleWidth v' x' ib)) ⊕ ctx.OutPort v' x' :=
  ctx.inPortWireDir v' x' q e true he bit

private noncomputable def auxPortWire (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (a : Fin (ctx.cellNumAux v' x'))
    (p : Fin (ctx.auxArity (ctx.cellAuxType v' x' a))) :
    (Σ ib : Fin (ctx.cellNumIntBundles v' x'), Fin (ctx.cellIntBundleWidth v' x' ib)) ⊕ ctx.OutPort v' x' :=
  let ax := (Fintype.equivFin (ctx.CellAux v' x')).symm a
  have hslot_lt : p.1 / ctx.u < ctx.auxPortCount (ctx.cellAuxType v' x' a) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))
  match ctx.auxSlotTarget v' x' ax ⟨p.1 / ctx.u, hslot_lt⟩ with
  | Sum.inl ib => Sum.inl ⟨Fintype.equivFin (ctx.CellInt v' x') ib, ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩⟩
  | Sum.inr tgt => Sum.inr (ctx.outPortOfAtom v' x' tgt.1 tgt.2.2 ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩)

private noncomputable def tetherOut (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (vx : ctx.FrozenOcc) (hvx : ctx.frozenPos_out vx = (v', x'))
    (e : Fin ctx.E) (he : ctx.src e = vx.1.1) (bit : Fin (ctx.width e vx.1.2)) : ctx.OutPort v' x' :=
  have hsf : ctx.isFrozen (ctx.src e) = true := he.symm ▸ vx.2
  have hdf : ctx.isFrozen (ctx.dst e) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF e ⟨hsf, h⟩
  have hteth : ctx.isTether e = true := by simp [isTether, hsf, hdf]
  let T : ctx.TethInst := ⟨(e, vx.1.2), hteth, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩
  ctx.outPortOfAtom v' x' (.tethW T)
    (Or.inl (by
      rw [((ctx.tethW_ends_eq T).1 hsf).1]
      have hvx' : (⟨(ctx.src e, vx.1.2), hsf⟩ : ctx.FrozenOcc) = vx :=
        Subtype.ext (Prod.ext he rfl)
      rw [hvx', hvx]))
    bit

private noncomputable def tetherIn (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (vx : ctx.FrozenOcc) (hvx : ctx.frozenPos_out vx = (v', x'))
    (e : Fin ctx.E) (he : ctx.dst e = vx.1.1) (bit : Fin (ctx.width e (xorVec vx.1.2 (ctx.shift e)))) :
    ctx.OutPort v' x' :=
  have hdf : ctx.isFrozen (ctx.dst e) = true := he.symm ▸ vx.2
  have hsf : ctx.isFrozen (ctx.src e) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF e ⟨h, hdf⟩
  have hteth : ctx.isTether e = true := by simp [isTether, hsf, hdf]
  let T : ctx.TethInst := ⟨(e, xorVec vx.1.2 (ctx.shift e)), hteth, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩
  ctx.outPortOfAtom v' x' (.tethW T)
    (Or.inr (by
      rw [((ctx.tethW_ends_eq T).2 hsf).2]
      have hvx' : (⟨(ctx.dst e, xorVec (xorVec vx.1.2 (ctx.shift e)) (ctx.shift e)), hdf⟩ : ctx.FrozenOcc) = vx :=
        Subtype.ext (Prod.ext he (xorVec_invol _ _))
      rw [hvx', hvx]))
    bit

private noncomputable def tetherOutSlice (vx : ctx.FrozenOcc) (e : Fin ctx.E)
    (he : ctx.src e = vx.1.1) : Fin ctx.E_out × ℕ :=
  have hsf : ctx.isFrozen (ctx.src e) = true := he.symm ▸ vx.2
  have hdf : ctx.isFrozen (ctx.dst e) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF e ⟨hsf, h⟩
  have hteth : ctx.isTether e = true := by simp [isTether, hsf, hdf]
  if hw : 0 < ctx.width e vx.1.2 then
    let T : ctx.TethInst := ⟨(e, vx.1.2), hteth, hw⟩
    (ctx.hostEquiv (ctx.atomWHost (.tethW T)), ctx.atomWOff (.tethW T))
  else
    (ctx.hostEquiv (ctx.tethHostOf e hteth vx.1.2), 0)

private noncomputable def tetherInSlice (vx : ctx.FrozenOcc) (e : Fin ctx.E)
    (he : ctx.dst e = vx.1.1) : Fin ctx.E_out × ℕ :=
  have hdf : ctx.isFrozen (ctx.dst e) = true := he.symm ▸ vx.2
  have hsf : ctx.isFrozen (ctx.src e) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF e ⟨h, hdf⟩
  have hteth : ctx.isTether e = true := by simp [isTether, hsf, hdf]
  if hw : 0 < ctx.width e (xorVec vx.1.2 (ctx.shift e)) then
    let T : ctx.TethInst := ⟨(e, xorVec vx.1.2 (ctx.shift e)), hteth, hw⟩
    (ctx.hostEquiv (ctx.atomWHost (.tethW T)), ctx.atomWOff (.tethW T))
  else
    (ctx.hostEquiv (ctx.tethHostOf e hteth (xorVec vx.1.2 (ctx.shift e))), 0)

/-! ## Section 4a: Host-Graph Structural Bounds (`no_ff`, `adj1`, `act_deg ≤ 3`, `full_deg ≤ D_full_out`) -/

private lemma treeLeafNode_inj {h : ℕ} {l₁ l₂ : Fin (2 ^ h)}
    (heq : treeLeafNode h l₁ = treeLeafNode h l₂) : l₁ = l₂ := by
  have h1 := congrArg Fin.val heq
  dsimp only [treeLeafNode] at h1
  exact Fin.ext (by omega)

private lemma treeLeafNode_ge_numInt {h : ℕ} (l : Fin (2 ^ h)) :
    treeNumInt h ≤ (treeLeafNode h l).1 := by
  dsimp only [treeLeafNode, treeNumInt]; omega

private lemma originPos_encPos (v : Fin ctx.H) (ls : ctx.LSlot) :
    ctx.originPos (ctx.encPos v ls) = v :=
  originPos_posSlotEquiv _ _ _ _ _ _ _ _ v ls

private lemma isFrozen_out_encPos (v : Fin ctx.H) (ls : ctx.LSlot) :
    ctx.isFrozen_out (ctx.encPos v ls) = ctx.isFrozen v := by
  dsimp only [isFrozen_out]; rw [ctx.originPos_encPos]

private lemma actIdxEnd_ne_of_src_eq_dst (e : Fin ctx.E) (he : ctx.isActEdge e = true)
    (hloop : ctx.src e = ctx.dst e) :
    ctx.actIdxEnd e he false ≠ ctx.actIdxEnd e he true := by
  intro heq
  have h1 := ctx.actIdxEnd_spec e he false
  have h2 := ctx.actIdxEnd_spec e he true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [← hloop, ← heq, h1] at h2
  have h3 := Option.some.inj h2
  exact Bool.false_ne_true (congrArg Prod.snd h3)

private lemma hostSrc_ne_dst (he : ctx.HostEdge) : ctx.hostSrc he ≠ ctx.hostDst he := by
  intro heq
  have hslot : ctx.hostSrcSlot he = ctx.hostDstSlot he := ctx.posEquiv.injective heq
  cases he with
  | inRowRoot v p a => cases (Prod.mk.inj hslot).2
  | inRowTree v p a e =>
    have h2 : treeEdgeSrc ctx.h_row e = treeEdgeDst ctx.h_row e := by
      have := (Prod.mk.inj hslot).2; injection this
    exact treeEdgeSrc_ne_dst ctx.h_row e h2
  | inRowAtt v p a lane => cases (Prod.mk.inj hslot).2
  | rotInt v p ie =>
    have h2 : rotIntV1 ctx.ℛ ctx.hℛ_touch ie.1 = rotIntV2 ctx.ℛ ctx.hℛ_touch ie.1 := by
      have := (Prod.mk.inj hslot).2; injection this
    have hlt := (rotInt_outer_endpoints ctx.ℛ ctx.hℛ_touch ie.1 ie.2).1
    exact ne_of_lt hlt h2
  | outRowAtt v p j lane => cases (Prod.mk.inj hslot).2
  | outRowTree v p j e =>
    have h2 : treeEdgeSrc ctx.h_row e = treeEdgeDst ctx.h_row e := by
      have := (Prod.mk.inj hslot).2; injection this
    exact treeEdgeSrc_ne_dst ctx.h_row e h2
  | outRowRoot v p j => cases (Prod.mk.inj hslot).2
  | contUpAtt d => cases (Prod.mk.inj hslot).2
  | contUpTree v p c e =>
    have h2 : treeEdgeSrc ctx.y e = treeEdgeDst ctx.y e := by
      have := (Prod.mk.inj hslot).2; injection this
    exact treeEdgeSrc_ne_dst ctx.y e h2
  | contBridge v p c => cases (Prod.mk.inj hslot).2
  | contLoTree v p c e =>
    have h2 : treeEdgeSrc ctx.h_rc e = treeEdgeDst ctx.h_rc e := by
      have := (Prod.mk.inj hslot).2; injection this
    exact treeEdgeSrc_ne_dst ctx.h_rc e h2
  | badTreeRoot v sl => cases (Prod.mk.inj hslot).2
  | badTreeEdge v sl e =>
    have h2 : treeEdgeSrc ctx.h_bad e = treeEdgeDst ctx.h_bad e := by
      have := (Prod.mk.inj hslot).2; injection this
    exact treeEdgeSrc_ne_dst ctx.h_bad e h2
  | ggEdge d =>
    have hloop : ctx.src d.1.1 = ctx.dst d.1.1 := (Prod.mk.inj hslot).1
    have hne := ctx.actIdxEnd_ne_of_src_eq_dst d.1.1 d.2.1 hloop
    have h2 := (Prod.mk.inj hslot).2
    have hj : ctx.contactOff (ctx.src d.1.1) (ctx.actIdxEnd d.1.1 d.2.1 false) d.1.2.2.1.1 + d.1.2.2.2.1 =
        ctx.contactOff (ctx.dst d.1.1) (ctx.actIdxEnd d.1.1 d.2.1 true)
          (ggPartner ctx.ϱ (ctx.eV (ctx.src d.1.1)) (ctx.eV (ctx.dst d.1.1))
            d.1.2.1.1 d.1.2.2.1.1 (ctx.τLo d.1.1)).2 + d.1.2.2.2.1 := by
      injection h2 with _ hjf; exact congrArg Fin.val hjf
    have hb := ggPartner_bounds (τ_lo := ctx.τLo d.1.1)
      (ctx.heV_bounds (ctx.src d.1.1)).2 (ctx.heV_bounds (ctx.dst d.1.1)).2 d.2.2.1 d.2.2.2.1
    have hspec2 : ctx.actInc (ctx.src d.1.1) (ctx.actIdxEnd d.1.1 d.2.1 true) = some (d.1.1, true) := by
      have h := ctx.actIdxEnd_spec d.1.1 d.2.1 true
      simp only [↓reduceIte] at h; rwa [← hloop] at h
    have hsub2 : (ggPartner ctx.ϱ (ctx.eV (ctx.src d.1.1)) (ctx.eV (ctx.dst d.1.1))
        d.1.2.1.1 d.1.2.2.1.1 (ctx.τLo d.1.1)).2 <
        2 ^ (ctx.eV (ctx.src d.1.1) - min (ctx.eV (ctx.src d.1.1)) (ctx.eV (ctx.dst d.1.1))) :=
      Nat.lt_of_lt_of_eq hb.2 (by rw [congrArg ctx.eV hloop])
    have hj' : ctx.contactOff (ctx.src d.1.1) (ctx.actIdxEnd d.1.1 d.2.1 false) d.1.2.2.1.1 + d.1.2.2.2.1 =
        ctx.contactOff (ctx.src d.1.1) (ctx.actIdxEnd d.1.1 d.2.1 true)
          (ggPartner ctx.ϱ (ctx.eV (ctx.src d.1.1)) (ctx.eV (ctx.dst d.1.1))
            d.1.2.1.1 d.1.2.2.1.1 (ctx.τLo d.1.1)).2 + d.1.2.2.2.1 :=
      hj.trans (congrArg (fun v => ctx.contactOff v (ctx.actIdxEnd d.1.1 d.2.1 true) _ + d.1.2.2.2.1) hloop.symm)
    exact ctx.hcontact_disj (ctx.src d.1.1) (ctx.actIdxEnd d.1.1 d.2.1 false) (ctx.actIdxEnd d.1.1 d.2.1 true)
      (d.1.1, false) (d.1.1, true) d.1.2.2.1.1 _ (ctx.isFrozen_of_actEdge d.2.1).1
      (ctx.actIdxEnd_spec d.1.1 d.2.1 false) hspec2 d.2.2.2.1 hsub2 (Or.inl hne)
      d.1.2.2.2.1 d.1.2.2.2.1 d.2.2.2.2 d.2.2.2.2 hj'
  | bgEdge d => cases (Prod.mk.inj hslot).2
  | gbEdge d => cases (Prod.mk.inj hslot).2
  | bbEdge d =>
    have hloop : ctx.src d.1.1 = ctx.dst d.1.1 := (Prod.mk.inj hslot).1
    have hne := ctx.actIdxEnd_ne_of_src_eq_dst d.1.1 d.2.1 hloop
    have h2 := (Prod.mk.inj hslot).2
    injection h2 with _ hlf
    have hlf_eq := congrArg Fin.val (treeLeafNode_inj hlf)
    dsimp only at hlf_eq
    have hrc1 : d.1.2.2.1 < K_rc ctx.s_c := d.1.2.2.2
    have hsym := applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec
    have hrc2 : relCodeOf ctx.ϱ ctx.s_c d.2.2.2.choose.1 (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1) < K_rc ctx.s_c :=
      hsym.2.2.1
    have ha_eq : (ctx.actIdxEnd d.1.1 d.2.1 false).1 = (ctx.actIdxEnd d.1.1 d.2.1 true).1 := by
      have hkpos : 0 < K_rc ctx.s_c := lt_of_le_of_lt (Nat.zero_le _) hrc1
      have hdiv := congrArg (· / K_rc ctx.s_c) hlf_eq
      rw [mul_comm _ (K_rc ctx.s_c), mul_comm _ (K_rc ctx.s_c),
        Nat.mul_add_div hkpos, Nat.mul_add_div hkpos,
        Nat.div_eq_of_lt hrc1, Nat.div_eq_of_lt hrc2, add_zero, add_zero] at hdiv
      exact hdiv
    exact hne (Fin.ext ha_eq)
  | tethEdge d =>
    have hloop : ctx.src d.1.1 = ctx.dst d.1.1 := by
      have h1 := congrArg Prod.fst hslot
      dsimp only [hostSrcSlot, hostDstSlot] at h1
      by_cases hsf : ctx.isFrozen (ctx.src d.1.1) = true
      · simp only [hsf] at h1; exact h1
      · simp only [hsf] at h1; exact h1
    rcases ctx.isTether_ends d.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hloop, h2] at h1; cases h1
    · rw [hloop, h2] at h1; cases h1

private lemma host_isFrozen_src_dst_nonTeth (he : ctx.HostEdge) (hnt : ∀ d, he ≠ .tethEdge d) :
    ctx.isFrozen_out (ctx.hostSrc he) = false ∧ ctx.isFrozen_out (ctx.hostDst he) = false := by
  cases he with
  | inRowRoot v _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | inRowTree v _ _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | inRowAtt v _ _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | rotInt v _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | outRowAtt v _ _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | outRowTree v _ _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | outRowRoot v _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | contUpAtt d => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact d.2.1, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact d.2.1⟩
  | contUpTree v _ _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | contBridge v _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | contLoTree v _ _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | badTreeRoot v _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | badTreeEdge v _ _ => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact v.2, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact v.2⟩
  | ggEdge d => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact (ctx.isFrozen_of_actEdge d.2.1).1, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact (ctx.isFrozen_of_actEdge d.2.1).2⟩
  | bgEdge d => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact (ctx.isFrozen_of_actEdge d.2.1).1, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact (ctx.isFrozen_of_actEdge d.2.1).2⟩
  | gbEdge d => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact (ctx.isFrozen_of_actEdge d.2.1).1, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact (ctx.isFrozen_of_actEdge d.2.1).2⟩
  | bbEdge d => exact ⟨by rw [hostSrc, ← encPos, ctx.isFrozen_out_encPos]; exact (ctx.isFrozen_of_actEdge d.2.1).1, by rw [hostDst, ← encPos, ctx.isFrozen_out_encPos]; exact (ctx.isFrozen_of_actEdge d.2.1).2⟩
  | tethEdge d => exact False.elim (hnt d rfl)

private lemma host_teth_origin (d : ctx.TethData) :
    ctx.originPos (ctx.hostSrc (.tethEdge d)) = ctx.src d.1.1 ∧
    ctx.originPos (ctx.hostDst (.tethEdge d)) = ctx.dst d.1.1 := by
  constructor
  · dsimp only [hostSrc, hostSrcSlot]; split_ifs <;> exact ctx.originPos_encPos _ _
  · dsimp only [hostDst, hostDstSlot]; split_ifs <;> exact ctx.originPos_encPos _ _

private lemma host_no_ff (e' : Fin ctx.E_out) :
    ¬(ctx.isFrozen_out (ctx.src_out e') = true ∧ ctx.isFrozen_out (ctx.dst_out e') = true) := by
  dsimp only [src_out, dst_out]
  set he := ctx.hostEquiv.symm e'
  by_cases ht : ∃ d, he = .tethEdge d
  · rcases ht with ⟨d, hd⟩
    rw [hd]; dsimp only [isFrozen_out]
    rw [(ctx.host_teth_origin d).1, (ctx.host_teth_origin d).2]
    exact ctx.hNoFF d.1.1
  · have hnt : ∀ d, he ≠ .tethEdge d := fun d h => ht ⟨d, h⟩
    intro hff
    have h1 := (ctx.host_isFrozen_src_dst_nonTeth he hnt).1
    rw [h1] at hff; cases hff.1

private lemma isActEdge_out_iff (he : ctx.HostEdge) :
    (!ctx.isFrozen_out (ctx.hostSrc he) && !ctx.isFrozen_out (ctx.hostDst he)) = true ↔
      ∀ d, he ≠ .tethEdge d := by
  constructor
  · intro hact d hd; subst hd
    dsimp only [isFrozen_out] at hact
    rw [(ctx.host_teth_origin d).1, (ctx.host_teth_origin d).2] at hact
    rcases ctx.isTether_ends d.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp [h1] at hact
    · simp [h2] at hact
  · intro hnt
    have h := ctx.host_isFrozen_src_dst_nonTeth he hnt
    simp [h.1, h.2]

private lemma host_adj1 (e' : Fin ctx.E_out) :
    ctx.originPos (ctx.src_out e') = ctx.originPos (ctx.dst_out e') ∨
    ∃ e : Fin ctx.E,
      (ctx.src e = ctx.originPos (ctx.src_out e') ∧ ctx.dst e = ctx.originPos (ctx.dst_out e')) ∨
      (ctx.dst e = ctx.originPos (ctx.src_out e') ∧ ctx.src e = ctx.originPos (ctx.dst_out e')) := by
  dsimp only [src_out, dst_out]
  cases he : ctx.hostEquiv.symm e' with
  | inRowRoot v _ _ | inRowTree v _ _ _ | inRowAtt v _ _ _ | rotInt v _ _
  | outRowAtt v _ _ _ | outRowTree v _ _ _ | outRowRoot v _ _ | contUpAtt _
  | contUpTree v _ _ _ | contBridge v _ _ | contLoTree v _ _ _ | badTreeRoot v _ | badTreeEdge v _ _ =>
    exact Or.inl (by dsimp only [hostSrc, hostDst, hostSrcSlot, hostDstSlot]; rw [ctx.originPos_encPos, ctx.originPos_encPos])
  | ggEdge d | bgEdge d | gbEdge d | bbEdge d =>
    exact Or.inr ⟨d.1.1, Or.inl ⟨by dsimp only [hostSrc, hostSrcSlot]; rw [ctx.originPos_encPos],
      by dsimp only [hostDst, hostDstSlot]; rw [ctx.originPos_encPos]⟩⟩
  | tethEdge d =>
    exact Or.inr ⟨d.1.1, Or.inl ⟨(ctx.host_teth_origin d).1.symm, (ctx.host_teth_origin d).2.symm⟩⟩

/-! Active-degree uniqueness helpers for `host_act_deg_le_three` -/

private lemma contactOff_eq_unique (v : Fin ctx.H) (hf : ctx.isFrozen v = false)
    {a₁ a₂ : Fin ctx.Δ} {pr₁ pr₂ : Fin ctx.E × Bool} {s₁ s₂ t₁ t₂ : ℕ}
    (ha₁ : ctx.actInc v a₁ = some pr₁) (ha₂ : ctx.actInc v a₂ = some pr₂)
    (hs₁ : s₁ < 2 ^ (ctx.eV v - ctx.eMinEdge pr₁.1))
    (hs₂ : s₂ < 2 ^ (ctx.eV v - ctx.eMinEdge pr₂.1))
    (ht₁ : t₁ < ctx.qOfEdge pr₁.1) (ht₂ : t₂ < ctx.qOfEdge pr₂.1)
    (heq : ctx.contactOff v a₁ s₁ + t₁ = ctx.contactOff v a₂ s₂ + t₂) :
    a₁ = a₂ ∧ pr₁ = pr₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have has : a₁ = a₂ ∧ s₁ = s₂ := by
    by_contra hne
    have hor : a₁ ≠ a₂ ∨ s₁ ≠ s₂ := by tauto
    exact ctx.hcontact_disj v a₁ a₂ pr₁ pr₂ s₁ s₂ hf ha₁ ha₂ hs₁ hs₂ hor t₁ t₂ ht₁ ht₂ heq
  rcases has with ⟨rfl, rfl⟩
  have hpr : pr₁ = pr₂ := Option.some.inj (ha₁.symm.trans ha₂)
  subst hpr
  exact ⟨rfl, rfl, rfl, Nat.add_left_cancel heq⟩

private lemma contUpAtt_unique_at_outTerm (v : Fin ctx.H) (p_lo : Fin ctx.r) (j : Fin ctx.Y)
    {d₁ d₂ : ctx.ContUpAttData}
    (h1 : ctx.hostSrcSlot (.contUpAtt d₁) = (v, .outTerm p_lo j))
    (h2 : ctx.hostSrcSlot (.contUpAtt d₂) = (v, .outTerm p_lo j)) :
    d₁ = d₂ := by
  rcases d₁ with ⟨⟨v₁, p₁, a₁, s₁, t₁⟩, hg₁⟩
  rcases d₂ with ⟨⟨v₂, p₂, a₂, s₂, t₂⟩, hg₂⟩
  dsimp only [hostSrcSlot] at h1 h2
  have hv1 : v₁ = v := (Prod.mk.inj h1).1
  have hv2 : v₂ = v := (Prod.mk.inj h2).1
  subst v₁; subst v₂
  have hs1 := (Prod.mk.inj h1).2; have hs2 := (Prod.mk.inj h2).2
  injection hs1 with hp1 hj1; injection hs2 with hp2 hj2
  have hj_eq : ctx.contactOff v a₁ s₁.1 + t₁.1 = ctx.contactOff v a₂ s₂.1 + t₂.1 :=
    (congrArg Fin.val hj1).trans (congrArg Fin.val hj2).symm
  have hpr1 := hg₁.2.choose_spec; have hpr2 := hg₂.2.choose_spec
  have hu := ctx.contactOff_eq_unique v hg₁.1 hpr1.1 hpr2.1 hpr1.2.1 hpr2.2.1 hpr1.2.2 hpr2.2.2 hj_eq
  exact Subtype.ext (Prod.ext rfl (Prod.ext (hp1.trans hp2.symm)
    (Prod.ext hu.1 (Prod.ext (Fin.ext hu.2.2.1) (Fin.ext hu.2.2.2)))))

private lemma contUpAtt_unique_at_contUpT (v : Fin ctx.H) (p' : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.y)) {d₁ d₂ : ctx.ContUpAttData}
    (h1 : ctx.hostDstSlot (.contUpAtt d₁) = (v, .contUpT p' cIdx m))
    (h2 : ctx.hostDstSlot (.contUpAtt d₂) = (v, .contUpT p' cIdx m)) :
    d₁ = d₂ := by
  rcases d₁ with ⟨⟨v₁, p₁, a₁, s₁, t₁⟩, hg₁⟩
  rcases d₂ with ⟨⟨v₂, p₂, a₂, s₂, t₂⟩, hg₂⟩
  dsimp only [hostDstSlot] at h1 h2
  have hv1 : v₁ = v := (Prod.mk.inj h1).1
  have hv2 : v₂ = v := (Prod.mk.inj h2).1
  subst v₁; subst v₂
  have hs1 := (Prod.mk.inj h1).2; have hs2 := (Prod.mk.inj h2).2
  injection hs1 with hp1 hc1 hm1; injection hs2 with hp2 hc2 hm2
  have hc_eq : ctx.contactOff v a₁ s₁.1 + 0 = ctx.contactOff v a₂ s₂.1 + 0 := by
    simpa only [add_zero] using (congrArg Fin.val hc1).trans (congrArg Fin.val hc2).symm
  have hpr1 := hg₁.2.choose_spec; have hpr2 := hg₂.2.choose_spec
  have hu := ctx.contactOff_eq_unique v hg₁.1 hpr1.1 hpr2.1 hpr1.2.1 hpr2.2.1
    (ctx.hq_pos _) (ctx.hq_pos _) hc_eq
  have ht_eq : t₁ = t₂ := treeLeafNode_inj (hm1.trans hm2.symm)
  exact Subtype.ext (Prod.ext rfl (Prod.ext (hp1.trans hp2.symm)
    (Prod.ext hu.1 (Prod.ext (Fin.ext hu.2.2.1) ht_eq))))

private lemma ggEdge_incident_unique (v : Fin ctx.H) (p_lo : Fin ctx.r) (j : Fin ctx.Y)
    {d₁ d₂ : ctx.GgData} {b₁ b₂ : Bool}
    (h1 : (if b₁ then ctx.hostDstSlot (.ggEdge d₁) else ctx.hostSrcSlot (.ggEdge d₁)) = (v, .outTerm p_lo j))
    (h2 : (if b₂ then ctx.hostDstSlot (.ggEdge d₂) else ctx.hostSrcSlot (.ggEdge d₂)) = (v, .outTerm p_lo j)) :
    d₁ = d₂ ∧ b₁ = b₂ := by
  have extract : ∀ (d : ctx.GgData) (b : Bool),
      (if b then ctx.hostDstSlot (.ggEdge d) else ctx.hostSrcSlot (.ggEdge d)) = (v, .outTerm p_lo j) →
      ∃ (aIdx : Fin ctx.Δ) (subC : ℕ),
        ctx.isFrozen v = false ∧
        ctx.actInc v aIdx = some (d.1.1, b) ∧
        subC < 2 ^ (ctx.eV v - ctx.eMinEdge d.1.1) ∧
        ctx.contactOff v aIdx subC + d.1.2.2.2.1 = j.1 ∧
        (b = false → d.1.2.1 = p_lo ∧ d.1.2.2.1.1 = subC) ∧
        (b = true →
          ggPartner ctx.ϱ (ctx.eV (ctx.src d.1.1)) (ctx.eV (ctx.dst d.1.1))
            d.1.2.1.1 d.1.2.2.1.1 (ctx.τLo d.1.1) = (p_lo.1, subC)) := by
    intro d b hb
    cases b
    · dsimp only [hostSrcSlot] at hb
      have hv : ctx.src d.1.1 = v := (Prod.mk.inj hb).1
      have hs := (Prod.mk.inj hb).2; injection hs with hp hj
      refine ⟨ctx.actIdxEnd d.1.1 d.2.1 false, d.1.2.2.1.1, hv ▸ (ctx.isFrozen_of_actEdge d.2.1).1,
        hv ▸ ctx.actIdxEnd_spec d.1.1 d.2.1 false, hv ▸ d.2.2.2.1, hv ▸ congrArg Fin.val hj,
        fun _ => ⟨hp, rfl⟩, fun h => Bool.false_ne_true h |>.elim⟩
    · dsimp only [hostDstSlot] at hb
      have hv : ctx.dst d.1.1 = v := (Prod.mk.inj hb).1
      have hs := (Prod.mk.inj hb).2; injection hs with hp hj
      have hgb := ggPartner_bounds (τ_lo := ctx.τLo d.1.1)
        (ctx.heV_bounds (ctx.src d.1.1)).2 (ctx.heV_bounds (ctx.dst d.1.1)).2 d.2.2.1 d.2.2.2.1
      refine ⟨ctx.actIdxEnd d.1.1 d.2.1 true,
        (ggPartner ctx.ϱ (ctx.eV (ctx.src d.1.1)) (ctx.eV (ctx.dst d.1.1))
          d.1.2.1.1 d.1.2.2.1.1 (ctx.τLo d.1.1)).2,
        hv ▸ (ctx.isFrozen_of_actEdge d.2.1).2,
        hv ▸ ctx.actIdxEnd_spec d.1.1 d.2.1 true, hv ▸ hgb.2, hv ▸ congrArg Fin.val hj,
        fun h => Bool.false_ne_true h.symm |>.elim,
        fun _ => Prod.ext (congrArg Fin.val hp) rfl⟩
  rcases extract d₁ b₁ h1 with ⟨a₁, s₁, hf, ha₁, hs₁, hj₁, hF₁, hT₁⟩
  rcases extract d₂ b₂ h2 with ⟨a₂, s₂, _, ha₂, hs₂, hj₂, hF₂, hT₂⟩
  have hu := ctx.contactOff_eq_unique v hf ha₁ ha₂ hs₁ hs₂ d₁.2.2.2.2 d₂.2.2.2.2 (hj₁.trans hj₂.symm)
  have he_eq : d₁.1.1 = d₂.1.1 := (Prod.mk.inj hu.2.1).1
  have hb_eq : b₁ = b₂ := (Prod.mk.inj hu.2.1).2
  subst hb_eq
  refine ⟨Subtype.ext ?_, rfl⟩
  cases b₁
  · have h1' := hF₁ rfl; have h2' := hF₂ rfl
    exact Prod.ext he_eq (Prod.ext (h1'.1.trans h2'.1.symm)
      (Prod.ext (Fin.ext (h1'.2.trans (hu.2.2.1.trans h2'.2.symm))) (Fin.ext hu.2.2.2)))
  · have h1' := hT₁ rfl; have h2' := hT₂ rfl
    have heq_gg : ggPartner ctx.ϱ (ctx.eV (ctx.src d₁.1.1)) (ctx.eV (ctx.dst d₁.1.1))
        d₁.1.2.1.1 d₁.1.2.2.1.1 (ctx.τLo d₁.1.1) =
        ggPartner ctx.ϱ (ctx.eV (ctx.src d₁.1.1)) (ctx.eV (ctx.dst d₁.1.1))
          d₂.1.2.1.1 d₂.1.2.2.1.1 (ctx.τLo d₁.1.1) := by
      rw [h1', hu.2.2.1, ← h2', he_eq]
    have hinv1 := ggPartner_invol (ϱ := ctx.ϱ) (e₁ := ctx.eV (ctx.src d₁.1.1))
      (e₂ := ctx.eV (ctx.dst d₁.1.1)) (p_lo₁ := d₁.1.2.1.1) (τ_lo := ctx.τLo d₁.1.1) d₁.2.2.2.1
    have hinv2 := ggPartner_invol (ϱ := ctx.ϱ) (e₁ := ctx.eV (ctx.src d₂.1.1))
      (e₂ := ctx.eV (ctx.dst d₂.1.1)) (p_lo₁ := d₂.1.2.1.1) (τ_lo := ctx.τLo d₂.1.1) d₂.2.2.2.1
    have hpair : (d₁.1.2.1.1, d₁.1.2.2.1.1) = (d₂.1.2.1.1, d₂.1.2.2.1.1) := by
      rw [← hinv1, heq_gg, he_eq, hinv2]
    exact Prod.ext he_eq (Prod.ext (Fin.ext (congrArg Prod.fst hpair))
      (Prod.ext (Fin.ext (congrArg Prod.snd hpair)) (Fin.ext hu.2.2.2)))

private lemma bgGb_at_contLoT_unique (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_rc))
    {e₁ e₂ : ctx.HostEdge}
    (h1 : (∃ d, e₁ = .bgEdge d ∧ ctx.hostDstSlot e₁ = (v, .contLoT p_lo cIdx m)) ∨
          (∃ d, e₁ = .gbEdge d ∧ ctx.hostSrcSlot e₁ = (v, .contLoT p_lo cIdx m)))
    (h2 : (∃ d, e₂ = .bgEdge d ∧ ctx.hostDstSlot e₂ = (v, .contLoT p_lo cIdx m)) ∨
          (∃ d, e₂ = .gbEdge d ∧ ctx.hostSrcSlot e₂ = (v, .contLoT p_lo cIdx m))) :
    e₁ = e₂ := by
  have extract : ∀ e',
      ((∃ d, e' = .bgEdge d ∧ ctx.hostDstSlot e' = (v, .contLoT p_lo cIdx m)) ∨
       (∃ d, e' = .gbEdge d ∧ ctx.hostSrcSlot e' = (v, .contLoT p_lo cIdx m))) →
      ∃ (e : Fin ctx.E) (isDst : Bool) (aIdx : Fin ctx.Δ) (subC : ℕ) (sl : Fin (2 * ctx.r)) (rc : Fin (K_rc ctx.s_c)),
        ctx.isFrozen v = false ∧
        ctx.actInc v aIdx = some (e, isDst) ∧
        subC < 2 ^ (ctx.eV v - ctx.eMinEdge e) ∧
        ctx.contactOff v aIdx subC = cIdx.1 ∧
        applyRelCode ctx.ϱ ctx.s_c (depthOfSlot sl.1) (prefixOfSlot sl.1) (ctx.τLo e) rc.1 = some (ctx.jV v, p_lo.1) ∧
        depthOfSlot sl.1 ≤ ctx.ϱ ∧
        (∃ hlt : relCodeOf ctx.ϱ ctx.s_c (ctx.jV v) (depthOfSlot sl.1) (prefixOfSlot sl.1) (ctx.τLo e) < 2 ^ ctx.h_rc,
          m = treeLeafNode ctx.h_rc ⟨relCodeOf ctx.ϱ ctx.s_c (ctx.jV v) (depthOfSlot sl.1) (prefixOfSlot sl.1) (ctx.τLo e), hlt⟩) ∧
        (isDst = true → ∃ d : ctx.BgData, e' = .bgEdge d ∧ d.1 = (e, sl, rc)) ∧
        (isDst = false → ∃ d : ctx.GbData, e' = .gbEdge d ∧ d.1 = (e, sl, rc)) := by
    intro e' h
    rcases h with ⟨d, rfl, hdst⟩ | ⟨d, rfl, hsrc⟩
    · dsimp only [hostDstSlot] at hdst
      have hv : ctx.dst d.1.1 = v := (Prod.mk.inj hdst).1
      have hs := (Prod.mk.inj hdst).2; injection hs with hp hc hm
      have hsub := subCOfBad_lt ctx.ϱ (ctx.eV (ctx.src d.1.1)) (ctx.eV (ctx.dst d.1.1))
        (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1)
      have hsub' : subCOfBad ctx.ϱ (ctx.eV (ctx.src d.1.1)) (ctx.eV (ctx.dst d.1.1))
          (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1) <
          2 ^ (ctx.eV v - ctx.eMinEdge d.1.1) := by dsimp only [eMinEdge]; rw [← hv]; exact hsub
      have hp_eq : d.2.2.2.2.choose = p_lo.1 := congrArg Fin.val hp
      have hrc_lt : relCodeOf ctx.ϱ ctx.s_c (ctx.jV v) (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1) < 2 ^ ctx.h_rc := by
        rw [← hv]
        exact lt_of_lt_of_le (applyRelCode_symm d.2.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _))
          d.2.2.2.2.choose_spec.2).2.2.1 ctx.Krc_le_pow_hRc
      refine ⟨d.1.1, true, ctx.actIdxEnd d.1.1 d.2.1 true, _, d.1.2.1, d.1.2.2,
        hv ▸ (ctx.isFrozen_of_actEdge d.2.1).2, hv ▸ ctx.actIdxEnd_spec d.1.1 d.2.1 true,
        hsub', hv ▸ congrArg Fin.val hc,
        by rw [← hv, ← hp_eq]; exact d.2.2.2.2.choose_spec.2, d.2.2.2.1,
        ⟨hrc_lt, by rw [← hm]; exact congrArg (treeLeafNode ctx.h_rc) (Fin.ext (by dsimp only; rw [hv]))⟩,
        fun _ => ⟨d, rfl, rfl⟩, fun h => Bool.false_ne_true h.symm |>.elim⟩
    · dsimp only [hostSrcSlot] at hsrc
      have hv : ctx.src d.1.1 = v := (Prod.mk.inj hsrc).1
      have hs := (Prod.mk.inj hsrc).2; injection hs with hp hc hm
      have hsub : subCOfBad ctx.ϱ (ctx.eV (ctx.dst d.1.1)) (ctx.eV (ctx.src d.1.1))
          (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1) <
          2 ^ (ctx.eV (ctx.src d.1.1) - ctx.eMinEdge d.1.1) := by
        simpa only [eMinEdge, min_comm (ctx.eV (ctx.dst d.1.1))] using
          subCOfBad_lt ctx.ϱ (ctx.eV (ctx.dst d.1.1)) (ctx.eV (ctx.src d.1.1))
            (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1)
      have hsub' : subCOfBad ctx.ϱ (ctx.eV (ctx.dst d.1.1)) (ctx.eV (ctx.src d.1.1))
          (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1) <
          2 ^ (ctx.eV v - ctx.eMinEdge d.1.1) := by dsimp only [eMinEdge]; rw [← hv]; exact hsub
      have hp_eq : d.2.2.2.2.choose = p_lo.1 := congrArg Fin.val hp
      have hrc_lt : relCodeOf ctx.ϱ ctx.s_c (ctx.jV v) (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1) < 2 ^ ctx.h_rc := by
        rw [← hv]
        exact lt_of_lt_of_le (applyRelCode_symm d.2.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _))
          d.2.2.2.2.choose_spec.2).2.2.1 ctx.Krc_le_pow_hRc
      refine ⟨d.1.1, false, ctx.actIdxEnd d.1.1 d.2.1 false, _, d.1.2.1, d.1.2.2,
        hv ▸ (ctx.isFrozen_of_actEdge d.2.1).1, hv ▸ ctx.actIdxEnd_spec d.1.1 d.2.1 false,
        hsub', hv ▸ congrArg Fin.val hc,
        by rw [← hv, ← hp_eq]; exact d.2.2.2.2.choose_spec.2, d.2.2.2.1,
        ⟨hrc_lt, by rw [← hm]; exact congrArg (treeLeafNode ctx.h_rc) (Fin.ext (by dsimp only; rw [hv]))⟩,
        fun h => Bool.false_ne_true h |>.elim, fun _ => ⟨d, rfl, rfl⟩⟩
  rcases extract e₁ h1 with ⟨ed₁, b₁, a₁, s₁, sl₁, rc₁, hf, ha₁, hs₁, hc₁, hap₁, hle₁, ⟨_, hm₁⟩, hT₁, hF₁⟩
  rcases extract e₂ h2 with ⟨ed₂, b₂, a₂, s₂, sl₂, rc₂, _, ha₂, hs₂, hc₂, hap₂, hle₂, ⟨_, hm₂⟩, hT₂, hF₂⟩
  have hu := ctx.contactOff_eq_unique v hf ha₁ ha₂ hs₁ hs₂ (ctx.hq_pos _) (ctx.hq_pos _)
    (by simpa only [add_zero] using hc₁.trans hc₂.symm)
  have hed : ed₁ = ed₂ := congrArg Prod.fst hu.2.1
  have hb : b₁ = b₂ := congrArg Prod.snd hu.2.1
  subst hed; subst hb
  have hrc_back : relCodeOf ctx.ϱ ctx.s_c (ctx.jV v) (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1) (ctx.τLo ed₁) =
      relCodeOf ctx.ϱ ctx.s_c (ctx.jV v) (depthOfSlot sl₂.1) (prefixOfSlot sl₂.1) (ctx.τLo ed₁) :=
    congrArg Fin.val (treeLeafNode_inj (hm₁.symm.trans hm₂))
  have hsym1 := applyRelCode_symm hle₁ colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hap₁
  have hsym2 := applyRelCode_symm hle₂ colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) hap₂
  have hdp_eq : (depthOfSlot sl₁.1, prefixOfSlot sl₁.1) = (depthOfSlot sl₂.1, prefixOfSlot sl₂.1) := by
    have h := hsym1.2.2.2.1.symm.trans ((congrArg (applyRelCode ctx.ϱ ctx.s_c (ctx.jV v) p_lo.1 (ctx.τLo ed₁)) hrc_back).trans hsym2.2.2.2.1)
    exact Option.some.inj h
  have hsl_eq : sl₁ = sl₂ := Fin.ext (by
    rw [← (colSlot_depth_prefix (sl := sl₁.1)).1, ← (colSlot_depth_prefix (sl := sl₂.1)).1]
    exact congrArg₂ colSlot (congrArg Prod.fst hdp_eq) (congrArg Prod.snd hdp_eq))
  have hrc_eq : rc₁ = rc₂ := Fin.ext (by
    rw [← hsym1.2.2.2.2, ← hsym2.2.2.2.2, hsl_eq])
  cases b₁
  · rcases hF₁ rfl with ⟨d₁, rfl, hd₁⟩; rcases hF₂ rfl with ⟨d₂, rfl, hd₂⟩
    exact congrArg HostEdgeRaw.gbEdge (Subtype.ext (hd₁.trans (by rw [hsl_eq, hrc_eq]; exact hd₂.symm)))
  · rcases hT₁ rfl with ⟨d₁, rfl, hd₁⟩; rcases hT₂ rfl with ⟨d₂, rfl, hd₂⟩
    exact congrArg HostEdgeRaw.bgEdge (Subtype.ext (hd₁.trans (by rw [hsl_eq, hrc_eq]; exact hd₂.symm)))

private lemma badTree_leaf_decode (m : Fin (treeNumNodes ctx.h_bad))
    {a₁ a₂ : Fin ctx.Δ} {rc₁ rc₂ : Fin (K_rc ctx.s_c)}
    {h1 : a₁.1 * K_rc ctx.s_c + rc₁.1 < 2 ^ ctx.h_bad}
    {h2 : a₂.1 * K_rc ctx.s_c + rc₂.1 < 2 ^ ctx.h_bad}
    (hm1 : treeLeafNode ctx.h_bad ⟨a₁.1 * K_rc ctx.s_c + rc₁.1, h1⟩ = m)
    (hm2 : treeLeafNode ctx.h_bad ⟨a₂.1 * K_rc ctx.s_c + rc₂.1, h2⟩ = m) :
    a₁ = a₂ ∧ rc₁ = rc₂ := by
  have heq : a₁.1 * K_rc ctx.s_c + rc₁.1 = a₂.1 * K_rc ctx.s_c + rc₂.1 :=
    congrArg Fin.val (treeLeafNode_inj (hm1.trans hm2.symm))
  have hkpos : 0 < K_rc ctx.s_c := lt_of_le_of_lt (Nat.zero_le _) rc₁.2
  have ha : a₁.1 = a₂.1 := by
    have hdiv := congrArg (· / K_rc ctx.s_c) heq
    rw [mul_comm _ (K_rc ctx.s_c), mul_comm _ (K_rc ctx.s_c),
      Nat.mul_add_div hkpos, Nat.mul_add_div hkpos,
      Nat.div_eq_of_lt rc₁.2, Nat.div_eq_of_lt rc₂.2, add_zero, add_zero] at hdiv
    exact hdiv
  exact ⟨Fin.ext ha, Fin.ext (by rw [ha] at heq; omega)⟩

private lemma bgGb_at_badTree_unique (v : Fin ctx.H) (sl : Fin (2 * ctx.r)) (m : Fin (treeNumNodes ctx.h_bad))
    {e₁ e₂ : ctx.HostEdge}
    (h1 : (∃ d, e₁ = .bgEdge d ∧ ctx.hostSrcSlot e₁ = (v, .badTree sl m)) ∨
          (∃ d, e₁ = .gbEdge d ∧ ctx.hostDstSlot e₁ = (v, .badTree sl m)))
    (h2 : (∃ d, e₂ = .bgEdge d ∧ ctx.hostSrcSlot e₂ = (v, .badTree sl m)) ∨
          (∃ d, e₂ = .gbEdge d ∧ ctx.hostDstSlot e₂ = (v, .badTree sl m))) :
    e₁ = e₂ := by
  have extract : ∀ e',
      ((∃ d, e' = .bgEdge d ∧ ctx.hostSrcSlot e' = (v, .badTree sl m)) ∨
       (∃ d, e' = .gbEdge d ∧ ctx.hostDstSlot e' = (v, .badTree sl m))) →
      ∃ (e : Fin ctx.E) (isDst : Bool) (aIdx : Fin ctx.Δ) (rc : Fin (K_rc ctx.s_c))
        (hlt : aIdx.1 * K_rc ctx.s_c + rc.1 < 2 ^ ctx.h_bad),
        ctx.actInc v aIdx = some (e, isDst) ∧
        treeLeafNode ctx.h_bad ⟨aIdx.1 * K_rc ctx.s_c + rc.1, hlt⟩ = m ∧
        (isDst = false → ∃ d : ctx.BgData, e' = .bgEdge d ∧ d.1 = (e, sl, rc)) ∧
        (isDst = true → ∃ d : ctx.GbData, e' = .gbEdge d ∧ d.1 = (e, sl, rc)) := by
    intro e' h
    rcases h with ⟨d, rfl, hsrc⟩ | ⟨d, rfl, hdst⟩
    · dsimp only [hostSrcSlot] at hsrc
      have hv : ctx.src d.1.1 = v := (Prod.mk.inj hsrc).1
      have hs := (Prod.mk.inj hsrc).2; injection hs with hsl hm
      exact ⟨d.1.1, false, ctx.actIdxEnd d.1.1 d.2.1 false, d.1.2.2, _,
        hv ▸ ctx.actIdxEnd_spec d.1.1 d.2.1 false, hm,
        fun _ => ⟨d, rfl, by rw [← hsl]⟩, fun h => Bool.false_ne_true h |>.elim⟩
    · dsimp only [hostDstSlot] at hdst
      have hv : ctx.dst d.1.1 = v := (Prod.mk.inj hdst).1
      have hs := (Prod.mk.inj hdst).2; injection hs with hsl hm
      exact ⟨d.1.1, true, ctx.actIdxEnd d.1.1 d.2.1 true, d.1.2.2, _,
        hv ▸ ctx.actIdxEnd_spec d.1.1 d.2.1 true, hm,
        fun h => Bool.false_ne_true h.symm |>.elim, fun _ => ⟨d, rfl, by rw [← hsl]⟩⟩
  rcases extract e₁ h1 with ⟨ed₁, b₁, a₁, rc₁, hlt₁, ha₁, hm₁, hF₁, hT₁⟩
  rcases extract e₂ h2 with ⟨ed₂, b₂, a₂, rc₂, hlt₂, ha₂, hm₂, hF₂, hT₂⟩
  have ⟨ha_eq, hrc_eq⟩ := ctx.badTree_leaf_decode m hm₁ hm₂
  subst ha_eq; subst hrc_eq
  have hpr : (ed₁, b₁) = (ed₂, b₂) := Option.some.inj (ha₁.symm.trans ha₂)
  have hed : ed₁ = ed₂ := congrArg Prod.fst hpr
  have hb : b₁ = b₂ := congrArg Prod.snd hpr
  subst hed; subst hb
  cases b₁
  · rcases hF₁ rfl with ⟨d₁, rfl, hd₁⟩; rcases hF₂ rfl with ⟨d₂, rfl, hd₂⟩
    exact congrArg HostEdgeRaw.bgEdge (Subtype.ext (hd₁.trans hd₂.symm))
  · rcases hT₁ rfl with ⟨d₁, rfl, hd₁⟩; rcases hT₂ rfl with ⟨d₂, rfl, hd₂⟩
    exact congrArg HostEdgeRaw.gbEdge (Subtype.ext (hd₁.trans hd₂.symm))

private lemma bbEdge_at_badTree_unique (v : Fin ctx.H) (sl : Fin (2 * ctx.r)) (m : Fin (treeNumNodes ctx.h_bad))
    {d₁ d₂ : ctx.BbData} {b₁ b₂ : Bool}
    (h1 : (if b₁ then ctx.hostDstSlot (.bbEdge d₁) else ctx.hostSrcSlot (.bbEdge d₁)) = (v, .badTree sl m))
    (h2 : (if b₂ then ctx.hostDstSlot (.bbEdge d₂) else ctx.hostSrcSlot (.bbEdge d₂)) = (v, .badTree sl m)) :
    d₁ = d₂ ∧ b₁ = b₂ := by
  have extract : ∀ (d : ctx.BbData) (b : Bool),
      (if b then ctx.hostDstSlot (.bbEdge d) else ctx.hostSrcSlot (.bbEdge d)) = (v, .badTree sl m) →
      ∃ (aIdx : Fin ctx.Δ) (rc : Fin (K_rc ctx.s_c))
        (hlt : aIdx.1 * K_rc ctx.s_c + rc.1 < 2 ^ ctx.h_bad),
        ctx.actInc v aIdx = some (d.1.1, b) ∧
        treeLeafNode ctx.h_bad ⟨aIdx.1 * K_rc ctx.s_c + rc.1, hlt⟩ = m ∧
        (b = false → d.1.2.1 = sl ∧ d.1.2.2 = rc) ∧
        (b = true →
          applyRelCode ctx.ϱ ctx.s_c (depthOfSlot sl.1) (prefixOfSlot sl.1) (ctx.τLo d.1.1) rc.1 =
            some (depthOfSlot d.1.2.1.1, prefixOfSlot d.1.2.1.1) ∧
          d.1.2.2.1 = relCodeOf ctx.ϱ ctx.s_c (depthOfSlot d.1.2.1.1) (depthOfSlot sl.1) (prefixOfSlot sl.1) (ctx.τLo d.1.1)) := by
    intro d b hb
    cases b
    · dsimp only [hostSrcSlot] at hb
      have hv : ctx.src d.1.1 = v := (Prod.mk.inj hb).1
      have hs := (Prod.mk.inj hb).2; injection hs with hsl hm
      exact ⟨ctx.actIdxEnd d.1.1 d.2.1 false, d.1.2.2, _,
        hv ▸ ctx.actIdxEnd_spec d.1.1 d.2.1 false, hm,
        fun _ => ⟨hsl, rfl⟩, fun h => Bool.false_ne_true h |>.elim⟩
    · dsimp only [hostDstSlot] at hb
      have hv : ctx.dst d.1.1 = v := (Prod.mk.inj hb).1
      have hs := (Prod.mk.inj hb).2; injection hs with hsl hm
      have hsym := applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec
      have hdp := depth_prefix_colSlot (ϱ := ctx.ϱ) hsym.1 hsym.2.1
      have hdp_sl : depthOfSlot sl.1 = d.2.2.2.choose.1 ∧ prefixOfSlot sl.1 = d.2.2.2.choose.2 := by
        rw [← congrArg Fin.val hsl]; exact ⟨hdp.1, hdp.2.1⟩
      refine ⟨ctx.actIdxEnd d.1.1 d.2.1 true,
        ⟨relCodeOf ctx.ϱ ctx.s_c d.2.2.2.choose.1 (depthOfSlot d.1.2.1.1) (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1), hsym.2.2.1⟩,
        _, hv ▸ ctx.actIdxEnd_spec d.1.1 d.2.1 true, hm,
        fun h => Bool.false_ne_true h.symm |>.elim, fun _ => ?_⟩
      dsimp only
      rw [hdp_sl.1, hdp_sl.2]
      exact ⟨hsym.2.2.2.1, hsym.2.2.2.2.symm⟩
  rcases extract d₁ b₁ h1 with ⟨a₁, rc₁, hlt₁, ha₁, hm₁, hF₁, hT₁⟩
  rcases extract d₂ b₂ h2 with ⟨a₂, rc₂, hlt₂, ha₂, hm₂, hF₂, hT₂⟩
  have ⟨ha_eq, hrc_eq⟩ := ctx.badTree_leaf_decode m hm₁ hm₂
  subst ha_eq; subst hrc_eq
  have hpr : (d₁.1.1, b₁) = (d₂.1.1, b₂) := Option.some.inj (ha₁.symm.trans ha₂)
  have hed : d₁.1.1 = d₂.1.1 := (Prod.mk.inj hpr).1
  have hb : b₁ = b₂ := (Prod.mk.inj hpr).2
  subst hb
  refine ⟨Subtype.ext ?_, rfl⟩
  cases b₁
  · have h1' := hF₁ rfl; have h2' := hF₂ rfl
    exact Prod.ext hed (Prod.ext (h1'.1.trans h2'.1.symm) (h1'.2.trans h2'.2.symm))
  · have h1' := hT₁ rfl; have h2' := hT₂ rfl
    rw [← hed] at h2'
    have hdp_eq : (depthOfSlot d₁.1.2.1.1, prefixOfSlot d₁.1.2.1.1) =
        (depthOfSlot d₂.1.2.1.1, prefixOfSlot d₂.1.2.1.1) :=
      Option.some.inj (h1'.1.symm.trans h2'.1)
    have hsl_eq : d₁.1.2.1 = d₂.1.2.1 := Fin.ext (by
      rw [← (colSlot_depth_prefix (sl := d₁.1.2.1.1)).1, ← (colSlot_depth_prefix (sl := d₂.1.2.1.1)).1]
      exact congrArg₂ colSlot (congrArg Prod.fst hdp_eq) (congrArg Prod.snd hdp_eq))
    have hrc_eq' : d₁.1.2.2 = d₂.1.2.2 := Fin.ext (by
      rw [h1'.2, h2'.2, hsl_eq])
    exact Prod.ext hed (Prod.ext hsl_eq hrc_eq')

private lemma host_inc_card_eq_sum (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (P : ctx.HostEdge → Bool) :
    (Finset.univ.filter fun e' : Fin ctx.E_out => P (ctx.hostEquiv.symm e') = true ∧ ctx.src_out e' = v').card +
    (Finset.univ.filter fun e' : Fin ctx.E_out => P (ctx.hostEquiv.symm e') = true ∧ ctx.dst_out e' = v').card =
    (Finset.univ.filter fun p : ctx.HostEdge × Bool =>
      P p.1 = true ∧ (if p.2 then ctx.hostDstSlot p.1 else ctx.hostSrcSlot p.1) = ctx.posEquiv.symm v').card := by
  have hcard : ∀ (Q : ctx.HostEdge → Prop) [DecidablePred Q],
      (Finset.univ.filter fun e' : Fin ctx.E_out => Q (ctx.hostEquiv.symm e')).card =
      (Finset.univ.filter fun he : ctx.HostEdge => Q he).card := by
    intro Q _
    refine Finset.card_bij (fun e' _ => ctx.hostEquiv.symm e') ?_ ?_ ?_
    · intro e' he'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢; exact he'
    · intro e₁ _ e₂ _ h; exact ctx.hostEquiv.symm.injective h
    · intro he hhe; refine ⟨ctx.hostEquiv he, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hhe ⊢
      rwa [Equiv.symm_apply_apply]
  have h1 : (Finset.univ.filter fun e' : Fin ctx.E_out => P (ctx.hostEquiv.symm e') = true ∧ ctx.src_out e' = v').card =
      (Finset.univ.filter fun he : ctx.HostEdge => P he = true ∧ ctx.hostSrcSlot he = ctx.posEquiv.symm v').card := by
    refine Finset.card_bij (fun e' _ => ctx.hostEquiv.symm e') ?_ ?_ ?_
    · intro e' he'
      have h := (Finset.mem_filter.mp he').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, (Equiv.eq_symm_apply _).mpr h.2⟩
    · intro e₁ _ e₂ _ h; exact ctx.hostEquiv.symm.injective h
    · intro he hhe
      have h := (Finset.mem_filter.mp hhe).2
      refine ⟨ctx.hostEquiv he, ?_, Equiv.symm_apply_apply _ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; exact h.1,
        by dsimp only [src_out, hostSrc]; rw [Equiv.symm_apply_apply]; exact (Equiv.eq_symm_apply _).mp h.2⟩
  have h2 : (Finset.univ.filter fun e' : Fin ctx.E_out => P (ctx.hostEquiv.symm e') = true ∧ ctx.dst_out e' = v').card =
      (Finset.univ.filter fun he : ctx.HostEdge => P he = true ∧ ctx.hostDstSlot he = ctx.posEquiv.symm v').card := by
    refine Finset.card_bij (fun e' _ => ctx.hostEquiv.symm e') ?_ ?_ ?_
    · intro e' he'
      have h := (Finset.mem_filter.mp he').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, (Equiv.eq_symm_apply _).mpr h.2⟩
    · intro e₁ _ e₂ _ h; exact ctx.hostEquiv.symm.injective h
    · intro he hhe
      have h := (Finset.mem_filter.mp hhe).2
      refine ⟨ctx.hostEquiv he, ?_, Equiv.symm_apply_apply _ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; exact h.1,
        by dsimp only [dst_out, hostDst]; rw [Equiv.symm_apply_apply]; exact (Equiv.eq_symm_apply _).mp h.2⟩
  rw [h1, h2]
  set S1 := Finset.univ.filter fun he : ctx.HostEdge => P he = true ∧ ctx.hostSrcSlot he = ctx.posEquiv.symm v'
  set S2 := Finset.univ.filter fun he : ctx.HostEdge => P he = true ∧ ctx.hostDstSlot he = ctx.posEquiv.symm v'
  have hdisj : Disjoint (S1.image fun he => (he, false)) (S2.image fun he => (he, true)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rw [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩; exact Bool.false_ne_true (congrArg Prod.snd h).symm
  rw [← Finset.card_image_of_injective S1 (f := fun he => (he, false)) (fun a b h => (Prod.mk.inj h).1),
      ← Finset.card_image_of_injective S2 (f := fun he => (he, true)) (fun a b h => (Prod.mk.inj h).1),
      ← Finset.card_union_of_disjoint hdisj]
  congr 1; ext ⟨he, b⟩
  cases b <;> simp [S1, S2]

private lemma rotVert_act_deg_le_three (v : Fin ctx.H) (p_lo : Fin ctx.r) (rv : Fin ctx.ℛ.numVerts) :
    (Finset.univ.filter fun p : ctx.HostEdge × Bool =>
      (!ctx.isFrozen_out (ctx.hostSrc p.1) && !ctx.isFrozen_out (ctx.hostDst p.1)) = true ∧
      (if p.2 then ctx.hostDstSlot p.1 else ctx.hostSrcSlot p.1) = (v, .rotVert p_lo rv)).card ≤ 3 := by
  set S := Finset.univ.filter fun p : ctx.HostEdge × Bool =>
    (!ctx.isFrozen_out (ctx.hostSrc p.1) && !ctx.isFrozen_out (ctx.hostDst p.1)) = true ∧
    (if p.2 then ctx.hostDstSlot p.1 else ctx.hostSrcSlot p.1) = (v, .rotVert p_lo rv)
  have hport : ∀ p ∈ S, ∃ pt : Fin (ctx.ℛ.deg rv),
      match p.1 with
      | .inRowAtt _ _ a lane => p.2 = true ∧
          ctx.ℛ.wire rv pt = Sum.inr (finProdFinEquiv (a, ⟨ctx.y + lane.1, by have hln : lane.1 < w0Of ctx.a ctx.Δ := lane.2; dsimp only [y, w₀]; omega⟩))
      | .outRowAtt _ _ j lane => p.2 = false ∧
          ctx.ℛ.wire rv pt = Sum.inr (finProdFinEquiv (j, ⟨ctx.y + ctx.w₀ + lane.1, by have hln : lane.1 < w0Of ctx.a ctx.Δ := lane.2; dsimp only [y, w₀]; omega⟩))
      | .rotInt _ _ ie => ctx.ℛ.wire rv pt = Sum.inl ie.1
      | _ => False := by
    intro ⟨he, b⟩ hp
    rw [Finset.mem_filter] at hp
    have hend := hp.2.2
    cases he with
    | inRowAtt v' p' a lane =>
      cases b
      · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
      · dsimp only [hostDstSlot] at hend
        have huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.1
        have hrv : (inPayPort ctx.ℛ huniq a lane).1 = rv := by
          have := (Prod.mk.inj hend).2; injection this
        refine ⟨Fin.cast (congrArg ctx.ℛ.deg hrv) (inPayPort ctx.ℛ huniq a lane).2, rfl, ?_⟩
        have hspec := (huniq a lane).choose_spec.1
        dsimp only at hspec
        generalize_proofs _ hlt at hspec ⊢
        have hcast : ∀ (v₁ v₂ : Fin ctx.ℛ.numVerts) (heq : v₁ = v₂) (pt : Fin (ctx.ℛ.deg v₁)),
            ctx.ℛ.wire v₂ (Fin.cast (congrArg ctx.ℛ.deg heq) pt) = ctx.ℛ.wire v₁ pt := by
          rintro _ _ rfl _; rfl
        rw [hcast _ _ hrv]; exact hspec
    | outRowAtt v' p' j lane =>
      cases b
      · dsimp only [hostSrcSlot] at hend
        have huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.2
        have hrv : (outPayPort ctx.ℛ huniq j lane).1 = rv := by
          have := (Prod.mk.inj hend).2; injection this
        refine ⟨Fin.cast (congrArg ctx.ℛ.deg hrv) (outPayPort ctx.ℛ huniq j lane).2, rfl, ?_⟩
        have hspec := (huniq j lane).choose_spec.1
        dsimp only at hspec
        have hcast : ∀ (v₁ v₂ : Fin ctx.ℛ.numVerts) (heq : v₁ = v₂) (pt : Fin (ctx.ℛ.deg v₁)),
            ctx.ℛ.wire v₂ (Fin.cast (congrArg ctx.ℛ.deg heq) pt) = ctx.ℛ.wire v₁ pt := by
          rintro _ _ rfl _; rfl
        rw [hcast _ _ hrv]; exact hspec
      · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
    | rotInt v' p' ie =>
      have hout := rotInt_outer_endpoints ctx.ℛ ctx.hℛ_touch ie.1 ie.2
      cases b
      · dsimp only [hostSrcSlot] at hend
        have hrv : rotIntV1 ctx.ℛ ctx.hℛ_touch ie.1 = rv := by
          have := (Prod.mk.inj hend).2; injection this
        rcases hout.2.1.exists with ⟨pt, hpt⟩
        refine ⟨Fin.cast (congrArg ctx.ℛ.deg hrv) pt, ?_⟩
        have hcast : ∀ (v₁ v₂ : Fin ctx.ℛ.numVerts) (heq : v₁ = v₂) (pt : Fin (ctx.ℛ.deg v₁)),
            ctx.ℛ.wire v₂ (Fin.cast (congrArg ctx.ℛ.deg heq) pt) = ctx.ℛ.wire v₁ pt := by
          rintro _ _ rfl _; rfl
        rw [hcast _ _ hrv]; exact hpt
      · dsimp only [hostDstSlot] at hend
        have hrv : rotIntV2 ctx.ℛ ctx.hℛ_touch ie.1 = rv := by
          have := (Prod.mk.inj hend).2; injection this
        rcases hout.2.2.1.exists with ⟨pt, hpt⟩
        refine ⟨Fin.cast (congrArg ctx.ℛ.deg hrv) pt, ?_⟩
        have hcast : ∀ (v₁ v₂ : Fin ctx.ℛ.numVerts) (heq : v₁ = v₂) (pt : Fin (ctx.ℛ.deg v₁)),
            ctx.ℛ.wire v₂ (Fin.cast (congrArg ctx.ℛ.deg heq) pt) = ctx.ℛ.wire v₁ pt := by
          rintro _ _ rfl _; rfl
        rw [hcast _ _ hrv]; exact hpt
    | tethEdge d =>
      exact False.elim ((ctx.isActEdge_out_iff _).mp hp.2.1 d rfl)
    | inRowRoot _ _ _ | inRowTree _ _ _ _ | outRowTree _ _ _ _ | outRowRoot _ _ _
    | contUpAtt _ | contUpTree _ _ _ _ | contBridge _ _ _ | contLoTree _ _ _ _
    | badTreeRoot _ _ | badTreeEdge _ _ _ | ggEdge _ | bgEdge _ | gbEdge _ | bbEdge _ =>
      cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2)
  have hle : S.attach.card ≤ (Finset.univ : Finset (Fin (ctx.ℛ.deg rv))).card := by
    refine Finset.card_le_card_of_injOn (fun p => (hport p.1 p.2).choose) (fun _ _ => Finset.mem_univ _) ?_
    intro ⟨⟨he₁, b₁⟩, hp₁⟩ hmem₁ ⟨⟨he₂, b₂⟩, hp₂⟩ hmem₂ hpt
    clear hmem₁ hmem₂
    have hsp₁ := (hport (he₁, b₁) hp₁).choose_spec
    have hsp₂ := (hport (he₂, b₂) hp₂).choose_spec
    have hw_eq : ctx.ℛ.wire rv (hport (he₁, b₁) hp₁).choose = ctx.ℛ.wire rv (hport (he₂, b₂) hp₂).choose :=
      congrArg (ctx.ℛ.wire rv) hpt
    have hend₁ := (Finset.mem_filter.mp hp₁).2.2
    have hend₂ := (Finset.mem_filter.mp hp₂).2.2
    apply Subtype.ext
    cases he₁ <;> try exact False.elim hsp₁
    · rename_i v₁ p₁ a₁ lane₁
      cases he₂ <;> try exact False.elim hsp₂
      · rename_i v₂ p₂ a₂ lane₂
        rcases hsp₁ with ⟨rfl, hw₁⟩; rcases hsp₂ with ⟨rfl, hw₂⟩
        rw [hw₁, hw₂] at hw_eq
        have hpr := finProdFinEquiv.injective (Sum.inr.inj hw_eq)
        have ha : a₁ = a₂ := congrArg Prod.fst hpr
        have hln : lane₁ = lane₂ := Fin.ext (by have := congrArg (fun x : Fin _ => x.1) (congrArg Prod.snd hpr); dsimp only at this; omega)
        dsimp only [hostDstSlot] at hend₁ hend₂
        have hv : v₁ = v₂ := Subtype.ext ((Prod.mk.inj hend₁).1.trans (Prod.mk.inj hend₂).1.symm)
        have hp : p₁ = p₂ := by
          have hs₁ := (Prod.mk.inj hend₁).2; have hs₂ := (Prod.mk.inj hend₂).2
          injection hs₁ with hp₁' _; injection hs₂ with hp₂' _; exact hp₁'.trans hp₂'.symm
        subst hv; subst hp; subst ha; subst hln; rfl
      · rcases hsp₁ with ⟨_, hw₁⟩; rw [hw₁, hsp₂] at hw_eq; cases hw_eq
      · rcases hsp₁ with ⟨_, hw₁⟩; rcases hsp₂ with ⟨_, hw₂⟩
        rw [hw₁, hw₂] at hw_eq
        have hpr := congrArg (fun x : Fin _ => x.1) (congrArg Prod.snd (finProdFinEquiv.injective (Sum.inr.inj hw_eq)))
        dsimp only [y, w₀] at hpr; have := lane₁.2; omega
    · rename_i v₁ p₁ ie₁
      cases he₂ <;> try exact False.elim hsp₂
      · rcases hsp₂ with ⟨_, hw₂⟩; rw [hsp₁, hw₂] at hw_eq; cases hw_eq
      · rename_i v₂ p₂ ie₂
        rw [hsp₁, hsp₂] at hw_eq
        have hie : ie₁ = ie₂ := Subtype.ext (Sum.inl.inj hw_eq)
        subst hie
        have hb : b₁ = b₂ := by
          cases b₁ <;> cases b₂ <;> try rfl
          · dsimp only [hostSrcSlot, hostDstSlot] at hend₁ hend₂
            have hs₁ := (Prod.mk.inj hend₁).2; have hs₂ := (Prod.mk.inj hend₂).2
            injection hs₁ with _ hv₁; injection hs₂ with _ hv₂
            have hlt := (rotInt_outer_endpoints ctx.ℛ ctx.hℛ_touch ie₁.1 ie₁.2).1
            exact False.elim (ne_of_lt hlt (hv₁.trans hv₂.symm))
          · dsimp only [hostSrcSlot, hostDstSlot] at hend₁ hend₂
            have hs₁ := (Prod.mk.inj hend₁).2; have hs₂ := (Prod.mk.inj hend₂).2
            injection hs₁ with _ hv₁; injection hs₂ with _ hv₂
            have hlt := (rotInt_outer_endpoints ctx.ℛ ctx.hℛ_touch ie₁.1 ie₁.2).1
            exact False.elim (ne_of_lt hlt (hv₂.trans hv₁.symm))
        subst hb
        have hv : v₁ = v₂ := by
          cases b₁
          · dsimp only [hostSrcSlot] at hend₁ hend₂; exact Subtype.ext ((Prod.mk.inj hend₁).1.trans (Prod.mk.inj hend₂).1.symm)
          · dsimp only [hostDstSlot] at hend₁ hend₂; exact Subtype.ext ((Prod.mk.inj hend₁).1.trans (Prod.mk.inj hend₂).1.symm)
        have hp : p₁ = p₂ := by
          cases b₁
          · dsimp only [hostSrcSlot] at hend₁ hend₂
            have hs₁ := (Prod.mk.inj hend₁).2; have hs₂ := (Prod.mk.inj hend₂).2
            injection hs₁ with hp₁' _; injection hs₂ with hp₂' _; exact hp₁'.trans hp₂'.symm
          · dsimp only [hostDstSlot] at hend₁ hend₂
            have hs₁ := (Prod.mk.inj hend₁).2; have hs₂ := (Prod.mk.inj hend₂).2
            injection hs₁ with hp₁' _; injection hs₂ with hp₂' _; exact hp₁'.trans hp₂'.symm
        subst hv; subst hp; rfl
      · rcases hsp₂ with ⟨_, hw₂⟩; rw [hsp₁, hw₂] at hw_eq; cases hw_eq
    · rename_i v₁ p₁ j₁ lane₁
      cases he₂ <;> try exact False.elim hsp₂
      · rename_i _ _ _ lane₂
        rcases hsp₁ with ⟨_, hw₁⟩; rcases hsp₂ with ⟨_, hw₂⟩
        rw [hw₁, hw₂] at hw_eq
        have hpr := congrArg (fun x : Fin _ => x.1) (congrArg Prod.snd (finProdFinEquiv.injective (Sum.inr.inj hw_eq)))
        dsimp only [y, w₀] at hpr; have := lane₂.2; omega
      · rcases hsp₁ with ⟨_, hw₁⟩; rw [hw₁, hsp₂] at hw_eq; cases hw_eq
      · rename_i v₂ p₂ j₂ lane₂
        rcases hsp₁ with ⟨rfl, hw₁⟩; rcases hsp₂ with ⟨rfl, hw₂⟩
        rw [hw₁, hw₂] at hw_eq
        have hpr := finProdFinEquiv.injective (Sum.inr.inj hw_eq)
        have hj : j₁ = j₂ := congrArg Prod.fst hpr
        have hln : lane₁ = lane₂ := Fin.ext (by have := congrArg (fun x : Fin _ => x.1) (congrArg Prod.snd hpr); dsimp only at this; omega)
        dsimp only [hostSrcSlot] at hend₁ hend₂
        have hv : v₁ = v₂ := Subtype.ext ((Prod.mk.inj hend₁).1.trans (Prod.mk.inj hend₂).1.symm)
        have hp : p₁ = p₂ := by
          have hs₁ := (Prod.mk.inj hend₁).2; have hs₂ := (Prod.mk.inj hend₂).2
          injection hs₁ with hp₁' _; injection hs₂ with hp₂' _; exact hp₁'.trans hp₂'.symm
        subst hv; subst hp; subst hj; subst hln; rfl
  rw [Finset.card_attach, Finset.card_univ, Fintype.card_fin] at hle
  exact le_trans hle (ctx.hℛ_triv rv)

/-- Generic degree `≤ 3` bound for a binary-tree node of height `h ≥ 1`:
at most `tree_node_degree` tree-edges, plus `≤ 1` root-edge (if `m = 0`),
plus `≤ 2` leaf-edges (if `treeNumInt h ≤ m`, split into two subsingleton classes). -/
private lemma tree_slot_deg_le_three {α : Type} [DecidableEq α] {h : ℕ} (hh : 1 ≤ h)
    (m : Fin (treeNumNodes h)) (S : Finset α)
    (fTree : α → Option ((Fin (treeNumInt h) × Bool) × Bool))
    (isRoot isLeaf1 isLeaf2 : α → Prop) [DecidablePred isRoot] [DecidablePred isLeaf1] [DecidablePred isLeaf2]
    (hcover : ∀ x ∈ S, (∃ tb, fTree x = some tb ∧
        (if tb.2 then treeEdgeDst h tb.1 else treeEdgeSrc h tb.1) = m) ∨
      (isRoot x ∧ m.1 = 0) ∨ (isLeaf1 x ∧ treeNumInt h ≤ m.1) ∨ (isLeaf2 x ∧ treeNumInt h ≤ m.1))
    (hfTree_inj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ tb, fTree x₁ = some tb → fTree x₂ = some tb → x₁ = x₂)
    (hRoot_uniq : ∀ x₁ ∈ S, ∀ x₂ ∈ S, isRoot x₁ → isRoot x₂ → x₁ = x₂)
    (hLeaf1_uniq : ∀ x₁ ∈ S, ∀ x₂ ∈ S, isLeaf1 x₁ → isLeaf1 x₂ → x₁ = x₂)
    (hLeaf2_uniq : ∀ x₁ ∈ S, ∀ x₂ ∈ S, isLeaf2 x₁ → isLeaf2 x₂ → x₁ = x₂) :
    S.card ≤ 3 := by
  set S_src := S.filter fun x => ∃ e, fTree x = some (e, false) ∧ treeEdgeSrc h e = m
  set S_dst := S.filter fun x => ∃ e, fTree x = some (e, true) ∧ treeEdgeDst h e = m
  set S_root := S.filter fun x => isRoot x ∧ m.1 = 0
  set S_l1 := S.filter fun x => isLeaf1 x ∧ treeNumInt h ≤ m.1
  set S_l2 := S.filter fun x => isLeaf2 x ∧ treeNumInt h ≤ m.1
  have hsub : S ⊆ ((S_src ∪ S_dst) ∪ (S_root ∪ (S_l1 ∪ S_l2))) := by
    intro x hx
    rcases hcover x hx with ⟨⟨e, b⟩, hf, hm⟩ | hr | hl1 | hl2
    · cases b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, e, hf, hm⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, e, hf, hm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hr⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hl1⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hl2⟩)))
  have hc_src : S_src.card ≤ (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeSrc h e = m).card := by
    have : S_src.attach.card ≤ (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeSrc h e = m).card := by
      refine Finset.card_le_card_of_injOn (fun x => (Finset.mem_filter.mp x.2).2.choose) ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2.choose_spec.2⟩
      · intro x₁ _ x₂ _ heq
        have hs₁ := (Finset.mem_filter.mp x₁.2).2.choose_spec.1
        have hs₂ := (Finset.mem_filter.mp x₂.2).2.choose_spec.1
        have hs₁' : fTree x₁.1 = some ((Finset.mem_filter.mp x₂.2).2.choose, false) :=
          hs₁.trans (congrArg (fun e => some (e, false)) heq)
        exact Subtype.ext (hfTree_inj x₁.1 (Finset.mem_filter.mp x₁.2).1 x₂.1 (Finset.mem_filter.mp x₂.2).1 _ hs₁' hs₂)
    simpa [Finset.card_attach] using this
  have hc_dst : S_dst.card ≤ (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeDst h e = m).card := by
    have : S_dst.attach.card ≤ (Finset.univ.filter fun e : Fin (treeNumInt h) × Bool => treeEdgeDst h e = m).card := by
      refine Finset.card_le_card_of_injOn (fun x => (Finset.mem_filter.mp x.2).2.choose) ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2.choose_spec.2⟩
      · intro x₁ _ x₂ _ heq
        have hs₁ := (Finset.mem_filter.mp x₁.2).2.choose_spec.1
        have hs₂ := (Finset.mem_filter.mp x₂.2).2.choose_spec.1
        have hs₁' : fTree x₁.1 = some ((Finset.mem_filter.mp x₂.2).2.choose, true) :=
          hs₁.trans (congrArg (fun e => some (e, true)) heq)
        exact Subtype.ext (hfTree_inj x₁.1 (Finset.mem_filter.mp x₁.2).1 x₂.1 (Finset.mem_filter.mp x₂.2).1 _ hs₁' hs₂)
    simpa [Finset.card_attach] using this
  have hc_root : S_root.card ≤ if m.1 = 0 then 1 else 0 := by
    split_ifs with hm0
    · exact Finset.card_le_one.mpr fun a ha b hb =>
        hRoot_uniq a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
          (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
    · have : S_root = ∅ := by ext x; simp [S_root, hm0]
      rw [this]; simp
  have hc_l1 : S_l1.card ≤ if treeNumInt h ≤ m.1 then 1 else 0 := by
    split_ifs with hml
    · exact Finset.card_le_one.mpr fun a ha b hb =>
        hLeaf1_uniq a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
          (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
    · have : S_l1 = ∅ := by ext x; simp [S_l1, hml]
      rw [this]; simp
  have hc_l2 : S_l2.card ≤ if treeNumInt h ≤ m.1 then 1 else 0 := by
    split_ifs with hml
    · exact Finset.card_le_one.mpr fun a ha b hb =>
        hLeaf2_uniq a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
          (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
    · have : S_l2 = ∅ := by ext x; simp [S_l2, hml]
      rw [this]; simp
  have htree := tree_node_degree h m
  have hni_pos : 1 ≤ treeNumInt h := by
    dsimp only [treeNumInt]
    have h2 : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    omega
  have hcard : S.card ≤ S_src.card + S_dst.card + S_root.card + S_l1.card + S_l2.card := by
    calc S.card ≤ ((S_src ∪ S_dst) ∪ (S_root ∪ (S_l1 ∪ S_l2))).card := Finset.card_le_card hsub
      _ ≤ (S_src ∪ S_dst).card + (S_root ∪ (S_l1 ∪ S_l2)).card := Finset.card_union_le _ _
      _ ≤ (S_src.card + S_dst.card) + (S_root.card + (S_l1 ∪ S_l2).card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ (S_src.card + S_dst.card) + (S_root.card + (S_l1.card + S_l2.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = S_src.card + S_dst.card + S_root.card + S_l1.card + S_l2.card := by omega
  split_ifs at htree hc_root hc_l1 hc_l2 <;> omega

private lemma host_act_deg_le_three_at (v : Fin ctx.H) (ls : ctx.LSlot) :
    (Finset.univ.filter fun p : ctx.HostEdge × Bool =>
      (!ctx.isFrozen_out (ctx.hostSrc p.1) && !ctx.isFrozen_out (ctx.hostDst p.1)) = true ∧
      (if p.2 then ctx.hostDstSlot p.1 else ctx.hostSrcSlot p.1) = (v, ls)).card ≤ 3 := by
  set S := Finset.univ.filter fun p : ctx.HostEdge × Bool =>
    (!ctx.isFrozen_out (ctx.hostSrc p.1) && !ctx.isFrozen_out (ctx.hostDst p.1)) = true ∧
    (if p.2 then ctx.hostDstSlot p.1 else ctx.hostSrcSlot p.1) = (v, ls)
  cases ls with
  | colSlot sl =>
    have h1 : S.card ≤ 1 := Finset.card_le_one.mpr fun ⟨he₁, b₁⟩ h₁ ⟨he₂, b₂⟩ h₂ => by
      have hp₁ := Finset.mem_filter.mp h₁; have hp₂ := Finset.mem_filter.mp h₂
      have hm : ∀ (he : ctx.HostEdge) (b : Bool),
          (!ctx.isFrozen_out (ctx.hostSrc he) && !ctx.isFrozen_out (ctx.hostDst he)) = true →
          (if b then ctx.hostDstSlot he else ctx.hostSrcSlot he) = (v, .colSlot sl) →
          ∃ hv : ctx.isFrozen v = false, he = .badTreeRoot ⟨v, hv⟩ sl ∧ b = false := by
        intro he b hact hend
        cases he <;> first
          | exact False.elim ((ctx.isActEdge_out_iff _).mp hact _ rfl)
          | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2); done)
          | skip
        rename_i v' sl'
        cases b
        · dsimp only [hostSrcSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hsl : sl' = sl := by have := (Prod.mk.inj hend).2; injection this
          subst hv; subst hsl; exact ⟨v'.2, rfl, rfl⟩
        · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
      rcases hm he₁ b₁ hp₁.2.1 hp₁.2.2 with ⟨hv, rfl, rfl⟩
      rcases hm he₂ b₂ hp₂.2.1 hp₂.2.2 with ⟨_, rfl, rfl⟩
      rfl
    omega
  | zeroAct i' =>
    have h0 : S = ∅ := by
      ext ⟨he, b⟩; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hact, hend⟩
      cases he <;> first
        | exact (ctx.isActEdge_out_iff _).mp hact _ rfl
        | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2))
    rw [h0]; simp
  | inTerm p_lo a =>
    have h1 : S.card ≤ 1 := Finset.card_le_one.mpr fun ⟨he₁, b₁⟩ h₁ ⟨he₂, b₂⟩ h₂ => by
      have hp₁ := Finset.mem_filter.mp h₁; have hp₂ := Finset.mem_filter.mp h₂
      have hm : ∀ (he : ctx.HostEdge) (b : Bool),
          (!ctx.isFrozen_out (ctx.hostSrc he) && !ctx.isFrozen_out (ctx.hostDst he)) = true →
          (if b then ctx.hostDstSlot he else ctx.hostSrcSlot he) = (v, .inTerm p_lo a) →
          ∃ hv : ctx.isFrozen v = false, he = .inRowRoot ⟨v, hv⟩ p_lo a ∧ b = false := by
        intro he b hact hend
        cases he <;> first
          | exact False.elim ((ctx.isActEdge_out_iff _).mp hact _ rfl)
          | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2); done)
          | skip
        rename_i v' p' a'
        cases b
        · dsimp only [hostSrcSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hp' ha'
          subst hv; subst hp'; subst ha'; exact ⟨v'.2, rfl, rfl⟩
        · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
      rcases hm he₁ b₁ hp₁.2.1 hp₁.2.2 with ⟨hv, rfl, rfl⟩
      rcases hm he₂ b₂ hp₂.2.1 hp₂.2.2 with ⟨_, rfl, rfl⟩
      rfl
    omega
  | outTerm p_lo j =>
    set S_rr := S.filter fun p => ∃ hv, p = (.outRowRoot ⟨v, hv⟩ p_lo j, true)
    set S_cu := S.filter fun p => ∃ d, p = (.contUpAtt d, false)
    set S_gg := S.filter fun p => ∃ d, p.1 = .ggEdge d
    have hsub : S ⊆ S_rr ∪ (S_cu ∪ S_gg) := by
      intro ⟨he, b⟩ hp
      have hact := (Finset.mem_filter.mp hp).2.1
      have hend := (Finset.mem_filter.mp hp).2.2
      cases he <;> first
        | exact False.elim ((ctx.isActEdge_out_iff _).mp hact _ rfl)
        | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2); done)
        | skip
      · rename_i v' p' j'
        cases b
        · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
        · dsimp only [hostDstSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hp' hj'
          subst hv; subst hp'; subst hj'
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, v'.2, rfl⟩)
      · rename_i d
        cases b
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, d, rfl⟩))
        · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
      · rename_i d
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, d, rfl⟩))
    have h1 : S_rr.card ≤ 1 := Finset.card_le_one.mpr fun _ ha _ hb => by
      rcases (Finset.mem_filter.mp ha).2 with ⟨_, rfl⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨_, rfl⟩; rfl
    have h2 : S_cu.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      rcases (Finset.mem_filter.mp ha).2 with ⟨d₁, rfl⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨d₂, rfl⟩
      have he₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
      have he₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.2
      exact Prod.ext (congrArg HostEdgeRaw.contUpAtt (ctx.contUpAtt_unique_at_outTerm v p_lo j he₁ he₂)) rfl
    have h3 : S_gg.card ≤ 1 := Finset.card_le_one.mpr fun ⟨e₁, b₁⟩ ha ⟨e₂, b₂⟩ hb => by
      rcases (Finset.mem_filter.mp ha).2 with ⟨d₁, rfl⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨d₂, rfl⟩
      have he₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
      have he₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.2
      have hu := ctx.ggEdge_incident_unique v p_lo j he₁ he₂
      exact Prod.ext (congrArg HostEdgeRaw.ggEdge hu.1) hu.2
    have hle := le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  | rotVert p_lo rv => exact ctx.rotVert_act_deg_le_three v p_lo rv
  | inRowT p_lo a m =>
    refine tree_slot_deg_le_three (h := ctx.h_row) (le_max_left 1 _) m S
      (fun p => match p.1 with | .inRowTree _ _ _ e => some (e, p.2) | _ => none)
      (fun p => ∃ hv, p = (.inRowRoot ⟨v, hv⟩ p_lo a, true))
      (fun p => ∃ (hv : ctx.isFrozen v = false) (lane : Fin ctx.w₀), p = (.inRowAtt ⟨v, hv⟩ p_lo a lane, false))
      (fun _ => False) ?_ ?_ ?_ ?_ (fun _ _ _ _ h => h.elim)
    · intro ⟨he, b⟩ hp
      have hact := (Finset.mem_filter.mp hp).2.1; have hend := (Finset.mem_filter.mp hp).2.2
      cases he <;> first
        | exact False.elim ((ctx.isActEdge_out_iff _).mp hact _ rfl)
        | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2); done)
        | skip
      · rename_i v' p' a'
        cases b
        · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
        · dsimp only [hostDstSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hp' ha' hm0
          subst hv; subst hp'; subst ha'
          exact Or.inr (Or.inl ⟨⟨v'.2, rfl⟩, (congrArg Fin.val hm0).symm⟩)
      · rename_i _ _ _ e
        exact Or.inl ⟨(e, b), rfl, by
          cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; have hs := (Prod.mk.inj hend).2; injection hs)⟩
      · rename_i v' p' a' lane
        cases b
        · dsimp only [hostSrcSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hp' ha' hml
          subst hv; subst hp'; subst ha'
          exact Or.inr (Or.inr (Or.inl ⟨⟨v'.2, lane, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
        · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
    · intro ⟨he₁, b₁⟩ h₁ ⟨he₂, b₂⟩ h₂ tb hf₁ hf₂
      cases he₁ <;> try (cases hf₁; done)
      rename_i v₁ p₁ a₁ e₁
      cases he₂ <;> try (cases hf₂; done)
      rename_i v₂ p₂ a₂ e₂
      have htb : (e₁, b₁) = (e₂, b₂) := Option.some.inj (hf₁.trans hf₂.symm)
      have he_eq : e₁ = e₂ := congrArg Prod.fst htb; have hb_eq : b₁ = b₂ := congrArg Prod.snd htb
      subst he_eq; subst hb_eq
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      cases b₁ <;> {
        dsimp only [hostSrcSlot, hostDstSlot] at hd₁ hd₂
        have hv : v₁ = v₂ := Subtype.ext ((Prod.mk.inj hd₁).1.trans (Prod.mk.inj hd₂).1.symm)
        have hs₁ := (Prod.mk.inj hd₁).2; have hs₂ := (Prod.mk.inj hd₂).2
        injection hs₁ with hp₁ ha₁ _; injection hs₂ with hp₂ ha₂ _
        have hp : p₁ = p₂ := hp₁.trans hp₂.symm; have ha : a₁ = a₂ := ha₁.trans ha₂.symm
        subst hv; subst hp; subst ha; rfl }
    · intro _ _ _ _ h₁ h₂; rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
    · intro _ h₁ _ h₂ hr₁ hr₂
      rcases hr₁ with ⟨hv, l₁, rfl⟩; rcases hr₂ with ⟨_, l₂, rfl⟩
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      dsimp only [hostSrcSlot] at hd₁ hd₂
      have hs₁ := (Prod.mk.inj hd₁).2; have hs₂ := (Prod.mk.inj hd₂).2
      injection hs₁ with _ _ hm₁; injection hs₂ with _ _ hm₂
      have hl := congrArg Fin.val (treeLeafNode_inj (hm₁.trans hm₂.symm))
      exact congrArg (fun l : Fin ctx.w₀ => ((.inRowAtt ⟨v, hv⟩ p_lo a l : ctx.HostEdge), false)) (Fin.ext hl)
  | outRowT p_lo j m =>
    refine tree_slot_deg_le_three (h := ctx.h_row) (le_max_left 1 _) m S
      (fun p => match p.1 with | .outRowTree _ _ _ e => some (e, p.2) | _ => none)
      (fun p => ∃ hv, p = (.outRowRoot ⟨v, hv⟩ p_lo j, false))
      (fun p => ∃ (hv : ctx.isFrozen v = false) (lane : Fin ctx.w₀), p = (.outRowAtt ⟨v, hv⟩ p_lo j lane, true))
      (fun _ => False) ?_ ?_ ?_ ?_ (fun _ _ _ _ h => h.elim)
    · intro ⟨he, b⟩ hp
      have hact := (Finset.mem_filter.mp hp).2.1; have hend := (Finset.mem_filter.mp hp).2.2
      cases he <;> first
        | exact False.elim ((ctx.isActEdge_out_iff _).mp hact _ rfl)
        | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2); done)
        | skip
      · rename_i v' p' j' lane
        cases b
        · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
        · dsimp only [hostDstSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hp' hj' hml
          subst hv; subst hp'; subst hj'
          exact Or.inr (Or.inr (Or.inl ⟨⟨v'.2, lane, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
      · rename_i _ _ _ e
        exact Or.inl ⟨(e, b), rfl, by
          cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; have hs := (Prod.mk.inj hend).2; injection hs)⟩
      · rename_i v' p' j'
        cases b
        · dsimp only [hostSrcSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hp' hj' hm0
          subst hv; subst hp'; subst hj'
          exact Or.inr (Or.inl ⟨⟨v'.2, rfl⟩, (congrArg Fin.val hm0).symm⟩)
        · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
    · intro ⟨he₁, b₁⟩ h₁ ⟨he₂, b₂⟩ h₂ tb hf₁ hf₂
      cases he₁ <;> try (cases hf₁; done)
      rename_i v₁ p₁ j₁ e₁
      cases he₂ <;> try (cases hf₂; done)
      rename_i v₂ p₂ j₂ e₂
      have htb : (e₁, b₁) = (e₂, b₂) := Option.some.inj (hf₁.trans hf₂.symm)
      have he_eq : e₁ = e₂ := congrArg Prod.fst htb; have hb_eq : b₁ = b₂ := congrArg Prod.snd htb
      subst he_eq; subst hb_eq
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      cases b₁ <;> {
        dsimp only [hostSrcSlot, hostDstSlot] at hd₁ hd₂
        have hv : v₁ = v₂ := Subtype.ext ((Prod.mk.inj hd₁).1.trans (Prod.mk.inj hd₂).1.symm)
        have hs₁ := (Prod.mk.inj hd₁).2; have hs₂ := (Prod.mk.inj hd₂).2
        injection hs₁ with hp₁ hj₁ _; injection hs₂ with hp₂ hj₂ _
        have hp : p₁ = p₂ := hp₁.trans hp₂.symm; have hj : j₁ = j₂ := hj₁.trans hj₂.symm
        subst hv; subst hp; subst hj; rfl }
    · intro _ _ _ _ h₁ h₂; rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
    · intro _ h₁ _ h₂ hr₁ hr₂
      rcases hr₁ with ⟨hv, l₁, rfl⟩; rcases hr₂ with ⟨_, l₂, rfl⟩
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      dsimp only [hostDstSlot] at hd₁ hd₂
      have hs₁ := (Prod.mk.inj hd₁).2; have hs₂ := (Prod.mk.inj hd₂).2
      injection hs₁ with _ _ hm₁; injection hs₂ with _ _ hm₂
      have hl := congrArg Fin.val (treeLeafNode_inj (hm₁.trans hm₂.symm))
      exact congrArg (fun l : Fin ctx.w₀ => ((.outRowAtt ⟨v, hv⟩ p_lo j l : ctx.HostEdge), true)) (Fin.ext hl)
  | contUpT p_lo cIdx m =>
    refine tree_slot_deg_le_three (h := ctx.y) ctx.hy1 m S
      (fun p => match p.1 with | .contUpTree _ _ _ e => some (e, p.2) | _ => none)
      (fun p => ∃ hv, p = (.contBridge ⟨v, hv⟩ p_lo cIdx, false))
      (fun p => ∃ d, p = (.contUpAtt d, true))
      (fun _ => False) ?_ ?_ ?_ ?_ (fun _ _ _ _ h => h.elim)
    · intro ⟨he, b⟩ hp
      have hact := (Finset.mem_filter.mp hp).2.1; have hend := (Finset.mem_filter.mp hp).2.2
      cases he <;> first
        | exact False.elim ((ctx.isActEdge_out_iff _).mp hact _ rfl)
        | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2); done)
        | skip
      · rename_i d
        cases b
        · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
        · dsimp only [hostDstSlot] at hend
          have hs := (Prod.mk.inj hend).2; injection hs with _ _ hml
          exact Or.inr (Or.inr (Or.inl ⟨⟨d, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
      · rename_i _ _ _ e
        exact Or.inl ⟨(e, b), rfl, by
          cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; have hs := (Prod.mk.inj hend).2; injection hs)⟩
      · rename_i v' p' c'
        cases b
        · dsimp only [hostSrcSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hp' hc' hm0
          subst hv; subst hp'; subst hc'
          exact Or.inr (Or.inl ⟨⟨v'.2, rfl⟩, (congrArg Fin.val hm0).symm⟩)
        · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
    · intro ⟨he₁, b₁⟩ h₁ ⟨he₂, b₂⟩ h₂ tb hf₁ hf₂
      cases he₁ <;> try (cases hf₁; done)
      rename_i v₁ p₁ c₁ e₁
      cases he₂ <;> try (cases hf₂; done)
      rename_i v₂ p₂ c₂ e₂
      have htb : (e₁, b₁) = (e₂, b₂) := Option.some.inj (hf₁.trans hf₂.symm)
      have he_eq : e₁ = e₂ := congrArg Prod.fst htb; have hb_eq : b₁ = b₂ := congrArg Prod.snd htb
      subst he_eq; subst hb_eq
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      cases b₁ <;> {
        dsimp only [hostSrcSlot, hostDstSlot] at hd₁ hd₂
        have hv : v₁ = v₂ := Subtype.ext ((Prod.mk.inj hd₁).1.trans (Prod.mk.inj hd₂).1.symm)
        have hs₁ := (Prod.mk.inj hd₁).2; have hs₂ := (Prod.mk.inj hd₂).2
        injection hs₁ with hp₁ hc₁ _; injection hs₂ with hp₂ hc₂ _
        have hp : p₁ = p₂ := hp₁.trans hp₂.symm; have hc : c₁ = c₂ := hc₁.trans hc₂.symm
        subst hv; subst hp; subst hc; rfl }
    · intro _ _ _ _ h₁ h₂; rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
    · intro _ h₁ _ h₂ hr₁ hr₂
      rcases hr₁ with ⟨d₁, rfl⟩; rcases hr₂ with ⟨d₂, rfl⟩
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      exact Prod.ext (congrArg HostEdgeRaw.contUpAtt (ctx.contUpAtt_unique_at_contUpT v p_lo cIdx m hd₁ hd₂)) rfl
  | contLoT p_lo cIdx m =>
    refine tree_slot_deg_le_three (h := ctx.h_rc) (le_max_left 1 _) m S
      (fun p => match p.1 with | .contLoTree _ _ _ e => some (e, p.2) | _ => none)
      (fun p => ∃ hv, p = (.contBridge ⟨v, hv⟩ p_lo cIdx, true))
      (fun p => (∃ d, p = (.bgEdge d, true)) ∨ (∃ d, p = (.gbEdge d, false)))
      (fun _ => False) ?_ ?_ ?_ ?_ (fun _ _ _ _ h => h.elim)
    · intro ⟨he, b⟩ hp
      have hact := (Finset.mem_filter.mp hp).2.1; have hend := (Finset.mem_filter.mp hp).2.2
      cases he <;> first
        | exact False.elim ((ctx.isActEdge_out_iff _).mp hact _ rfl)
        | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2); done)
        | skip
      · rename_i v' p' c'
        cases b
        · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
        · dsimp only [hostDstSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hp' hc' hm0
          subst hv; subst hp'; subst hc'
          exact Or.inr (Or.inl ⟨⟨v'.2, rfl⟩, (congrArg Fin.val hm0).symm⟩)
      · rename_i _ _ _ e
        exact Or.inl ⟨(e, b), rfl, by
          cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; have hs := (Prod.mk.inj hend).2; injection hs)⟩
      · rename_i d
        cases b
        · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
        · dsimp only [hostDstSlot] at hend
          have hs := (Prod.mk.inj hend).2; injection hs with _ _ hml
          exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨d, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
      · rename_i d
        cases b
        · dsimp only [hostSrcSlot] at hend
          have hs := (Prod.mk.inj hend).2; injection hs with _ _ hml
          exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨d, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
        · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
    · intro ⟨he₁, b₁⟩ h₁ ⟨he₂, b₂⟩ h₂ tb hf₁ hf₂
      cases he₁ <;> try (cases hf₁; done)
      rename_i v₁ p₁ c₁ e₁
      cases he₂ <;> try (cases hf₂; done)
      rename_i v₂ p₂ c₂ e₂
      have htb : (e₁, b₁) = (e₂, b₂) := Option.some.inj (hf₁.trans hf₂.symm)
      have he_eq : e₁ = e₂ := congrArg Prod.fst htb; have hb_eq : b₁ = b₂ := congrArg Prod.snd htb
      subst he_eq; subst hb_eq
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      cases b₁ <;> {
        dsimp only [hostSrcSlot, hostDstSlot] at hd₁ hd₂
        have hv : v₁ = v₂ := Subtype.ext ((Prod.mk.inj hd₁).1.trans (Prod.mk.inj hd₂).1.symm)
        have hs₁ := (Prod.mk.inj hd₁).2; have hs₂ := (Prod.mk.inj hd₂).2
        injection hs₁ with hp₁ hc₁ _; injection hs₂ with hp₂ hc₂ _
        have hp : p₁ = p₂ := hp₁.trans hp₂.symm; have hc : c₁ = c₂ := hc₁.trans hc₂.symm
        subst hv; subst hp; subst hc; rfl }
    · intro _ _ _ _ h₁ h₂; rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
    · intro p₁ h₁ p₂ h₂ hr₁ hr₂
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      have hhe : p₁.1 = p₂.1 := ctx.bgGb_at_contLoT_unique v p_lo cIdx m
        (by rcases hr₁ with ⟨d, rfl⟩ | ⟨d, rfl⟩
            · exact Or.inl ⟨d, rfl, hd₁⟩
            · exact Or.inr ⟨d, rfl, hd₁⟩)
        (by rcases hr₂ with ⟨d, rfl⟩ | ⟨d, rfl⟩
            · exact Or.inl ⟨d, rfl, hd₂⟩
            · exact Or.inr ⟨d, rfl, hd₂⟩)
      rcases hr₁ with ⟨d₁, rfl⟩ | ⟨d₁, rfl⟩ <;> rcases hr₂ with ⟨d₂, rfl⟩ | ⟨d₂, rfl⟩
      · exact Prod.ext hhe rfl
      · cases hhe
      · cases hhe
      · exact Prod.ext hhe rfl
  | badTree sl m =>
    refine tree_slot_deg_le_three (h := ctx.h_bad) (le_max_left 1 _) m S
      (fun p => match p.1 with | .badTreeEdge _ _ e => some (e, p.2) | _ => none)
      (fun p => ∃ hv, p = (.badTreeRoot ⟨v, hv⟩ sl, true))
      (fun p => (∃ d, p = (.bgEdge d, false)) ∨ (∃ d, p = (.gbEdge d, true)))
      (fun p => ∃ d, p.1 = .bbEdge d) ?_ ?_ ?_ ?_ ?_
    · intro ⟨he, b⟩ hp
      have hact := (Finset.mem_filter.mp hp).2.1; have hend := (Finset.mem_filter.mp hp).2.2
      cases he <;> first
        | exact False.elim ((ctx.isActEdge_out_iff _).mp hact _ rfl)
        | (cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; cases (Prod.mk.inj hend).2); done)
        | skip
      · rename_i v' sl'
        cases b
        · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
        · dsimp only [hostDstSlot] at hend
          have hv : v'.1 = v := (Prod.mk.inj hend).1
          have hs := (Prod.mk.inj hend).2; injection hs with hsl hm0
          subst hv; subst hsl
          exact Or.inr (Or.inl ⟨⟨v'.2, rfl⟩, (congrArg Fin.val hm0).symm⟩)
      · rename_i _ _ e
        exact Or.inl ⟨(e, b), rfl, by
          cases b <;> (dsimp only [hostSrcSlot, hostDstSlot] at hend; have hs := (Prod.mk.inj hend).2; injection hs)⟩
      · rename_i d
        cases b
        · dsimp only [hostSrcSlot] at hend
          have hs := (Prod.mk.inj hend).2; injection hs with _ hml
          exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨d, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
        · dsimp only [hostDstSlot] at hend; cases (Prod.mk.inj hend).2
      · rename_i d
        cases b
        · dsimp only [hostSrcSlot] at hend; cases (Prod.mk.inj hend).2
        · dsimp only [hostDstSlot] at hend
          have hs := (Prod.mk.inj hend).2; injection hs with _ hml
          exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨d, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
      · rename_i d
        cases b
        · dsimp only [hostSrcSlot] at hend
          have hs := (Prod.mk.inj hend).2; injection hs with _ hml
          exact Or.inr (Or.inr (Or.inr ⟨⟨d, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
        · dsimp only [hostDstSlot] at hend
          have hs := (Prod.mk.inj hend).2; injection hs with _ hml
          exact Or.inr (Or.inr (Or.inr ⟨⟨d, rfl⟩, hml ▸ treeLeafNode_ge_numInt _⟩))
    · intro ⟨he₁, b₁⟩ h₁ ⟨he₂, b₂⟩ h₂ tb hf₁ hf₂
      cases he₁ <;> try (cases hf₁; done)
      rename_i v₁ sl₁ e₁
      cases he₂ <;> try (cases hf₂; done)
      rename_i v₂ sl₂ e₂
      have htb : (e₁, b₁) = (e₂, b₂) := Option.some.inj (hf₁.trans hf₂.symm)
      have he_eq : e₁ = e₂ := congrArg Prod.fst htb; have hb_eq : b₁ = b₂ := congrArg Prod.snd htb
      subst he_eq; subst hb_eq
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      cases b₁ <;> {
        dsimp only [hostSrcSlot, hostDstSlot] at hd₁ hd₂
        have hv : v₁ = v₂ := Subtype.ext ((Prod.mk.inj hd₁).1.trans (Prod.mk.inj hd₂).1.symm)
        have hs₁ := (Prod.mk.inj hd₁).2; have hs₂ := (Prod.mk.inj hd₂).2
        injection hs₁ with hsl₁ _; injection hs₂ with hsl₂ _
        have hsl : sl₁ = sl₂ := hsl₁.trans hsl₂.symm
        subst hv; subst hsl; rfl }
    · intro _ _ _ _ h₁ h₂; rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
    · intro p₁ h₁ p₂ h₂ hr₁ hr₂
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      have hhe : p₁.1 = p₂.1 := ctx.bgGb_at_badTree_unique v sl m
        (by rcases hr₁ with ⟨d, rfl⟩ | ⟨d, rfl⟩
            · exact Or.inl ⟨d, rfl, hd₁⟩
            · exact Or.inr ⟨d, rfl, hd₁⟩)
        (by rcases hr₂ with ⟨d, rfl⟩ | ⟨d, rfl⟩
            · exact Or.inl ⟨d, rfl, hd₂⟩
            · exact Or.inr ⟨d, rfl, hd₂⟩)
      rcases hr₁ with ⟨d₁, rfl⟩ | ⟨d₁, rfl⟩ <;> rcases hr₂ with ⟨d₂, rfl⟩ | ⟨d₂, rfl⟩
      · exact Prod.ext hhe rfl
      · cases hhe
      · cases hhe
      · exact Prod.ext hhe rfl
    · intro ⟨e₁, b₁⟩ h₁ ⟨e₂, b₂⟩ h₂ hr₁ hr₂
      rcases hr₁ with ⟨d₁, rfl⟩; rcases hr₂ with ⟨d₂, rfl⟩
      have hd₁ := (Finset.mem_filter.mp h₁).2.2; have hd₂ := (Finset.mem_filter.mp h₂).2.2
      have hu := ctx.bbEdge_at_badTree_unique v sl m hd₁ hd₂
      exact Prod.ext (congrArg HostEdgeRaw.bbEdge hu.1) hu.2

private lemma host_act_deg_le_three (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) :
    (Finset.univ.filter fun e' : Fin ctx.E_out =>
      (!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e')) = true ∧ ctx.src_out e' = v').card +
    (Finset.univ.filter fun e' : Fin ctx.E_out =>
      (!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e')) = true ∧ ctx.dst_out e' = v').card ≤ 3 := by
  have h := ctx.host_inc_card_eq_sum v' (fun he => !ctx.isFrozen_out (ctx.hostSrc he) && !ctx.isFrozen_out (ctx.hostDst he))
  have hsrc : (Finset.univ.filter fun e' : Fin ctx.E_out =>
      (!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e')) = true ∧ ctx.src_out e' = v') =
      Finset.univ.filter fun e' : Fin ctx.E_out =>
        (!ctx.isFrozen_out (ctx.hostSrc (ctx.hostEquiv.symm e')) && !ctx.isFrozen_out (ctx.hostDst (ctx.hostEquiv.symm e'))) = true ∧
        ctx.src_out e' = v' := rfl
  have hdst : (Finset.univ.filter fun e' : Fin ctx.E_out =>
      (!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e')) = true ∧ ctx.dst_out e' = v') =
      Finset.univ.filter fun e' : Fin ctx.E_out =>
        (!ctx.isFrozen_out (ctx.hostSrc (ctx.hostEquiv.symm e')) && !ctx.isFrozen_out (ctx.hostDst (ctx.hostEquiv.symm e'))) = true ∧
        ctx.dst_out e' = v' := rfl
  rw [hsrc, hdst, h]
  exact ctx.host_act_deg_le_three_at (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2

private def D_full_out : ℕ := ctx.D_full * K_rc ctx.s_teth * (ctx.Y + 1) + 3

private lemma option_elim_eq_none {α β : Type*} {o : Option α} {b : β} {f : α → β} (h : o = none) :
    Option.elim o b f = b := by subst h; rfl

private lemma option_elim_eq_some {α β : Type*} {o : Option α} {b : β} {f : α → β} {a : α} (h : o = some a) :
    Option.elim o b f = f a := by subst h; rfl

private lemma tethData_eq_of_back {d₁ d₂ : ctx.TethData}
    (hed : d₁.1.1 = d₂.1.1) (hkd : d₁.1.2.2.2 = d₂.1.2.2.2)
    (hjp : d₁.2.2.2.choose = d₂.2.2.2.choose)
    (hrc_back : relCodeOf ctx.ϱ ctx.s_teth d₁.2.2.2.choose.1 (depthOfSlot d₁.1.2.1.1)
                  (prefixOfSlot d₁.1.2.1.1) (ctx.τLo d₁.1.1) =
                relCodeOf ctx.ϱ ctx.s_teth d₂.2.2.2.choose.1 (depthOfSlot d₂.1.2.1.1)
                  (prefixOfSlot d₂.1.2.1.1) (ctx.τLo d₂.1.1)) :
    d₁ = d₂ := by
  rcases d₁ with ⟨⟨e₁, sl₁, rc₁, k₁⟩, ht₁, hlt₁, hex₁⟩
  rcases d₂ with ⟨⟨e₂, sl₂, rc₂, k₂⟩, ht₂, hlt₂, hex₂⟩
  dsimp only at hed hkd hjp hrc_back
  subst hed; subst hkd
  set j1 : ℕ := hex₁.choose.1; set p1 : ℕ := hex₁.choose.2
  set j2 : ℕ := hex₂.choose.1; set p2 : ℕ := hex₂.choose.2
  have hjp1 : j1 = j2 := congrArg Prod.fst hjp
  have hjp2 : p1 = p2 := congrArg Prod.snd hjp
  have happ1 : applyRelCode ctx.ϱ ctx.s_teth (depthOfSlot sl₁.1) (prefixOfSlot sl₁.1) (ctx.τLo e₁) rc₁.1 = some (j1, p1) :=
    hex₁.choose_spec.1
  have happ2 : applyRelCode ctx.ϱ ctx.s_teth (depthOfSlot sl₂.1) (prefixOfSlot sl₂.1) (ctx.τLo e₁) rc₂.1 = some (j2, p2) :=
    hex₂.choose_spec.1
  have hsym1 := applyRelCode_symm hlt₁ colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) happ1
  have hsym2 := applyRelCode_symm hlt₂ colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) happ2
  have hdp_eq : (depthOfSlot sl₁.1, prefixOfSlot sl₁.1) = (depthOfSlot sl₂.1, prefixOfSlot sl₂.1) := by
    have h1 := hsym1.2.2.2.1
    have h2 := hsym2.2.2.2.1
    rw [hrc_back, hjp1, hjp2] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hd_eq : depthOfSlot sl₁.1 = depthOfSlot sl₂.1 := (Prod.mk.inj hdp_eq).1
  have hp_eq : prefixOfSlot sl₁.1 = prefixOfSlot sl₂.1 := (Prod.mk.inj hdp_eq).2
  have hsl : sl₁ = sl₂ := Fin.ext (by
    rw [← (colSlot_depth_prefix (sl := sl₁.1)).1, ← (colSlot_depth_prefix (sl := sl₂.1)).1, hd_eq, hp_eq])
  subst hsl
  have hrc : rc₁ = rc₂ := Fin.ext (by
    have h1 := hsym1.2.2.2.2
    have h2 := hsym2.2.2.2.2
    rw [hjp1, hjp2] at h1
    exact h1.symm.trans h2)
  subst hrc
  rfl

private lemma tethSlotExtractAct (v : Fin ctx.H) (ls : ctx.LSlot) (b₁ : Bool)
    (hfF : ctx.isFrozen v = false) (d : ctx.TethData)
    (hd : (if b₁ then ctx.hostDstSlot (.tethEdge d) else ctx.hostSrcSlot (.tethEdge d)) = (v, ls)) :
    (d.1.2.2.2 = none → ls = .colSlot ⟨colSlot d.2.2.2.choose.1 d.2.2.2.choose.2,
      (depth_prefix_colSlot (applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec.1).1
        (applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec.1).2.1).2.2⟩) ∧
    (∀ a, d.1.2.2.2 = some a → d.2.2.2.choose.1 = ctx.jV v ∧
      ∃ hp, ls = .inTerm ⟨d.2.2.2.choose.2, hp⟩ a) := by
  have hv : (if b₁ then ctx.dst d.1.1 else ctx.src d.1.1) = v := by
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte, hostSrcSlot] at hd ⊢
      split_ifs at hd <;> exact (Prod.mk.inj hd).1
    · simp only [↓reduceIte, hostDstSlot] at hd ⊢
      split_ifs at hd <;> exact (Prod.mk.inj hd).1
  have hslot : ls = Option.elim d.1.2.2.2
      (.colSlot ⟨colSlot d.2.2.2.choose.1 d.2.2.2.choose.2,
        (depth_prefix_colSlot (applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec.1).1
          (applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec.1).2.1).2.2⟩)
      (fun a => .inTerm ⟨d.2.2.2.choose.2, lt_of_lt_of_le
        (applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec.1).2.1
        (Nat.pow_le_pow_right (by omega)
          (applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec.1).1)⟩ a) := by
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte, hostSrcSlot] at hd hv
      have hsf : ctx.isFrozen (ctx.src d.1.1) = false := by rw [hv]; exact hfF
      rw [if_neg (by rw [hsf]; decide)] at hd; exact (Prod.mk.inj hd).2.symm
    · simp only [↓reduceIte, hostDstSlot] at hd hv
      have hdf : ctx.isFrozen (ctx.dst d.1.1) = false := by rw [hv]; exact hfF
      have hsf : ctx.isFrozen (ctx.src d.1.1) = true := by
        rcases ctx.isTether_ends d.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · rw [hdf] at h2; cases h2
      rw [if_pos hsf] at hd; exact (Prod.mk.inj hd).2.symm
  have htact : ctx.tethActPos d.1.1 = v := by
    dsimp only [tethActPos]
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv
      have hsf : ctx.isFrozen (ctx.src d.1.1) = false := by rw [hv]; exact hfF
      rw [if_neg (by rw [hsf]; decide)]; exact hv
    · simp only [↓reduceIte] at hv
      have hdf : ctx.isFrozen (ctx.dst d.1.1) = false := by rw [hv]; exact hfF
      have hsf : ctx.isFrozen (ctx.src d.1.1) = true := by
        rcases ctx.isTether_ends d.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · rw [hdf] at h2; cases h2
      rw [if_pos hsf]; exact hv
  exact ⟨fun hn => hslot.trans (option_elim_eq_none hn),
    fun a ha => ⟨(d.2.2.2.choose_spec.2 a ha).trans (congrArg ctx.jV htact), _,
      hslot.trans (option_elim_eq_some ha)⟩⟩

private lemma tethData_jp_eq_of_act (v : Fin ctx.H) (ls : ctx.LSlot) (b₁ : Bool)
    (hfF : ctx.isFrozen v = false) (d₁ d₂ : ctx.TethData) (hkd : d₁.1.2.2.2 = d₂.1.2.2.2)
    (hd₁ : (if b₁ then ctx.hostDstSlot (.tethEdge d₁) else ctx.hostSrcSlot (.tethEdge d₁)) = (v, ls))
    (hd₂ : (if b₁ then ctx.hostDstSlot (.tethEdge d₂) else ctx.hostSrcSlot (.tethEdge d₂)) = (v, ls)) :
    d₁.2.2.2.choose = d₂.2.2.2.choose := by
  have h1 := ctx.tethSlotExtractAct v ls b₁ hfF d₁ hd₁
  have h2 := ctx.tethSlotExtractAct v ls b₁ hfF d₂ hd₂
  rcases Option.eq_none_or_eq_some d₁.1.2.2.2 with hk | ⟨a, hk⟩
  · have hcs := (h1.1 hk).symm.trans (h2.1 (hkd.symm.trans hk))
    injection hcs with hcs'
    have hval : colSlot d₁.2.2.2.choose.1 d₁.2.2.2.choose.2 = colSlot d₂.2.2.2.choose.1 d₂.2.2.2.choose.2 :=
      congrArg Fin.val hcs'
    set j1 : ℕ := d₁.2.2.2.choose.1; set p1 : ℕ := d₁.2.2.2.choose.2
    set j2 : ℕ := d₂.2.2.2.choose.1; set p2 : ℕ := d₂.2.2.2.choose.2
    have happ1 : applyRelCode ctx.ϱ ctx.s_teth (depthOfSlot d₁.1.2.1.1) (prefixOfSlot d₁.1.2.1.1) (ctx.τLo d₁.1.1) d₁.1.2.2.1.1 = some (j1, p1) :=
      d₁.2.2.2.choose_spec.1
    have happ2 : applyRelCode ctx.ϱ ctx.s_teth (depthOfSlot d₂.1.2.1.1) (prefixOfSlot d₂.1.2.1.1) (ctx.τLo d₂.1.1) d₂.1.2.2.1.1 = some (j2, p2) :=
      d₂.2.2.2.choose_spec.1
    have hsym1 := applyRelCode_symm d₁.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) happ1
    have hsym2 := applyRelCode_symm d₂.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) happ2
    have hdp1 := depth_prefix_colSlot (ϱ := ctx.ϱ) hsym1.1 hsym1.2.1
    have hdp2 := depth_prefix_colSlot (ϱ := ctx.ϱ) hsym2.1 hsym2.2.1
    exact Prod.ext (hdp1.1.symm.trans ((congrArg depthOfSlot hval).trans hdp2.1))
      (hdp1.2.1.symm.trans ((congrArg prefixOfSlot hval).trans hdp2.2.1))
  · rcases h1.2 a hk with ⟨hj1, _, hs1⟩
    rcases h2.2 a (hkd.symm.trans hk) with ⟨hj2, _, hs2⟩
    have hcs := hs1.symm.trans hs2; injection hcs with hp' _
    exact Prod.ext (hj1.trans hj2.symm) (congrArg Fin.val hp')

private lemma tethSlotExtractFrozen (v : Fin ctx.H) (ls : ctx.LSlot) (b₁ : Bool)
    (hf : ctx.isFrozen v = true) (d : ctx.TethData)
    (hd : (if b₁ then ctx.hostDstSlot (.tethEdge d) else ctx.hostSrcSlot (.tethEdge d)) = (v, ls)) :
    ls = .colSlot d.1.2.1 := by
  cases b₁
  · simp only [Bool.false_eq_true, ↓reduceIte, hostSrcSlot] at hd
    have hsf : ctx.isFrozen (ctx.src d.1.1) = true := by
      split_ifs at hd with h
      · exact h
      · have hv : ctx.src d.1.1 = v := (Prod.mk.inj hd).1; rw [hv, hf] at h; exact absurd rfl h
    rw [if_pos hsf] at hd; exact (Prod.mk.inj hd).2.symm
  · simp only [↓reduceIte, hostDstSlot] at hd
    have hsf : ctx.isFrozen (ctx.src d.1.1) = false := by
      split_ifs at hd with h
      · have hv : ctx.dst d.1.1 = v := (Prod.mk.inj hd).1
        exact absurd ⟨h, hv.symm ▸ hf⟩ (ctx.hNoFF d.1.1)
      · exact Bool.eq_false_iff.mpr h
    rw [if_neg (by rw [hsf]; decide)] at hd; exact (Prod.mk.inj hd).2.symm

private lemma host_teth_deg_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) :
    (Finset.univ.filter fun e' : Fin ctx.E_out =>
      (!(!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e'))) = true ∧ ctx.src_out e' = v').card +
    (Finset.univ.filter fun e' : Fin ctx.E_out =>
      (!(!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e'))) = true ∧ ctx.dst_out e' = v').card ≤
      ctx.D_full * K_rc ctx.s_teth * (ctx.Y + 1) := by
  have h := ctx.host_inc_card_eq_sum v' (fun he => !(!ctx.isFrozen_out (ctx.hostSrc he) && !ctx.isFrozen_out (ctx.hostDst he)))
  have hsrc : (Finset.univ.filter fun e' : Fin ctx.E_out =>
      (!(!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e'))) = true ∧ ctx.src_out e' = v') =
      Finset.univ.filter fun e' : Fin ctx.E_out =>
        (!(!ctx.isFrozen_out (ctx.hostSrc (ctx.hostEquiv.symm e')) && !ctx.isFrozen_out (ctx.hostDst (ctx.hostEquiv.symm e')))) = true ∧
        ctx.src_out e' = v' := rfl
  have hdst : (Finset.univ.filter fun e' : Fin ctx.E_out =>
      (!(!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e'))) = true ∧ ctx.dst_out e' = v') =
      Finset.univ.filter fun e' : Fin ctx.E_out =>
        (!(!ctx.isFrozen_out (ctx.hostSrc (ctx.hostEquiv.symm e')) && !ctx.isFrozen_out (ctx.hostDst (ctx.hostEquiv.symm e')))) = true ∧
        ctx.dst_out e' = v' := rfl
  rw [hsrc, hdst, h]
  set v := (ctx.posEquiv.symm v').1; set ls := (ctx.posEquiv.symm v').2
  set S := Finset.univ.filter fun p : ctx.HostEdge × Bool =>
    (!(!ctx.isFrozen_out (ctx.hostSrc p.1) && !ctx.isFrozen_out (ctx.hostDst p.1))) = true ∧
    (if p.2 then ctx.hostDstSlot p.1 else ctx.hostSrcSlot p.1) = (v, ls)
  have hteth : ∀ p ∈ S, ∃ d : ctx.TethData, p.1 = .tethEdge d := by
    intro ⟨he, b⟩ hp
    have hna : (!ctx.isFrozen_out (ctx.hostSrc he) && !ctx.isFrozen_out (ctx.hostDst he)) = false := by
      have h1 := (Finset.mem_filter.mp hp).2.1
      cases hb : (!ctx.isFrozen_out (ctx.hostSrc he) && !ctx.isFrozen_out (ctx.hostDst he))
      · rfl
      · rw [hb] at h1; cases h1
    by_contra hnone
    have ha := (ctx.isActEdge_out_iff he).mpr fun d hd => hnone ⟨d, hd⟩
    rw [ha] at hna; cases hna
  set T := Finset.univ.filter fun db : ctx.TethData × Bool =>
    (if db.2 then ctx.hostDstSlot (.tethEdge db.1) else ctx.hostSrcSlot (.tethEdge db.1)) = (v, ls)
  have hS_le_T : S.card ≤ T.card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn (fun p => ((hteth p.1 p.2).choose, p.1.2)) ?_ ?_
    · intro p _
      rw [Finset.mem_coe]; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← (hteth p.1 p.2).choose_spec]; exact (Finset.mem_filter.mp p.2).2.2
    · intro p₁ _ p₂ _ heq
      have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
      exact Subtype.ext (Prod.ext ((hteth p₁.1 p₁.2).choose_spec.trans ((congrArg HostEdgeRaw.tethEdge h1).trans (hteth p₂.1 p₂.2).choose_spec.symm)) h2)
  have hcode : ∀ db ∈ T, ∃ code : Fin ctx.D_full × Fin (K_rc ctx.s_teth) × Option (Fin ctx.Y),
      ctx.tethInc v code.1 = some (db.1.1.1, db.2) ∧
      (ctx.isFrozen v = true → code.2.1 = db.1.1.2.2.1 ∧ code.2.2 = db.1.1.2.2.2) ∧
      (ctx.isFrozen v = false →
        code.2.1.1 = relCodeOf ctx.ϱ ctx.s_teth db.1.2.2.2.choose.1 (depthOfSlot db.1.1.2.1.1) (prefixOfSlot db.1.1.2.1.1) (ctx.τLo db.1.1.1) ∧
        code.2.2 = db.1.1.2.2.2) := by
    intro ⟨d, b⟩ hdb
    have hend := (Finset.mem_filter.mp hdb).2
    have horig : if b then ctx.dst d.1.1 = v else ctx.src d.1.1 = v := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hostSrcSlot] at hend ⊢
        split_ifs at hend <;> exact (Prod.mk.inj hend).1
      · simp only [↓reduceIte, hostDstSlot] at hend ⊢
        split_ifs at hend <;> exact (Prod.mk.inj hend).1
    rcases (ctx.hTethInc v d.1.1 b).mp ⟨d.2.1, horig⟩ with ⟨tIdx, htIdx⟩
    have hsym := applyRelCode_symm d.2.2.1 colSlot_depth_prefix.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) d.2.2.2.choose_spec.1
    by_cases hf : ctx.isFrozen v = true
    · exact ⟨(tIdx, d.1.2.2.1, d.1.2.2.2), htIdx, fun _ => ⟨rfl, rfl⟩, fun h => (by rw [hf] at h; cases h)⟩
    · have hfF : ctx.isFrozen v = false := Bool.eq_false_iff.mpr hf
      exact ⟨(tIdx, ⟨relCodeOf ctx.ϱ ctx.s_teth d.2.2.2.choose.1 (depthOfSlot d.1.2.1.1)
          (prefixOfSlot d.1.2.1.1) (ctx.τLo d.1.1), hsym.2.2.1⟩, d.1.2.2.2),
        htIdx, fun h => (by rw [hfF] at h; cases h), fun _ => ⟨rfl, rfl⟩⟩
  have hT_le : T.card ≤ (Finset.univ : Finset (Fin ctx.D_full × Fin (K_rc ctx.s_teth) × Option (Fin ctx.Y))).card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn (fun p => (hcode p.1 p.2).choose) (fun _ _ => Finset.mem_univ _) ?_
    intro ⟨⟨d₁, b₁⟩, h₁⟩ _ ⟨⟨d₂, b₂⟩, h₂⟩ _ hceq
    have hs₁ := (hcode (d₁, b₁) h₁).choose_spec
    have hs₂ := (hcode (d₂, b₂) h₂).choose_spec
    have hceq' : (hcode (d₁, b₁) h₁).choose = (hcode (d₂, b₂) h₂).choose := hceq
    rw [hceq'] at hs₁
    have hpr : (d₁.1.1, b₁) = (d₂.1.1, b₂) := Option.some.inj (hs₁.1.symm.trans hs₂.1)
    have hed : d₁.1.1 = d₂.1.1 := (Prod.mk.inj hpr).1
    have hb : b₁ = b₂ := (Prod.mk.inj hpr).2
    subst hb
    apply Subtype.ext; refine Prod.ext ?_ rfl
    by_cases hf : ctx.isFrozen v = true
    · have hc₁ := hs₁.2.1 hf; have hc₂ := hs₂.2.1 hf
      have hsl : d₁.1.2.1 = d₂.1.2.1 := by
        have h1' := ctx.tethSlotExtractFrozen v ls b₁ hf d₁ (Finset.mem_filter.mp h₁).2
        have h2' := ctx.tethSlotExtractFrozen v ls b₁ hf d₂ (Finset.mem_filter.mp h₂).2
        have hcs := h1'.symm.trans h2'; injection hcs
      exact Subtype.ext (Prod.ext hed (Prod.ext hsl (Prod.ext (hc₁.1.symm.trans hc₂.1) (hc₁.2.symm.trans hc₂.2))))
    · have hfF : ctx.isFrozen v = false := Bool.eq_false_iff.mpr hf
      have hc₁ := hs₁.2.2 hfF; have hc₂ := hs₂.2.2 hfF
      have hkd : d₁.1.2.2.2 = d₂.1.2.2.2 := hc₁.2.symm.trans hc₂.2
      have hjp := ctx.tethData_jp_eq_of_act v ls b₁ hfF d₁ d₂ hkd (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      exact ctx.tethData_eq_of_back hed hkd hjp (hc₁.1.symm.trans hc₂.1)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_option, Fintype.card_fin] at hT_le
  linarith

private lemma host_full_deg_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) :
    (Finset.univ.filter fun e' : Fin ctx.E_out => ctx.src_out e' = v').card +
    (Finset.univ.filter fun e' : Fin ctx.E_out => ctx.dst_out e' = v').card ≤ ctx.D_full_out := by
  have hsplit : ∀ (P : Fin ctx.E_out → Prop) [DecidablePred P] (Q : Fin ctx.E_out → Bool),
      (Finset.univ.filter P).card =
      (Finset.univ.filter fun e' => Q e' = true ∧ P e').card +
      (Finset.univ.filter fun e' => (!Q e') = true ∧ P e').card := by
    intro P _ Q
    have hdisj : Disjoint
        (Finset.univ.filter fun e' => Q e' = true ∧ P e')
        (Finset.univ.filter fun e' => (!Q e') = true ∧ P e') := by
      rw [Finset.disjoint_left]; intro e' h1 h2
      rw [Finset.mem_filter] at h1 h2; rw [h1.2.1] at h2; cases h2.2.1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext e'
    cases hq : Q e' <;> simp [hq]
  rw [hsplit (fun e' => ctx.src_out e' = v') (fun e' => !ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e')),
      hsplit (fun e' => ctx.dst_out e' = v') (fun e' => !ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e'))]
  have h1 := ctx.host_act_deg_le_three v'
  have h2 := ctx.host_teth_deg_le v'
  dsimp only [D_full_out]; omega

private lemma log_D_full_out_le :
    Nat.log 2 (2 * ctx.D_full_out) ≤ 270 * Nat.log 2 (2 * ctx.D_full) := by
  set L := Nat.log 2 (2 * ctx.D_full)
  have hD1 : 1 ≤ ctx.D_full := le_trans ctx.hΔ ctx.hΔD
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
  have h2D_lt : 2 * ctx.D_full < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (2 * ctx.D_full)
  have hD_lt : ctx.D_full < 2 ^ L := by rw [pow_succ'] at h2D_lt; omega
  have hclog4 : Nat.clog 2 (4 * ctx.D_full) ≤ L + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have : 2 ^ (L + 2) = 4 * 2 ^ L := by ring
    omega
  have hclog2Δ : Nat.clog 2 (2 * ctx.Δ) ≤ L + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have hΔD := ctx.hΔD; omega
  have hst_le : ctx.s_teth ≤ 64 * L + 128 := by
    dsimp only [s_teth]; omega
  have hsc_le : ctx.s_c ≤ 64 * L + 64 := by
    dsimp only [s_c, scOf]; omega
  have hK1_lt : K1Of ctx.Δ < 2 ^ (33 * L + 32) := by
    dsimp only [K1Of]
    have hΔlt : ctx.Δ < 2 ^ L := lt_of_le_of_lt ctx.hΔD hD_lt
    have hpow : 2 ^ (scOf ctx.Δ / 2) ≤ 2 ^ (32 * L + 32) :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [s_c] at hsc_le; omega)
    calc ctx.Δ * 2 ^ (scOf ctx.Δ / 2) < 2 ^ L * 2 ^ (scOf ctx.Δ / 2) := Nat.mul_lt_mul_of_pos_right hΔlt (Nat.two_pow_pos _)
      _ ≤ 2 ^ L * 2 ^ (32 * L + 32) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (33 * L + 32) := by rw [← pow_add]; congr 1; omega
  have hy_le : ctx.y ≤ 33 * L + 36 := by
    dsimp only [y, yOf]
    refine Nat.clog_le_of_le_pow ?_
    have h16 : 2 ^ (33 * L + 36) = 16 * 2 ^ (33 * L + 32) := by
      rw [show 33 * L + 36 = 4 + (33 * L + 32) by omega, pow_add]; norm_num
    omega
  have hY1_le : ctx.Y + 1 ≤ 2 ^ (33 * L + 37) := by
    have hY_le : ctx.Y ≤ 2 ^ (33 * L + 36) := Nat.pow_le_pow_right (by omega) hy_le
    have hpos : 1 ≤ 2 ^ (33 * L + 36) := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have hKrc_le : K_rc ctx.s_teth ≤ 2 ^ (64 * L + 130) := by
    dsimp only [K_rc]
    have hst1 : ctx.s_teth + 1 ≤ 2 ^ (ctx.s_teth + 1) := le_of_lt (Nat.lt_two_pow_self)
    have hpow : 2 ^ (ctx.s_teth + 2) ≤ 2 ^ (64 * L + 130) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at hpow; omega
  have hprod_le : ctx.D_full * K_rc ctx.s_teth * (ctx.Y + 1) ≤ 2 ^ (98 * L + 167) := by
    calc ctx.D_full * K_rc ctx.s_teth * (ctx.Y + 1)
        ≤ 2 ^ L * 2 ^ (64 * L + 130) * 2 ^ (33 * L + 37) :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_of_lt hD_lt) hKrc_le) hY1_le
      _ = 2 ^ (98 * L + 167) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h2Dout_lt : 2 * ctx.D_full_out < 2 ^ (98 * L + 169 + 1) := by
    dsimp only [D_full_out]
    have h1 : 2 ≤ 2 ^ (98 * L + 167) :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 2 ^ (98 * L + 169 + 1) = 8 * 2 ^ (98 * L + 167) := by
      rw [show 98 * L + 169 + 1 = 3 + (98 * L + 167) by omega, pow_add]; norm_num
    omega
  have hlog_le : Nat.log 2 (2 * ctx.D_full_out) ≤ 98 * L + 169 :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by dsimp only [D_full_out]; omega) h2Dout_lt)
  omega

/-! ## Section 4b: Atomic Wire Consistency, Width Divisibility, Load Master Lemmas, and Frozen Bounds -/

private lemma atomWWidth_pos (ao : ctx.AtomWire) : 0 < ctx.atomWWidth ao := by
  cases ao <;> try exact ctx.hu1
  rename_i T; exact T.2.2

private lemma width_out_dvd_u (e' : Fin ctx.E_out) (x' : Fin ctx.μ_out → Bool)
    (hact : (!ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e')) = true) :
    ctx.u ∣ ctx.width_out e' x' := by
  unfold width_out concatWidth
  refine Finset.dvd_sum fun ao hao => ?_
  have hhost : ctx.atomWHost ao = ctx.hostEquiv.symm e' :=
    ctx.hostEquiv.injective (by rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hao).2.1)
  cases ao <;> try exact dvd_refl ctx.u
  rename_i T
  exfalso
  have h1 : (!ctx.isFrozen_out (ctx.hostSrc (ctx.hostEquiv.symm e')) &&
             !ctx.isFrozen_out (ctx.hostDst (ctx.hostEquiv.symm e'))) = true := hact
  have hnt := (ctx.isActEdge_out_iff (ctx.hostEquiv.symm e')).mp h1
  rw [← hhost] at hnt
  dsimp only [atomWHost, tethHostOf] at hnt
  exact hnt _ rfl

private lemma width_out_zero_or_ge_u (hguard : ∀ e x, ctx.width e x = 0 ∨ ctx.u ≤ ctx.width e x)
    (e' : Fin ctx.E_out) (x' : Fin ctx.μ_out → Bool) :
    ctx.width_out e' x' = 0 ∨ ctx.u ≤ ctx.width_out e' x' := by
  unfold width_out concatWidth
  set S := Finset.univ.filter fun ao : ctx.AtomWire => ctx.hostEquiv (ctx.atomWHost ao) = e' ∧ ctx.atomWSrcBlk ao = x'
  by_cases hemp : S = ∅
  · left; rw [hemp]; simp
  · right
    rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨ao, hao⟩
    have hge : ctx.u ≤ ctx.atomWWidth ao := by
      cases ao <;> try exact le_refl ctx.u
      rename_i T
      rcases hguard T.1.1 T.1.2 with h0 | hu
      · exact absurd h0 (ne_of_gt T.2.2)
      · exact hu
    exact le_trans hge (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hao)

private lemma atom_consistent (ao : Fin ctx.numAtomOuter) :
    let a := ctx.atomEquiv.symm ao
    0 < ctx.atomWWidth a ∧
    ctx.atomWSrc a ≠ ctx.atomWDst a ∧
    (ctx.atomWSrc a).1 = ctx.src_out (ctx.hostEquiv (ctx.atomWHost a)) ∧
    (ctx.atomWDst a).1 = ctx.dst_out (ctx.hostEquiv (ctx.atomWHost a)) ∧
    (ctx.atomWDst a).2 = xorVec (ctx.atomWSrc a).2 (ctx.shift_out (ctx.hostEquiv (ctx.atomWHost a))) ∧
    ctx.atomWOff a + ctx.atomWWidth a ≤ ctx.width_out (ctx.hostEquiv (ctx.atomWHost a)) (ctx.atomWSrc a).2 := by
  set a := ctx.atomEquiv.symm ao
  refine ⟨ctx.atomWWidth_pos a, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; exact ctx.hostSrc_ne_dst (ctx.atomWHost a) (congrArg Prod.fst heq)
  · dsimp only [atomWSrc, src_out]; rw [Equiv.symm_apply_apply]
  · dsimp only [atomWDst, dst_out]; rw [Equiv.symm_apply_apply]
  · dsimp only [atomWDst, atomWSrc, shift_out]; rw [Equiv.symm_apply_apply]
  · exact concatOff_add_le (fun b => ctx.hostEquiv (ctx.atomWHost b)) ctx.atomWSrcBlk ctx.atomWWidth a

private lemma width_out_eq_sum_atom (e' : Fin ctx.E_out) (x' : Fin ctx.μ_out → Bool) :
    ctx.width_out e' x' =
      ∑ ao ∈ Finset.univ.filter (fun ao : Fin ctx.numAtomOuter =>
          ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) = e' ∧
          (ctx.atomWSrc (ctx.atomEquiv.symm ao)).2 = x'),
        ctx.atomWWidth (ctx.atomEquiv.symm ao) := by
  unfold width_out concatWidth
  refine Finset.sum_bij (fun a _ => ctx.atomEquiv a) ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at ha ⊢; exact ha
  · intro a₁ _ a₂ _ h; exact ctx.atomEquiv.injective h
  · intro ao hao; refine ⟨ctx.atomEquiv.symm ao, ?_, Equiv.apply_symm_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hao ⊢; exact hao
  · intro a _; rw [Equiv.symm_apply_apply]

/-! Master load bounds for colony slots and good bases -/

private lemma bxOf_shift_ϱ_lt (x : Fin ctx.μ → Bool) :
    ctx.bxOf x >>> ctx.ϱ < 2 ^ ctx.μ_out := by
  rw [Nat.shiftRight_eq_div_pow]
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add, Nat.add_sub_of_le ctx.hϱμ]
  exact ctx.hθ_lt ⟨bitsToNat x, bitsToNat_lt x⟩

private lemma bxOf_shift_eq_of_colSlot_xOut {v : Fin ctx.H} {x₁ x₂ : Fin ctx.μ → Bool}
    (hsl : ctx.colSlotOf v x₁ = ctx.colSlotOf v x₂) (hx : ctx.xOutOf x₁ = ctx.xOutOf x₂) :
    ctx.jUnm v x₁ = ctx.jUnm v x₂ ∧
    ctx.bxOf x₁ >>> (ctx.ϱ - ctx.jUnm v x₁) = ctx.bxOf x₂ >>> (ctx.ϱ - ctx.jUnm v x₂) := by
  have hdp1 := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.jUnm v x₁)
    (p := (ctx.bxOf x₁ >>> (ctx.ϱ - ctx.jUnm v x₁)) % 2 ^ ctx.jUnm v x₁)
    (ctx.hjUnm_bounds v x₁).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have hdp2 := depth_prefix_colSlot (ϱ := ctx.ϱ) (j := ctx.jUnm v x₂)
    (p := (ctx.bxOf x₂ >>> (ctx.ϱ - ctx.jUnm v x₂)) % 2 ^ ctx.jUnm v x₂)
    (ctx.hjUnm_bounds v x₂).2.1 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have hval : colSlot (ctx.jUnm v x₁) ((ctx.bxOf x₁ >>> (ctx.ϱ - ctx.jUnm v x₁)) % 2 ^ ctx.jUnm v x₁) =
      colSlot (ctx.jUnm v x₂) ((ctx.bxOf x₂ >>> (ctx.ϱ - ctx.jUnm v x₂)) % 2 ^ ctx.jUnm v x₂) :=
    congrArg Fin.val hsl
  have hj : ctx.jUnm v x₁ = ctx.jUnm v x₂ := by rw [← hdp1.1, hval, hdp2.1]
  have hp : (ctx.bxOf x₁ >>> (ctx.ϱ - ctx.jUnm v x₁)) % 2 ^ ctx.jUnm v x₁ =
      (ctx.bxOf x₂ >>> (ctx.ϱ - ctx.jUnm v x₂)) % 2 ^ ctx.jUnm v x₂ := by rw [← hdp1.2.1, hval, hdp2.2.1]
  have hhi : ctx.bxOf x₁ >>> ctx.ϱ = ctx.bxOf x₂ >>> ctx.ϱ := by
    have h1 := bitsToNat_natToBits (n := ctx.μ_out) (ctx.bxOf_shift_ϱ_lt x₁)
    have h2 := bitsToNat_natToBits (n := ctx.μ_out) (ctx.bxOf_shift_ϱ_lt x₂)
    rw [← h1, ← h2]; exact congrArg bitsToNat hx
  refine ⟨hj, ?_⟩
  rw [← hj] at hp ⊢
  have hjle := (ctx.hjUnm_bounds v x₁).2.1
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < ctx.jUnm v x₁
  · have h1 := congrArg (fun n => Nat.testBit n i) hp
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at h1
    exact h1
  · have h1 := congrArg (fun n => Nat.testBit n (i - ctx.jUnm v x₁)) hhi
    simp only [Nat.testBit_shiftRight] at h1 ⊢
    have hadd : ctx.ϱ + (i - ctx.jUnm v x₁) = ctx.ϱ - ctx.jUnm v x₁ + i := by omega
    rwa [hadd] at h1

private lemma sum_loadNat_colSlot_le (v : Fin ctx.H) (sl : Fin (2 * ctx.r)) (x' : Fin ctx.μ_out → Bool) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.colSlotOf v x = sl ∧ ctx.xOutOf x = x'),
      ctx.loadNat v x) ≤ 2 * ctx.F * ctx.S_scale * ctx.B := by
  set S := Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.colSlotOf v x = sl ∧ ctx.xOutOf x = x')
  by_cases hemp : S = ∅
  · rw [hemp]; simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x₀, hx₀⟩
    have hx₀' := Finset.mem_filter.mp hx₀
    have hle : (∑ x ∈ S, ctx.loadNat v x) ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ ctx.μ) =>
          ctx.θ y.1 >>> (ctx.ϱ - ctx.jUnm v x₀) = ctx.θ (bitsToNat x₀) >>> (ctx.ϱ - ctx.jUnm v x₀)),
          ctx.loadNat v (natToBits y.1) := by
      have hre : (∑ x ∈ S, ctx.loadNat v x) =
          ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ ctx.μ) =>
            ctx.colSlotOf v (natToBits y.1) = sl ∧ ctx.xOutOf (natToBits y.1) = x'),
            ctx.loadNat v (natToBits y.1) := by
        refine Finset.sum_bij (fun x _ => ⟨bitsToNat x, bitsToNat_lt x⟩) ?_ ?_ ?_ ?_
        · intro x hx; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, natToBits_bitsToNat] at hx ⊢; exact hx
        · intro x₁ _ x₂ _ h
          have hval : bitsToNat x₁ = bitsToNat x₂ := congrArg Fin.val h
          rw [← natToBits_bitsToNat x₁, ← natToBits_bitsToNat x₂, hval]
        · intro y hy; refine ⟨natToBits y.1, ?_, Fin.ext (bitsToNat_natToBits y.2)⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
        · intro x _; rw [natToBits_bitsToNat]
      rw [hre]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ => Nat.zero_le _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hbx := ctx.bxOf_shift_eq_of_colSlot_xOut (hy.1.trans hx₀'.2.1.symm) (hy.2.trans hx₀'.2.2.symm)
      dsimp only [bxOf] at hbx
      rw [bitsToNat_natToBits y.2, hbx.1] at hbx
      exact hbx.2
    exact le_trans hle (ctx.hjUnm_bounds v x₀).2.2

private lemma sum_loadNat_goodBase_le (v : Fin ctx.H) (p_lo : Fin ctx.r) (x' : Fin ctx.μ_out → Bool)
    (hg : ctx.isGoodAt v p_lo x') :
    (∑ x ∈ Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.bxOf x >>> ctx.eV v = ctx.pFullOf v x' p_lo.1),
      ctx.loadNat v x) ≤ 2 * ctx.F * ctx.S_scale * ctx.B := by
  set S := Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.bxOf x >>> ctx.eV v = ctx.pFullOf v x' p_lo.1)
  by_cases hemp : S = ∅
  · rw [hemp]; simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x₀, hx₀⟩
    have hx₀_eq : ctx.bxOf x₀ >>> ctx.eV v = ctx.pFullOf v x' p_lo.1 := (Finset.mem_filter.mp hx₀).2
    have hj0 : ctx.jUnm v x₀ = ctx.ϱ - ctx.eV v := ctx.hjUnm_good v x₀ (by rw [← bxOf, hx₀_eq]; exact hg.2.2)
    have hsub : ctx.ϱ - ctx.jUnm v x₀ = ctx.eV v := by
      have := (ctx.heV_bounds v).2; rw [hj0]; omega
    have hre : (∑ x ∈ S, ctx.loadNat v x) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ ctx.μ) =>
          ctx.θ y.1 >>> (ctx.ϱ - ctx.jUnm v x₀) = ctx.θ (bitsToNat x₀) >>> (ctx.ϱ - ctx.jUnm v x₀)),
          ctx.loadNat v (natToBits y.1) := by
      refine Finset.sum_bij (fun x _ => ⟨bitsToNat x, bitsToNat_lt x⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hsub]; exact hx.trans hx₀_eq.symm
      · intro x₁ _ x₂ _ h
        have hval : bitsToNat x₁ = bitsToNat x₂ := congrArg Fin.val h
        rw [← natToBits_bitsToNat x₁, ← natToBits_bitsToNat x₂, hval]
      · intro y hy; refine ⟨natToBits y.1, ?_, Fin.ext (bitsToNat_natToBits y.2)⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        dsimp only [bxOf]; rw [bitsToNat_natToBits y.2, ← hsub, hy, hsub]; exact hx₀_eq
      · intro x _; rw [natToBits_bitsToNat]
    rw [hre]; exact (ctx.hjUnm_bounds v x₀).2.2

/-! Frozen bounds and contiguous tether slices -/

private noncomputable def outWidth_out (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) : ℕ :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin ctx.E_out => ctx.src_out e' = v'), ctx.width_out e' x'

private noncomputable def inWidth_out (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) : ℕ :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin ctx.E_out => ctx.dst_out e' = v'),
    ctx.width_out e' (xorVec x' (ctx.shift_out e'))

private lemma outWidth_out_eq_sum_atom (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    ctx.outWidth_out v' x' =
      ∑ ao ∈ Finset.univ.filter (fun ao : ctx.AtomWire => ctx.atomWSrc ao = (v', x')), ctx.atomWWidth ao := by
  unfold outWidth_out width_out concatWidth
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨e', ao⟩ hp
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ hp.2.2.2⟩
    dsimp only [atomWSrc, src_out] at hp ⊢
    rw [← hp.1.2, ← hp.2.2.1, Equiv.symm_apply_apply]
  · intro ⟨e₁, ao₁⟩ h₁ ⟨e₂, ao₂⟩ h₂ ha
    dsimp only at ha; subst ha
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at h₁ h₂
    exact Sigma.ext (h₁.2.2.1.symm.trans h₂.2.2.1) (heq_of_eq rfl)
  · intro ao hao
    have hs := (Finset.mem_filter.mp hao).2
    refine ⟨⟨ctx.hostEquiv (ctx.atomWHost ao), ao⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by dsimp only [src_out]; rw [Equiv.symm_apply_apply]; exact congrArg Prod.fst hs⟩,
      ⟨Finset.mem_univ _, rfl, congrArg Prod.snd hs⟩⟩

private lemma inWidth_out_eq_sum_atom (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    ctx.inWidth_out v' x' =
      ∑ ao ∈ Finset.univ.filter (fun ao : ctx.AtomWire => ctx.atomWDst ao = (v', x')), ctx.atomWWidth ao := by
  unfold inWidth_out width_out concatWidth
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨e', ao⟩ hp
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · dsimp only [atomWDst, dst_out] at hp ⊢
      rw [← hp.1.2, ← hp.2.2.1, Equiv.symm_apply_apply]
    · dsimp only [atomWDst, shift_out] at hp ⊢
      rw [hp.2.2.2, ← hp.2.2.1, Equiv.symm_apply_apply, xorVec_invol]
  · intro ⟨e₁, ao₁⟩ h₁ ⟨e₂, ao₂⟩ h₂ ha
    dsimp only at ha; subst ha
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at h₁ h₂
    exact Sigma.ext (h₁.2.2.1.symm.trans h₂.2.2.1) (heq_of_eq rfl)
  · intro ao hao
    have hd := (Finset.mem_filter.mp hao).2
    refine ⟨⟨ctx.hostEquiv (ctx.atomWHost ao), ao⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, by dsimp only [dst_out]; rw [Equiv.symm_apply_apply]; exact congrArg Prod.fst hd⟩,
      ⟨Finset.mem_univ _, rfl, ?_⟩⟩
    dsimp only [shift_out]; rw [Equiv.symm_apply_apply]
    have hx2 : xorVec (ctx.atomWSrcBlk ao) (ctx.hostShift (ctx.atomWHost ao)) = x' := congrArg Prod.snd hd
    rw [← hx2, xorVec_invol]

private lemma atomWHost_ne_tethEdge_of_nonTeth (ao : ctx.AtomWire) (hnt : ∀ T, ao ≠ .tethW T)
    (d : ctx.TethData) : ctx.atomWHost ao ≠ .tethEdge d := by
  cases ao with
  | tethW T => exact absurd rfl (hnt T)
  | unitW ud =>
    rcases ud with ⟨⟨U, st⟩, hval⟩
    dsimp only [atomWHost]
    cases st <;> intro h <;> cases h
  | inRowRootW _ _ _ _ | inRowTreeW _ _ _ _ _ | inRowAttW _ _ _ _ | rotIntW _ _ _
  | outRowAttW _ _ _ _ | outRowTreeW _ _ _ _ _ | outRowRootW _ _ _ _ => intro h; cases h

private lemma frozen_load_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool)
    (hf : ctx.isFrozen_out v' = true) :
    (∑ vx ∈ Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x')),
      ctx.loadNat vx.1.1 vx.1.2) ≤ 2 * ctx.F * ctx.S_scale * ctx.B := by
  set grp := Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x'))
  set v := (ctx.posEquiv.symm v').1; set ls := (ctx.posEquiv.symm v').2
  have hv_eq : ctx.encPos v ls = v' := ctx.posEquiv.apply_symm_apply v'
  have hvf : ctx.isFrozen v = true := by
    have := ctx.isFrozen_out_encPos v ls; rw [hv_eq, hf] at this; exact this.symm
  cases hls : ls <;> try {
    have hemp : grp = ∅ := by
      ext vx; simp only [grp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hpos; dsimp only [frozenPos_out] at hpos; rw [← hv_eq, hls] at hpos
      cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hpos).1)).2
    rw [hemp]; simp }
  rename_i sl
  rw [hls] at hv_eq
  have hre : (∑ vx ∈ grp, ctx.loadNat vx.1.1 vx.1.2) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.colSlotOf v x = sl ∧ ctx.xOutOf x = x'),
        ctx.loadNat v x := by
    refine Finset.sum_bij (fun vx _ => vx.1.2) ?_ ?_ ?_ ?_
    · intro vx hvx
      have hpos := (Finset.mem_filter.mp hvx).2
      dsimp only [frozenPos_out] at hpos; rw [← hv_eq] at hpos
      have hp1 := ctx.posEquiv.injective (Prod.mk.inj hpos).1
      have hv1 : vx.1.1 = v := (Prod.mk.inj hp1).1
      have hsl1 : ctx.colSlotOf vx.1.1 vx.1.2 = sl := by have := (Prod.mk.inj hp1).2; injection this
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1 ▸ hsl1, (Prod.mk.inj hpos).2⟩
    · intro vx₁ hvx₁ vx₂ hvx₂ hx
      have hpos₁ := (Finset.mem_filter.mp hvx₁).2; have hpos₂ := (Finset.mem_filter.mp hvx₂).2
      have hv₁ : vx₁.1.1 = v := by
        dsimp only [frozenPos_out] at hpos₁; rw [← hv_eq] at hpos₁
        exact (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hpos₁).1)).1
      have hv₂ : vx₂.1.1 = v := by
        dsimp only [frozenPos_out] at hpos₂; rw [← hv_eq] at hpos₂
        exact (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hpos₂).1)).1
      exact Subtype.ext (Prod.ext (hv₁.trans hv₂.symm) hx)
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      refine ⟨⟨(v, x), hvf⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext (by dsimp only [frozenPos_out]; rw [hx'.2.1, hv_eq]) hx'.2.2⟩
    · intro vx hvx
      have hpos := (Finset.mem_filter.mp hvx).2
      dsimp only [frozenPos_out] at hpos; rw [← hv_eq] at hpos
      have hv1 : vx.1.1 = v := (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hpos).1)).1
      rw [hv1]
  rw [hre]; exact ctx.sum_loadNat_colSlot_le v sl x'

private lemma frozen_width_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool)
    (hf : ctx.isFrozen_out v' = true) :
    let grp := Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x'))
    ctx.outWidth_out v' x' + ctx.inWidth_out v' x' ≤
      ∑ vx ∈ grp,
        ((∑ e ∈ Finset.univ.filter (fun e => ctx.isTether e = true ∧ ctx.src e = vx.1.1), ctx.width e vx.1.2) +
         (∑ e ∈ Finset.univ.filter (fun e => ctx.isTether e = true ∧ ctx.dst e = vx.1.1),
           ctx.width e (xorVec vx.1.2 (ctx.shift e)))) := by
  intro grp
  have hf_teth_src : ∀ ao : ctx.AtomWire, ctx.atomWSrc ao = (v', x') →
      ∃ (T : ctx.TethInst) (hsf : ctx.isFrozen (ctx.src T.1.1) = true), ao = .tethW T := by
    intro ao hao
    have hfsrc : ctx.isFrozen_out (ctx.hostSrc (ctx.atomWHost ao)) = true := by
      have h1 : ctx.hostSrc (ctx.atomWHost ao) = v' := congrArg Prod.fst hao; rwa [h1]
    by_cases hT : ∃ T, ao = .tethW T
    · rcases hT with ⟨T, rfl⟩
      by_cases hsf : ctx.isFrozen (ctx.src T.1.1) = true
      · exact ⟨T, hsf, rfl⟩
      · exfalso
        have hsfF : ctx.isFrozen (ctx.src T.1.1) = false := Bool.eq_false_iff.mpr hsf
        have heq := ((ctx.tethW_ends_eq T).2 hsfF).1; rw [hao] at heq
        have horg : ctx.originPos v' = ctx.src T.1.1 := by
          have hv1 : v' = (ctx.cellOfIn (ctx.src T.1.1) T.1.2).1 := congrArg Prod.fst heq
          rw [hv1]; exact (ctx.cellOfIn_origin_and_blk _ _).1
        dsimp only [isFrozen_out] at hf; rw [horg, hsfF] at hf; cases hf
    · exfalso
      have h2 := (ctx.host_isFrozen_src_dst_nonTeth _ (ctx.atomWHost_ne_tethEdge_of_nonTeth ao fun T h => hT ⟨T, h⟩)).1
      rw [hfsrc] at h2; cases h2
  have hf_teth_dst : ∀ ao : ctx.AtomWire, ctx.atomWDst ao = (v', x') →
      ∃ (T : ctx.TethInst) (hdf : ctx.isFrozen (ctx.dst T.1.1) = true), ao = .tethW T := by
    intro ao hao
    have hfdst : ctx.isFrozen_out (ctx.hostDst (ctx.atomWHost ao)) = true := by
      have h1 : ctx.hostDst (ctx.atomWHost ao) = v' := congrArg Prod.fst hao; rwa [h1]
    by_cases hT : ∃ T, ao = .tethW T
    · rcases hT with ⟨T, rfl⟩
      by_cases hsf : ctx.isFrozen (ctx.src T.1.1) = true
      · exfalso
        have hdf : ctx.isFrozen (ctx.dst T.1.1) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF T.1.1 ⟨hsf, h⟩
        have heq := ((ctx.tethW_ends_eq T).1 hsf).2; rw [hao] at heq
        have horg : ctx.originPos v' = ctx.dst T.1.1 := by
          have hv1 : v' = (ctx.cellOfIn (ctx.dst T.1.1) (xorVec T.1.2 (ctx.shift T.1.1))).1 := congrArg Prod.fst heq
          rw [hv1]; exact (ctx.cellOfIn_origin_and_blk _ _).1
        dsimp only [isFrozen_out] at hf; rw [horg, hdf] at hf; cases hf
      · have hsfF : ctx.isFrozen (ctx.src T.1.1) = false := Bool.eq_false_iff.mpr hsf
        have hdf : ctx.isFrozen (ctx.dst T.1.1) = true := by
          rcases ctx.isTether_ends T.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [hsfF] at h1; cases h1
          · exact h2
        exact ⟨T, hdf, rfl⟩
    · exfalso
      have h2 := (ctx.host_isFrozen_src_dst_nonTeth _ (ctx.atomWHost_ne_tethEdge_of_nonTeth ao fun T h => hT ⟨T, h⟩)).2
      rw [hfdst] at h2; cases h2
  rw [ctx.outWidth_out_eq_sum_atom, ctx.inWidth_out_eq_sum_atom, Finset.sum_add_distrib]
  refine Nat.add_le_add ?_ ?_
  · rw [Finset.sum_sigma']
    set S_src := Finset.univ.filter (fun ao : ctx.AtomWire => ctx.atomWSrc ao = (v', x'))
    set T_src := grp.sigma (fun vx => Finset.univ.filter (fun e => ctx.isTether e = true ∧ ctx.src e = vx.1.1))
    set T_pos := T_src.filter (fun q => 0 < ctx.width q.2 q.1.1.2)
    have hbij : (∑ q ∈ T_pos, ctx.width q.2 q.1.1.2) = ∑ ao ∈ S_src, ctx.atomWWidth ao := by
      refine Finset.sum_bij (fun q hq =>
        have hmem := Finset.mem_filter.mp hq
        have ht := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem.1).2).2.1
        .tethW ⟨(q.2, q.1.1.2), ht, hmem.2⟩) ?_ ?_ ?_ ?_
      · intro q hq
        have hmem := Finset.mem_filter.mp hq
        have hsig := Finset.mem_sigma.mp hmem.1
        have hgrp := (Finset.mem_filter.mp hsig.1).2
        have hts := (Finset.mem_filter.mp hsig.2).2
        have hsf : ctx.isFrozen (ctx.src q.2) = true := hts.2.symm ▸ q.1.2
        have hpos := ((ctx.tethW_ends_eq ⟨(q.2, q.1.1.2), hts.1, hmem.2⟩).1 hsf).1
        have hfv : (⟨(ctx.src q.2, q.1.1.2), hsf⟩ : ctx.FrozenOcc) = q.1 :=
          Subtype.ext (Prod.ext hts.2 rfl)
        rw [hfv, hgrp] at hpos
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hsig₁ := Finset.mem_sigma.mp (Finset.mem_filter.mp hq₁).1
        have hsig₂ := Finset.mem_sigma.mp (Finset.mem_filter.mp hq₂).1
        have hsrc₁ := (Finset.mem_filter.mp hsig₁.2).2.2
        have hsrc₂ := (Finset.mem_filter.mp hsig₂.2).2.2
        injection heq with hT
        have hpair : (q₁.2, q₁.1.1.2) = (q₂.2, q₂.1.1.2) := congrArg Subtype.val hT
        have he : q₁.2 = q₂.2 := (Prod.mk.inj hpair).1
        have hx : q₁.1.1.2 = q₂.1.1.2 := (Prod.mk.inj hpair).2
        have hv : q₁.1.1.1 = q₂.1.1.1 := hsrc₁.symm.trans ((congrArg ctx.src he).trans hsrc₂)
        have hq1 : q₁.1 = q₂.1 := Subtype.ext (Prod.ext hv hx)
        cases q₁; cases q₂; dsimp only at hq1 he; subst hq1; subst he; rfl
      · intro ao hao
        rcases hf_teth_src ao (Finset.mem_filter.mp hao).2 with ⟨T, hsf, rfl⟩
        have hpos := ((ctx.tethW_ends_eq T).1 hsf).1
        rw [(Finset.mem_filter.mp hao).2] at hpos
        refine ⟨⟨⟨(ctx.src T.1.1, T.1.2), hsf⟩, T.1.1⟩, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨⟨Finset.mem_univ _, hpos.symm⟩, Finset.mem_univ _, T.2.1, rfl⟩, T.2.2⟩
        · rfl
      · intro q hq; rfl
    rw [← hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  · rw [Finset.sum_sigma']
    set S_dst := Finset.univ.filter (fun ao : ctx.AtomWire => ctx.atomWDst ao = (v', x'))
    set T_dst := grp.sigma (fun vx => Finset.univ.filter (fun e => ctx.isTether e = true ∧ ctx.dst e = vx.1.1))
    set T_pos := T_dst.filter (fun q => 0 < ctx.width q.2 (xorVec q.1.1.2 (ctx.shift q.2)))
    have hbij : (∑ q ∈ T_pos, ctx.width q.2 (xorVec q.1.1.2 (ctx.shift q.2))) =
        ∑ ao ∈ S_dst, ctx.atomWWidth ao := by
      refine Finset.sum_bij (fun q hq =>
        have hmem := Finset.mem_filter.mp hq
        have ht := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem.1).2).2.1
        .tethW ⟨(q.2, xorVec q.1.1.2 (ctx.shift q.2)), ht, hmem.2⟩) ?_ ?_ ?_ ?_
      · intro q hq
        have hmem := Finset.mem_filter.mp hq
        have hsig := Finset.mem_sigma.mp hmem.1
        have hgrp := (Finset.mem_filter.mp hsig.1).2
        have hts := (Finset.mem_filter.mp hsig.2).2
        have hdf : ctx.isFrozen (ctx.dst q.2) = true := hts.2.symm ▸ q.1.2
        have hsfF : ctx.isFrozen (ctx.src q.2) = false :=
          Bool.eq_false_iff.mpr fun h => ctx.hNoFF q.2 ⟨h, hdf⟩
        have hpos := ((ctx.tethW_ends_eq ⟨(q.2, xorVec q.1.1.2 (ctx.shift q.2)), hts.1, hmem.2⟩).2 hsfF).2
        have hfv : (⟨(ctx.dst q.2, xorVec (xorVec q.1.1.2 (ctx.shift q.2)) (ctx.shift q.2)),
            hdf⟩ : ctx.FrozenOcc) = q.1 :=
          Subtype.ext (Prod.ext hts.2 (xorVec_invol _ _))
        rw [hfv, hgrp] at hpos
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hsig₁ := Finset.mem_sigma.mp (Finset.mem_filter.mp hq₁).1
        have hsig₂ := Finset.mem_sigma.mp (Finset.mem_filter.mp hq₂).1
        have hdst₁ := (Finset.mem_filter.mp hsig₁.2).2.2
        have hdst₂ := (Finset.mem_filter.mp hsig₂.2).2.2
        injection heq with hT
        have hpair : (q₁.2, xorVec q₁.1.1.2 (ctx.shift q₁.2)) =
            (q₂.2, xorVec q₂.1.1.2 (ctx.shift q₂.2)) := congrArg Subtype.val hT
        have he : q₁.2 = q₂.2 := (Prod.mk.inj hpair).1
        have hx : q₁.1.1.2 = q₂.1.1.2 := by
          have hx' := (Prod.mk.inj hpair).2
          rw [← xorVec_invol q₁.1.1.2 (ctx.shift q₁.2), ← xorVec_invol q₂.1.1.2 (ctx.shift q₂.2), hx', he]
        have hv : q₁.1.1.1 = q₂.1.1.1 := hdst₁.symm.trans ((congrArg ctx.dst he).trans hdst₂)
        have hq1 : q₁.1 = q₂.1 := Subtype.ext (Prod.ext hv hx)
        cases q₁; cases q₂; dsimp only at hq1 he; subst hq1; subst he; rfl
      · intro ao hao
        rcases hf_teth_dst ao (Finset.mem_filter.mp hao).2 with ⟨T, hdf, rfl⟩
        have hsfF : ctx.isFrozen (ctx.src T.1.1) = false :=
          Bool.eq_false_iff.mpr fun h => ctx.hNoFF T.1.1 ⟨h, hdf⟩
        have hpos := ((ctx.tethW_ends_eq T).2 hsfF).2
        rw [(Finset.mem_filter.mp hao).2] at hpos
        refine ⟨⟨⟨(ctx.dst T.1.1, xorVec T.1.2 (ctx.shift T.1.1)), hdf⟩, T.1.1⟩, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨⟨Finset.mem_univ _, hpos.symm⟩, Finset.mem_univ _, T.2.1, rfl⟩, ?_⟩
          rw [xorVec_invol]; exact T.2.2
        · apply congrArg AtomWireRaw.tethW; apply Subtype.ext; exact Prod.ext rfl (xorVec_invol _ _)
      · intro q hq; rfl
    rw [← hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

private lemma tetherOut_slice_spec (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool)
    (vx : ctx.FrozenOcc) (hvx : ctx.frozenPos_out vx = (v', x'))
    (e : Fin ctx.E) (he : ctx.src e = vx.1.1) (bit : Fin (ctx.width e vx.1.2)) :
    let sl := ctx.tetherOutSlice vx e he
    Sum.casesOn (motive := fun _ => Prop) (ctx.tetherOut v' x' vx hvx e he bit)
      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1) := by
  dsimp only [tetherOut, tetherOutSlice]
  have hw : 0 < ctx.width e vx.1.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
  rw [dif_pos hw]
  have hsf : ctx.isFrozen (ctx.src e) = true := he.symm ▸ vx.2
  have hdf : ctx.isFrozen (ctx.dst e) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF e ⟨hsf, h⟩
  have hteth : ctx.isTether e = true := by simp [isTether, hsf, hdf]
  exact ctx.outPortOfAtom_spec v' x' (.tethW ⟨(e, vx.1.2), hteth, hw⟩) _ bit

private lemma tetherIn_slice_spec (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool)
    (vx : ctx.FrozenOcc) (hvx : ctx.frozenPos_out vx = (v', x'))
    (e : Fin ctx.E) (he : ctx.dst e = vx.1.1) (bit : Fin (ctx.width e (xorVec vx.1.2 (ctx.shift e)))) :
    let sl := ctx.tetherInSlice vx e he
    Sum.casesOn (motive := fun _ => Prop) (ctx.tetherIn v' x' vx hvx e he bit)
      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1) := by
  dsimp only [tetherIn, tetherInSlice]
  have hw : 0 < ctx.width e (xorVec vx.1.2 (ctx.shift e)) := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
  rw [dif_pos hw]
  have hdf : ctx.isFrozen (ctx.dst e) = true := he.symm ▸ vx.2
  have hsf : ctx.isFrozen (ctx.src e) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF e ⟨h, hdf⟩
  have hteth : ctx.isTether e = true := by simp [isTether, hsf, hdf]
  exact ctx.outPortOfAtom_spec v' x' (.tethW ⟨(e, xorVec vx.1.2 (ctx.shift e)), hteth, hw⟩) _ bit

/-! ## Section 4c: Active Cell Bounds, Fanout `≤ 2`, Attachment Soundness & Uniqueness -/

private lemma card_mul_u_le_to_div {n K : ℕ} (h : n * ctx.u ≤ K * ctx.B) :
    n ≤ 2 * K * (ctx.B / ctx.u) := by
  have hu1 : 0 < ctx.u := ctx.hu1
  have hq : 1 ≤ ctx.B / ctx.u := (Nat.le_div_iff_mul_le hu1).mpr (by simpa using ctx.huB)
  have hB : ctx.B < 2 * (ctx.B / ctx.u) * ctx.u := by
    have hmod : ctx.B % ctx.u < ctx.u := Nat.mod_lt _ hu1
    have hdm : ctx.u * (ctx.B / ctx.u) + ctx.B % ctx.u = ctx.B := Nat.div_add_mod ctx.B ctx.u
    nlinarith
  have h1 : n * ctx.u ≤ 2 * K * (ctx.B / ctx.u) * ctx.u := by
    have h2 : K * ctx.B ≤ K * (2 * (ctx.B / ctx.u) * ctx.u) := Nat.mul_le_mul_left K (le_of_lt hB)
    linarith
  exact Nat.le_of_mul_le_mul_right h1 hu1

private lemma bxOf_inj {x₁ x₂ : Fin ctx.μ → Bool} (h : ctx.bxOf x₁ = ctx.bxOf x₂) : x₁ = x₂ := by
  have hf : (⟨ctx.θ (bitsToNat x₁) % 2 ^ ctx.μ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ ctx.μ)) =
      ⟨ctx.θ (bitsToNat x₂) % 2 ^ ctx.μ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :=
    Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (ctx.bxOf_lt x₁), Nat.mod_eq_of_lt (ctx.bxOf_lt x₂)]; exact h)
  have hfin : (⟨bitsToNat x₁, bitsToNat_lt x₁⟩ : Fin (2 ^ ctx.μ)) = ⟨bitsToNat x₂, bitsToNat_lt x₂⟩ :=
    ctx.hθ_bij.1 hf
  have hbn : bitsToNat x₁ = bitsToNat x₂ := congrArg Fin.val hfin
  rw [← natToBits_bitsToNat x₁, ← natToBits_bitsToNat x₂, hbn]

private lemma bxOf_eq_of_mod_xOut {x₁ x₂ : Fin ctx.μ → Bool}
    (hmod : ctx.bxOf x₁ % ctx.r = ctx.bxOf x₂ % ctx.r)
    (hxout : ctx.xOutOf x₁ = ctx.xOutOf x₂) : ctx.bxOf x₁ = ctx.bxOf x₂ := by
  have hsh : ctx.bxOf x₁ / ctx.r = ctx.bxOf x₂ / ctx.r := by
    have hlt1 : ctx.bxOf x₁ >>> ctx.ϱ < 2 ^ ctx.μ_out := by
      rw [Nat.shiftRight_eq_div_pow]; refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_add, Nat.add_sub_cancel' ctx.hϱμ]; exact ctx.bxOf_lt x₁
    have hlt2 : ctx.bxOf x₂ >>> ctx.ϱ < 2 ^ ctx.μ_out := by
      rw [Nat.shiftRight_eq_div_pow]; refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_add, Nat.add_sub_cancel' ctx.hϱμ]; exact ctx.bxOf_lt x₂
    have h1 : bitsToNat (ctx.xOutOf x₁) = ctx.bxOf x₁ >>> ctx.ϱ := bitsToNat_natToBits hlt1
    have h2 : bitsToNat (ctx.xOutOf x₂) = ctx.bxOf x₂ >>> ctx.ϱ := bitsToNat_natToBits hlt2
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← h1, ← h2, hxout]
  rw [← Nat.div_add_mod (ctx.bxOf x₁) ctx.r, ← Nat.div_add_mod (ctx.bxOf x₂) ctx.r, hsh, hmod]

private lemma active_partition (v₀ : Fin ctx.H) (x₀ : Fin ctx.μ → Bool) (hf : ctx.isFrozen v₀ = false) :
    ctx.isFrozen_out (ctx.cellOfIn v₀ x₀).1 = false ∧
    ∃! q : Fin (ctx.cellNumIn (ctx.cellOfIn v₀ x₀).1 (ctx.cellOfIn v₀ x₀).2),
      ctx.cellInList (ctx.cellOfIn v₀ x₀).1 (ctx.cellOfIn v₀ x₀).2 q = (v₀, x₀) := by
  constructor
  · dsimp only [isFrozen_out]; rw [(ctx.cellOfIn_origin_and_blk v₀ x₀).1]; exact hf
  · let mem0 : ctx.CellMember (ctx.cellOfIn v₀ x₀).1 (ctx.cellOfIn v₀ x₀).2 := ⟨(v₀, x₀), hf, rfl⟩
    refine ⟨Fintype.equivFin _ mem0, ?_, ?_⟩
    · dsimp only [cellInList]; rw [Equiv.symm_apply_apply]
    · intro q hq
      apply (Fintype.equivFin _).symm.injective
      rw [Equiv.symm_apply_apply]; exact Subtype.ext hq

private lemma active_cell_member_props (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (q : Fin (ctx.cellNumIn v' x')) :
    let vx := ctx.cellInList v' x' q
    ctx.isFrozen vx.1 = false ∧ ctx.cellOfIn vx.1 vx.2 = (v', x') ∧
    ctx.originPos v' = vx.1 ∧ x' = ctx.xOutOf vx.2 := by
  let mem := (Fintype.equivFin (ctx.CellMember v' x')).symm q
  have h1 := mem.2.1; have h2 := mem.2.2
  have hob := ctx.cellOfIn_origin_and_blk mem.1.1 mem.1.2
  rw [h2] at hob
  exact ⟨h1, h2, hob.1, hob.2⟩

private lemma active_cell_load_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) :
    (∑ q : Fin (ctx.cellNumIn v' x'),
      ctx.loadNat (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2) ≤
      3 * ctx.F * ctx.S_scale * ctx.B := by
  have hre0 : (∑ q : Fin (ctx.cellNumIn v' x'),
      ctx.loadNat (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2) =
      ∑ mem : ctx.CellMember v' x', ctx.loadNat mem.1.1 mem.1.2 :=
    Fintype.sum_equiv (Fintype.equivFin (ctx.CellMember v' x')).symm _ _ fun _ => rfl
  rw [hre0]
  set v := (ctx.posEquiv.symm v').1; set ls := (ctx.posEquiv.symm v').2
  have hv_eq : ctx.encPos v ls = v' := ctx.posEquiv.apply_symm_apply v'
  have h1F : 1 ≤ ctx.F := by have := ctx.hfExp1; exact Nat.one_le_two_pow
  have hcell_eq : ∀ mem : ctx.CellMember v' x',
      ctx.cellOfIn mem.1.1 mem.1.2 = (ctx.encPos v ls, x') := fun mem =>
    mem.2.2.trans (Prod.ext hv_eq.symm rfl)
  have hmem_vx : ∀ mem : ctx.CellMember v' x', mem.1.1 = v ∧ ctx.xOutOf mem.1.2 = x' := by
    intro mem
    have hob := ctx.cellOfIn_origin_and_blk mem.1.1 mem.1.2
    rw [hcell_eq mem, ctx.originPos_encPos] at hob
    exact ⟨hob.1.symm, hob.2.symm⟩
  cases hls : ls with
  | colSlot sl =>
    have hmem_col : ∀ mem : ctx.CellMember v' x',
        mem.1.1 = v ∧ ctx.colSlotOf v mem.1.2 = sl ∧ ctx.xOutOf mem.1.2 = x' := by
      intro mem
      have hvx := hmem_vx mem
      have hcell := hcell_eq mem; rw [hls] at hcell
      unfold cellOfIn at hcell; dsimp only at hcell
      rw [if_neg (by rw [mem.2.1]; decide)] at hcell
      split_ifs at hcell with hz hg
      · exfalso; cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
      · exfalso; cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
      · have hs := (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
        injection hs with hsl'; exact ⟨hvx.1, hvx.1 ▸ hsl', hvx.2⟩
    set S := Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.colSlotOf v x = sl ∧ ctx.xOutOf x = x')
    have hle : (∑ mem : ctx.CellMember v' x', ctx.loadNat mem.1.1 mem.1.2) ≤ ∑ x ∈ S, ctx.loadNat v x := by
      have h1 : (∑ mem : ctx.CellMember v' x', ctx.loadNat mem.1.1 mem.1.2) =
          ∑ mem : ctx.CellMember v' x', ctx.loadNat v mem.1.2 :=
        Finset.sum_congr rfl fun mem _ => by rw [(hmem_col mem).1]
      rw [h1]
      have hinj : Function.Injective (fun mem : ctx.CellMember v' x' => mem.1.2) := fun m₁ m₂ hx =>
        Subtype.ext (Prod.ext ((hmem_col m₁).1.trans (hmem_col m₂).1.symm) hx)
      rw [← Finset.sum_image (f := fun x => ctx.loadNat v x) (s := Finset.univ)
            (g := fun mem : ctx.CellMember v' x' => mem.1.2) (fun a _ b _ h => hinj h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => Nat.zero_le _)
      rcases Finset.mem_image.mp hx with ⟨mem, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_col mem).2⟩
    have h2 := ctx.sum_loadNat_colSlot_le v sl x'
    have h3 : 2 * ctx.F * ctx.S_scale * ctx.B ≤ 3 * ctx.F * ctx.S_scale * ctx.B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    exact le_trans hle (le_trans h2 h3)
  | zeroAct i' =>
    have hmem_z : ∀ mem : ctx.CellMember v' x',
        mem.1.1 = v ∧ ctx.bxOf mem.1.2 % ctx.r = i'.1 ∧ ctx.xOutOf mem.1.2 = x' := by
      intro mem
      have hvx := hmem_vx mem
      have hcell := hcell_eq mem; rw [hls] at hcell
      unfold cellOfIn at hcell; dsimp only at hcell
      rw [if_neg (by rw [mem.2.1]; decide)] at hcell
      split_ifs at hcell with hz hg
      · have hs := (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
        injection hs with hi; exact ⟨hvx.1, congrArg Fin.val hi, hvx.2⟩
      · exfalso; cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
      · exfalso; cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
    have hcard : Fintype.card (ctx.CellMember v' x') ≤ 1 := by
      rw [Fintype.card_le_one_iff]; intro m₁ m₂
      have hm1 := hmem_z m₁; have hm2 := hmem_z m₂
      exact Subtype.ext (Prod.ext (hm1.1.trans hm2.1.symm)
        (ctx.bxOf_inj (ctx.bxOf_eq_of_mod_xOut (hm1.2.1.trans hm2.2.1.symm) (hm1.2.2.trans hm2.2.2.symm))))
    calc (∑ mem : ctx.CellMember v' x', ctx.loadNat mem.1.1 mem.1.2)
        ≤ ∑ _mem : ctx.CellMember v' x', ctx.S_scale * ctx.B := Finset.sum_le_sum fun mem _ => ctx.hLoadCap _ _
      _ = Fintype.card (ctx.CellMember v' x') * (ctx.S_scale * ctx.B) := by simp
      _ ≤ 1 * (ctx.S_scale * ctx.B) := Nat.mul_le_mul_right _ hcard
      _ ≤ 3 * ctx.F * ctx.S_scale * ctx.B := by
          have : ctx.S_scale * ctx.B ≤ (3 * ctx.F) * (ctx.S_scale * ctx.B) :=
            Nat.le_mul_of_pos_left _ (by omega)
          linarith
  | inTerm p_lo a =>
    by_cases hne : Nonempty (ctx.CellMember v' x')
    · have hmem_in : ∀ mem : ctx.CellMember v' x',
          mem.1.1 = v ∧ ctx.isGoodAt v p_lo x' ∧
          ctx.bxOf mem.1.2 >>> ctx.eV v = ctx.pFullOf v x' p_lo.1 := by
        intro mem
        have hvx := hmem_vx mem
        have hcell := hcell_eq mem; rw [hls] at hcell
        unfold cellOfIn at hcell; dsimp only at hcell
        rw [if_neg (by rw [mem.2.1]; decide)] at hcell
        split_ifs at hcell with hz hg
        · exfalso; cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
        · have hs := (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
          injection hs with hp _
          have hp_val : (ctx.bxOf mem.1.2 >>> ctx.eV v) % 2 ^ ctx.jV v = p_lo.1 := by
            rw [← hvx.1]; exact congrArg Fin.val hp
          have hsh : ctx.bxOf mem.1.2 >>> ctx.eV v = ctx.pFullOf v x' p_lo.1 :=
            (ctx.pFullOf_eq_bx_shift v mem.1.2).symm.trans (by rw [hvx.2, hp_val])
          have hga : ctx.isGoodAt v p_lo x' :=
            ⟨hvx.1 ▸ mem.2.1, hp_val ▸ Nat.mod_lt _ (Nat.two_pow_pos _), by rw [← hsh, ← hvx.1]; exact hg⟩
          exact ⟨hvx.1, hga, hsh⟩
        · exfalso; cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
      rcases hne with ⟨mem0⟩
      have hga := (hmem_in mem0).2.1
      set S := Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.bxOf x >>> ctx.eV v = ctx.pFullOf v x' p_lo.1)
      have hle : (∑ mem : ctx.CellMember v' x', ctx.loadNat mem.1.1 mem.1.2) ≤ ∑ x ∈ S, ctx.loadNat v x := by
        have h1 : (∑ mem : ctx.CellMember v' x', ctx.loadNat mem.1.1 mem.1.2) =
            ∑ mem : ctx.CellMember v' x', ctx.loadNat v mem.1.2 :=
          Finset.sum_congr rfl fun mem _ => by rw [(hmem_in mem).1]
        rw [h1]
        have hinj : Function.Injective (fun mem : ctx.CellMember v' x' => mem.1.2) := fun m₁ m₂ hx =>
          Subtype.ext (Prod.ext ((hmem_in m₁).1.trans (hmem_in m₂).1.symm) hx)
        rw [← Finset.sum_image (f := fun x => ctx.loadNat v x) (s := Finset.univ)
              (g := fun mem : ctx.CellMember v' x' => mem.1.2) (fun a _ b _ h => hinj h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => Nat.zero_le _)
        rcases Finset.mem_image.mp hx with ⟨mem, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_in mem).2.2⟩
      have h2 := ctx.sum_loadNat_goodBase_le v p_lo x' hga
      have h3 : 2 * ctx.F * ctx.S_scale * ctx.B ≤ 3 * ctx.F * ctx.S_scale * ctx.B :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      exact le_trans hle (le_trans h2 h3)
    · have hemp : IsEmpty (ctx.CellMember v' x') := not_nonempty_iff.mp hne
      simp
  | outTerm _ _ | rotVert _ _ | inRowT _ _ _ | outRowT _ _ _ | contUpT _ _ _ | contLoT _ _ _ | badTree _ _ =>
    have hemp : IsEmpty (ctx.CellMember v' x') := ⟨fun mem => by
      have hcell := hcell_eq mem; rw [hls] at hcell
      unfold cellOfIn at hcell; dsimp only at hcell
      rw [if_neg (by rw [mem.2.1]; decide)] at hcell
      split_ifs at hcell <;> cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2⟩
    simp

private lemma active_cell_member_in_out_sum_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) :
    (∑ q : Fin (ctx.cellNumIn v' x'),
      (ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
       ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2)) ≤ 3 * ctx.F * ctx.B := by
  have h1 : ctx.S_scale * (∑ q : Fin (ctx.cellNumIn v' x'),
      (ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
       ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2)) ≤
      ctx.S_scale * (3 * ctx.F * ctx.B) := by
    rw [Finset.mul_sum]
    have hle1 : (∑ q : Fin (ctx.cellNumIn v' x'),
        ctx.S_scale * (ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
          ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2)) ≤
        ∑ q : Fin (ctx.cellNumIn v' x'),
          ctx.loadNat (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 :=
      Finset.sum_le_sum fun q _ => ctx.hActLoad _ _ (ctx.active_cell_member_props v' x' q).1
    have hle2 := ctx.active_cell_load_le v' x'
    linarith
  exact Nat.le_of_mul_le_mul_left h1 ctx.hS1

private lemma sum_actUnits_filter_mul_u_le (v : Fin ctx.H)
    (Sx : Finset (Fin ctx.μ → Bool)) :
    (Finset.univ.filter fun ui : ctx.ActUnit × Bool =>
      ctx.uPos ui.1 ui.2 = v ∧ ctx.uBlk ui.1 ui.2 ∈ Sx).card * ctx.u ≤
      ∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x) := by
  set Uset := Finset.univ.filter fun ui : ctx.ActUnit × Bool =>
    ctx.uPos ui.1 ui.2 = v ∧ ctx.uBlk ui.1 ui.2 ∈ Sx
  set T := Sx.sigma fun x =>
    (Finset.univ.filter fun eb : Fin ctx.E × Bool =>
      ctx.isActEdge eb.1 = true ∧ (if eb.2 then ctx.dst eb.1 = v else ctx.src eb.1 = v)).sigma fun eb =>
      Finset.range (ctx.edgeWidthAt eb.1 eb.2 x / ctx.u)
  have hle_card : Uset.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun ui => ⟨ctx.uBlk ui.1 ui.2, ⟨(ui.1.1.1, ui.2), ui.1.1.2.2.1⟩⟩) ?_ ?_
    · intro ui hui
      have hp := (Finset.mem_filter.mp hui).2
      rw [Finset.mem_coe]
      simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and]
      refine ⟨hp.2, ⟨ui.1.2.1, ?_⟩, ?_⟩
      · cases h2 : ui.2 <;> simpa [uPos, h2] using hp.1
      · cases h2 : ui.2
        · simpa [uBlk, edgeWidthAt, h2] using ui.1.2.2
        · dsimp only [uBlk, edgeWidthAt]; simp only [↓reduceIte, xorVec_invol]; exact ui.1.2.2
    · intro ui₁ _ ui₂ _ heq
      have hblk : ctx.uBlk ui₁.1 ui₁.2 = ctx.uBlk ui₂.1 ui₂.2 := congrArg Sigma.fst heq
      have hrest := eq_of_heq (Sigma.mk.inj heq).2
      have heb : (ui₁.1.1.1, ui₁.2) = (ui₂.1.1.1, ui₂.2) := congrArg Sigma.fst hrest
      have hch : ui₁.1.1.2.2.1 = ui₂.1.1.2.2.1 := eq_of_heq (Sigma.mk.inj hrest).2
      have he : ui₁.1.1.1 = ui₂.1.1.1 := (Prod.mk.inj heb).1
      have hb : ui₁.2 = ui₂.2 := (Prod.mk.inj heb).2
      have hx : ui₁.1.1.2.1 = ui₂.1.1.2.1 := by
        cases hb1 : ui₁.2 <;> rw [hb1] at hb <;> rw [hb1, ← hb] at hblk
        · exact hblk
        · dsimp only [uBlk] at hblk; simp only [↓reduceIte] at hblk
          rw [← xorVec_invol ui₁.1.1.2.1 (ctx.shift ui₁.1.1.1),
              ← xorVec_invol ui₂.1.1.2.1 (ctx.shift ui₂.1.1.1), hblk, he]
      exact Prod.ext (Subtype.ext (Prod.ext he (Prod.ext hx (Fin.ext hch)))) hb
  have hT_mul : T.card * ctx.u ≤ ∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x) := by
    simp only [T, Finset.card_sigma, Finset.card_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have hsplit : (∑ eb ∈ Finset.univ.filter (fun eb : Fin ctx.E × Bool =>
          ctx.isActEdge eb.1 = true ∧ (if eb.2 then ctx.dst eb.1 = v else ctx.src eb.1 = v)),
          ctx.edgeWidthAt eb.1 eb.2 x / ctx.u * ctx.u) =
        (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true ∧ ctx.src e = v), ctx.width e x) +
        (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true ∧ ctx.dst e = v),
          ctx.width e (xorVec x (ctx.shift e))) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun eb : Fin ctx.E × Bool => eb.2 = false)]
      congr 1
      · refine Finset.sum_bij (fun eb _ => eb.1) ?_ ?_ ?_ ?_
        · intro eb heb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heb ⊢
          rw [heb.2] at heb; exact ⟨heb.1.1, heb.1.2⟩
        · intro eb₁ h₁ eb₂ h₂ heq
          have hb1 := (Finset.mem_filter.mp h₁).2; have hb2 := (Finset.mem_filter.mp h₂).2
          exact Prod.ext heq (hb1.trans hb2.symm)
        · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          refine ⟨(e, false), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte]
          exact ⟨he, trivial⟩
        · intro eb heb
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp heb).1).2
          have hb := (Finset.mem_filter.mp heb).2
          dsimp only [edgeWidthAt]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.div_mul_cancel (ctx.hDiv eb.1 x h1.1)
      · refine Finset.sum_bij (fun eb _ => eb.1) ?_ ?_ ?_ ?_
        · intro eb heb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at heb ⊢
          rw [heb.2] at heb; exact ⟨heb.1.1, heb.1.2⟩
        · intro eb₁ h₁ eb₂ h₂ heq
          have hb1 := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp h₁).2
          have hb2 := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp h₂).2
          exact Prod.ext heq (hb1.trans hb2.symm)
        · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          refine ⟨(e, true), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, Bool.true_eq_false, not_false_eq_true]
          exact ⟨he, trivial⟩
        · intro eb heb
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp heb).1).2
          have hb := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp heb).2
          dsimp only [edgeWidthAt]; rw [hb]; simp only [↓reduceIte]
          exact Nat.div_mul_cancel (ctx.hDiv eb.1 (xorVec x (ctx.shift eb.1)) h1.1)
    rw [hsplit]
    exact Nat.add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by simp_all) (fun _ _ _ => Nat.zero_le _))
      (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by simp_all) (fun _ _ _ => Nat.zero_le _))
  exact le_trans (Nat.mul_le_mul_right _ hle_card) hT_mul

private lemma memActAtt_card_mul_u_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) :
    Fintype.card (ctx.MemActAtt v' x') * ctx.u ≤ 3 * ctx.F * ctx.B := by
  set v := ctx.originPos v'
  set Sx := Finset.univ.image (fun q : Fin (ctx.cellNumIn v' x') => (ctx.cellInList v' x' q).2)
  have hmem_v : ∀ q : Fin (ctx.cellNumIn v' x'), (ctx.cellInList v' x' q).1 = v := fun q =>
    (ctx.active_cell_member_props v' x' q).2.2.1.symm
  have hmem_inj : Function.Injective (fun q : Fin (ctx.cellNumIn v' x') => (ctx.cellInList v' x' q).2) := by
    intro q₁ q₂ hx
    apply (Fintype.equivFin (ctx.CellMember v' x')).symm.injective
    exact Subtype.ext (Prod.ext ((hmem_v q₁).trans (hmem_v q₂).symm) hx)
  have hcard : Fintype.card (ctx.MemActAtt v' x') ≤
      (Finset.univ.filter fun ui : ctx.ActUnit × Bool => ctx.uPos ui.1 ui.2 = v ∧ ctx.uBlk ui.1 ui.2 ∈ Sx).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun ma : ctx.MemActAtt v' x' =>
      let e := ma.1.2.1; let isDst := ma.1.2.2.1; let ch := ma.1.2.2.2
      let x := (ctx.cellInList v' x' ma.1.1).2
      let xSrc := if isDst then xorVec x (ctx.shift e) else x
      (⟨(e, xSrc, ch), ma.2.1, by
        have hch := ma.2.2.2; dsimp only [xSrc, edgeWidthAt] at hch ⊢
        cases h2 : ma.1.2.2.1 <;> rw [h2] at hch <;> simpa [isDst, h2] using hch⟩, isDst)) ?_ ?_
    · intro ma _
      rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have h1 := ma.2.2.1; rw [hmem_v] at h1
        cases h2 : ma.1.2.2.1 <;> simpa [uPos, h2] using h1
      · have hblk : ctx.uBlk (⟨(ma.1.2.1, if ma.1.2.2.1 then xorVec (ctx.cellInList v' x' ma.1.1).2 (ctx.shift ma.1.2.1)
            else (ctx.cellInList v' x' ma.1.1).2, ma.1.2.2.2), ma.2.1,
            by have hch := ma.2.2.2; dsimp only [edgeWidthAt] at hch ⊢; cases h2 : ma.1.2.2.1 <;> rw [h2] at hch <;> simpa [h2] using hch⟩ : ctx.ActUnit)
            ma.1.2.2.1 = (ctx.cellInList v' x' ma.1.1).2 := by
          dsimp only [uBlk]; split_ifs
          · exact xorVec_invol _ _
          · rfl
        rw [hblk]; exact Finset.mem_image.mpr ⟨ma.1.1, Finset.mem_univ _, rfl⟩
    · intro m₁ _ m₂ _ heq
      have hb : m₁.1.2.2.1 = m₂.1.2.2.1 := (Prod.mk.inj heq).2
      have hU := congrArg Subtype.val (Prod.mk.inj heq).1
      have he : m₁.1.2.1 = m₂.1.2.1 := (Prod.mk.inj hU).1
      have hch : m₁.1.2.2.2 = m₂.1.2.2.2 := (Prod.mk.inj (Prod.mk.inj hU).2).2
      have hxSrc : (if m₁.1.2.2.1 then xorVec (ctx.cellInList v' x' m₁.1.1).2 (ctx.shift m₁.1.2.1)
          else (ctx.cellInList v' x' m₁.1.1).2) =
          (if m₂.1.2.2.1 then xorVec (ctx.cellInList v' x' m₂.1.1).2 (ctx.shift m₂.1.2.1)
          else (ctx.cellInList v' x' m₂.1.1).2) := (Prod.mk.inj (Prod.mk.inj hU).2).1
      have hx : (ctx.cellInList v' x' m₁.1.1).2 = (ctx.cellInList v' x' m₂.1.1).2 := by
        cases h1 : m₁.1.2.2.1 <;> rw [h1] at hb <;> rw [h1, ← hb] at hxSrc
        · exact hxSrc
        · simp only [↓reduceIte] at hxSrc
          rw [← xorVec_invol (ctx.cellInList v' x' m₁.1.1).2 (ctx.shift m₁.1.2.1),
              ← xorVec_invol (ctx.cellInList v' x' m₂.1.1).2 (ctx.shift m₂.1.2.1), hxSrc, he]
      have hq : m₁.1.1 = m₂.1.1 := hmem_inj hx
      exact Subtype.ext (Prod.ext hq (Prod.ext he (Prod.ext hb hch)))
  have hsum_eq : (∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x)) =
      ∑ q : Fin (ctx.cellNumIn v' x'),
        (ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
         ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2) := by
    rw [Finset.sum_image (fun a _ b _ h => hmem_inj h)]
    exact Finset.sum_congr rfl fun q _ => by rw [hmem_v q]
  exact le_trans (Nat.mul_le_mul_right _ hcard)
    (le_trans (ctx.sum_actUnits_filter_mul_u_le v Sx) (hsum_eq ▸ ctx.active_cell_member_in_out_sum_le v' x'))

private lemma memTethAtt_width_sum_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) :
    (∑ mt : ctx.MemTethAtt v' x', ctx.edgeWidthAt mt.1.2.1 mt.1.2.2 (ctx.cellInList v' x' mt.1.1).2) ≤
      3 * ctx.F * ctx.B := by
  have hle : (∑ mt : ctx.MemTethAtt v' x', ctx.edgeWidthAt mt.1.2.1 mt.1.2.2 (ctx.cellInList v' x' mt.1.1).2) ≤
      ∑ q : Fin (ctx.cellNumIn v' x'),
        (ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
         ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2) := by
    set S := (Finset.univ : Finset (Fin (ctx.cellNumIn v' x'))).sigma fun q =>
      Finset.univ.filter fun eb : Fin ctx.E × Bool =>
        if eb.2 then ctx.dst eb.1 = (ctx.cellInList v' x' q).1 else ctx.src eb.1 = (ctx.cellInList v' x' q).1
    have h1 : (∑ mt : ctx.MemTethAtt v' x', ctx.edgeWidthAt mt.1.2.1 mt.1.2.2 (ctx.cellInList v' x' mt.1.1).2) ≤
        ∑ p ∈ S, ctx.edgeWidthAt p.2.1 p.2.2 (ctx.cellInList v' x' p.1).2 := by
      let f : ctx.MemTethAtt v' x' → Σ _ : Fin (ctx.cellNumIn v' x'), Fin ctx.E × Bool :=
        fun mt => ⟨mt.1.1, (mt.1.2.1, mt.1.2.2)⟩
      have hf_inj : Function.Injective f := fun m₁ m₂ h => by
        have h1 : m₁.1.1 = m₂.1.1 := congrArg Sigma.fst h
        have h2 : (m₁.1.2.1, m₁.1.2.2) = (m₂.1.2.1, m₂.1.2.2) := eq_of_heq (Sigma.mk.inj h).2
        exact Subtype.ext (Prod.ext h1 h2)
      rw [← Finset.sum_image (f := fun p : Σ _ : Fin (ctx.cellNumIn v' x'), Fin ctx.E × Bool =>
              ctx.edgeWidthAt p.2.1 p.2.2 (ctx.cellInList v' x' p.1).2)
            (s := Finset.univ) (g := f) (fun a _ b _ h => hf_inj h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Nat.zero_le _)
      rcases Finset.mem_image.mp hp with ⟨mt, _, rfl⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mt.2.2.1⟩⟩
    refine le_trans h1 ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun eb : Fin ctx.E × Bool => eb.2 = false)]
    refine Nat.add_le_add ?_ ?_
    · refine le_of_eq (Finset.sum_bij (fun eb _ => eb.1) ?_ ?_ ?_ ?_)
      · intro eb heb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heb ⊢
        rw [heb.2] at heb; exact heb.1
      · intro eb₁ h₁ eb₂ h₂ heq
        exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨(e, false), by simp [Finset.mem_filter, he], rfl⟩
      · intro eb heb; dsimp only [edgeWidthAt]; rw [(Finset.mem_filter.mp heb).2]; rfl
    · refine le_of_eq (Finset.sum_bij (fun eb _ => eb.1) ?_ ?_ ?_ ?_)
      · intro eb heb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at heb ⊢
        rw [heb.2] at heb; exact heb.1
      · intro eb₁ h₁ eb₂ h₂ heq
        have b1 := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp h₁).2
        have b2 := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp h₂).2
        exact Prod.ext heq (b1.trans b2.symm)
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨(e, true), by simp [Finset.mem_filter, he], rfl⟩
      · intro eb heb; dsimp only [edgeWidthAt]
        rw [Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp heb).2]; rfl
  exact le_trans hle (ctx.active_cell_member_in_out_sum_le v' x')

private lemma memTethAtt_card_le_of_0u (h0u : ∀ e x, ctx.width e x = 0 ∨ ctx.u ≤ ctx.width e x)
    (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    Fintype.card (ctx.MemTethAtt v' x') ≤ 6 * ctx.F * (ctx.B / ctx.u) := by
  have h1 : Fintype.card (ctx.MemTethAtt v' x') * ctx.u ≤ 3 * ctx.F * ctx.B := by
    calc Fintype.card (ctx.MemTethAtt v' x') * ctx.u
        = ∑ _mt : ctx.MemTethAtt v' x', ctx.u := by simp
      _ ≤ ∑ mt : ctx.MemTethAtt v' x', ctx.edgeWidthAt mt.1.2.1 mt.1.2.2 (ctx.cellInList v' x' mt.1.1).2 := by
          refine Finset.sum_le_sum fun mt _ => ?_
          have hpos := mt.2.2.2
          dsimp only [edgeWidthAt] at hpos ⊢
          split_ifs at hpos ⊢ <;> exact (h0u _ _).resolve_left (Nat.ne_of_gt hpos)
      _ ≤ 3 * ctx.F * ctx.B := ctx.memTethAtt_width_sum_le v' x'
  have h2 := ctx.card_mul_u_le_to_div (K := 3 * ctx.F) h1
  nlinarith

private lemma cellNumIn_le_of_0u (h0u : ∀ e x, ctx.width e x = 0 ∨ ctx.u ≤ ctx.width e x)
    (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    ctx.cellNumIn v' x' ≤ 6 * ctx.F * (ctx.B / ctx.u) := by
  set v := (ctx.posEquiv.symm v').1; set ls := (ctx.posEquiv.symm v').2
  have hv_eq : ctx.encPos v ls = v' := ctx.posEquiv.apply_symm_apply v'
  have h1F : 1 ≤ ctx.F := by have := ctx.hfExp1; exact Nat.one_le_two_pow
  have h1Bu : 1 ≤ ctx.B / ctx.u := (Nat.le_div_iff_mul_le ctx.hu1).mpr (by simpa using ctx.huB)
  have hcell_eq : ∀ m : ctx.CellMember v' x', ctx.cellOfIn m.1.1 m.1.2 = (ctx.encPos v ls, x') := fun m =>
    m.2.2.trans (Prod.ext hv_eq.symm rfl)
  cases hls : ls with
  | zeroAct i' =>
    have hcard : Fintype.card (ctx.CellMember v' x') ≤ 1 := by
      rw [Fintype.card_le_one_iff]; intro m₁ m₂
      have ext : ∀ m : ctx.CellMember v' x', m.1.1 = v ∧ ctx.bxOf m.1.2 % ctx.r = i'.1 ∧ ctx.xOutOf m.1.2 = x' := by
        intro m
        have hob := ctx.cellOfIn_origin_and_blk m.1.1 m.1.2
        rw [hcell_eq m, ctx.originPos_encPos] at hob
        have hc := hcell_eq m; rw [hls] at hc; unfold cellOfIn at hc; dsimp only at hc
        rw [if_neg (by rw [m.2.1]; decide)] at hc
        split_ifs at hc with hz hg
        · have hs := (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hc).1)).2
          injection hs with hi; exact ⟨hob.1.symm, congrArg Fin.val hi, hob.2.symm⟩
        · exfalso; cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hc).1)).2
        · exfalso; cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hc).1)).2
      have h1 := ext m₁; have h2 := ext m₂
      exact Subtype.ext (Prod.ext (h1.1.trans h2.1.symm)
        (ctx.bxOf_inj (ctx.bxOf_eq_of_mod_xOut (h1.2.1.trans h2.2.1.symm) (h1.2.2.trans h2.2.2.symm))))
    dsimp only [cellNumIn]; nlinarith
  | colSlot _ | inTerm _ _ | outTerm _ _ | rotVert _ _ | inRowT _ _ _ | outRowT _ _ _ | contUpT _ _ _ | contLoT _ _ _ | badTree _ _ =>
    have hnz : ∀ q : Fin (ctx.cellNumIn v' x'),
        ctx.u ≤ ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
                ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 := by
      intro q
      have hprops := ctx.active_cell_member_props v' x' q
      have hcell : ctx.cellOfIn (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 = (ctx.encPos v ls, x') :=
        hprops.2.1.trans (Prod.ext hv_eq.symm rfl)
      rw [hls] at hcell; unfold cellOfIn at hcell; dsimp only at hcell
      rw [if_neg (by rw [hprops.1]; decide)] at hcell
      have hnotz : ctx.isZeroAct (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 = false := by
        by_contra h
        have hzt : ctx.isZeroAct (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 = true :=
          Bool.eq_true_of_not_eq_false h
        rw [if_pos hzt] at hcell
        cases (Prod.mk.inj (ctx.posEquiv.injective (Prod.mk.inj hcell).1)).2
      have hpos : 0 < ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
                      ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 := by
        dsimp only [isZeroAct] at hnotz; rw [hprops.1] at hnotz
        simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hnotz; omega
      by_cases ho : 0 < ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2
      · rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt ho) with ⟨e, he, hne⟩
        have hle1 : ctx.width e (ctx.cellInList v' x' q).2 ≤
            ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 :=
          Finset.single_le_sum (f := fun e' => ctx.width e' (ctx.cellInList v' x' q).2) (fun _ _ => Nat.zero_le _) he
        exact le_trans ((h0u _ _).resolve_left hne) (le_trans hle1 (Nat.le_add_right _ _))
      · have hi : 0 < ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 := by omega
        rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hi) with ⟨e, he, hne⟩
        have hle1 : ctx.width e (xorVec (ctx.cellInList v' x' q).2 (ctx.shift e)) ≤
            ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 :=
          Finset.single_le_sum (f := fun e' => ctx.width e' (xorVec (ctx.cellInList v' x' q).2 (ctx.shift e'))) (fun _ _ => Nat.zero_le _) he
        exact le_trans ((h0u _ _).resolve_left hne) (le_trans hle1 (Nat.le_add_left _ _))
    have hmul : ctx.cellNumIn v' x' * ctx.u ≤ 3 * ctx.F * ctx.B := by
      calc ctx.cellNumIn v' x' * ctx.u = ∑ _q : Fin (ctx.cellNumIn v' x'), ctx.u := by simp
        _ ≤ ∑ q : Fin (ctx.cellNumIn v' x'),
              (ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
               ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2) :=
            Finset.sum_le_sum fun q _ => hnz q
        _ ≤ 3 * ctx.F * ctx.B := ctx.active_cell_member_in_out_sum_le v' x'
    have h2 := ctx.card_mul_u_le_to_div (K := 3 * ctx.F) hmul
    nlinarith

private lemma contUpAux_card_mul_u_le (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.y)) (x' : Fin ctx.μ_out → Bool) :
    Fintype.card (ctx.ContUpAux v p_lo cIdx m x') * ctx.u ≤ 2 * ctx.F * ctx.B := by
  by_cases hne : Nonempty (ctx.ContUpAux v p_lo cIdx m x')
  · rcases hne with ⟨ax0⟩
    have hg0 := ax0.2.choose; have hp0 := ax0.2.choose_spec
    have hga : ctx.isGoodAt v p_lo x' := by
      have h1 : ctx.uPos ax0.1.1 ax0.1.2 = v := hp0.2.1
      have h2 : ctx.uPLo ax0.1.1 ax0.1.2 = p_lo := hp0.2.2.1
      have h3 : ctx.uXOut ax0.1.1 ax0.1.2 = x' := hp0.2.2.2.1
      have hp_val : (ctx.bxOf (ctx.uBlk ax0.1.1 ax0.1.2) >>> ctx.eV v) % 2 ^ ctx.jV v = p_lo.1 := by
        have h2v : (ctx.uPLo ax0.1.1 ax0.1.2).1 = p_lo.1 := congrArg Fin.val h2
        dsimp only [uPLo] at h2v; rw [h1] at h2v; exact h2v
      have hpf : ctx.pFullOf v x' p_lo.1 = ctx.bxOf (ctx.uBlk ax0.1.1 ax0.1.2) >>> ctx.eV v :=
        (congrArg₂ (ctx.pFullOf v) h3.symm hp_val.symm).trans (ctx.pFullOf_eq_bx_shift v _)
      refine ⟨h1 ▸ ctx.uPos_not_frozen _ _, hp_val ▸ Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
      have hbad0 : ctx.isBad v (ctx.bxOf (ctx.uBlk ax0.1.1 ax0.1.2) >>> ctx.eV v) = false := by
        have hg' : ctx.isBad (ctx.uPos ax0.1.1 ax0.1.2) (ctx.bxOf (ctx.uBlk ax0.1.1 ax0.1.2) >>> ctx.eV (ctx.uPos ax0.1.1 ax0.1.2)) = false := hg0
        rwa [h1] at hg'
      rwa [hpf]
    set Sx := Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.bxOf x >>> ctx.eV v = ctx.pFullOf v x' p_lo.1)
    have hcard : Fintype.card (ctx.ContUpAux v p_lo cIdx m x') ≤
        (Finset.univ.filter fun ui : ctx.ActUnit × Bool => ctx.uPos ui.1 ui.2 = v ∧ ctx.uBlk ui.1 ui.2 ∈ Sx).card := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun ax : ctx.ContUpAux v p_lo cIdx m x' => ax.1) ?_
        (fun a _ b _ h => Subtype.ext h)
      intro ax _
      have hp := ax.2.choose_spec
      rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, hp.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hp_val : (ctx.bxOf (ctx.uBlk ax.1.1 ax.1.2) >>> ctx.eV v) % 2 ^ ctx.jV v = p_lo.1 := by
        have h2v : (ctx.uPLo ax.1.1 ax.1.2).1 = p_lo.1 := congrArg Fin.val hp.2.2.1
        dsimp only [uPLo] at h2v; rw [hp.2.1] at h2v; exact h2v
      exact (ctx.pFullOf_eq_bx_shift v (ctx.uBlk ax.1.1 ax.1.2)).symm.trans (congrArg₂ (ctx.pFullOf v) hp.2.2.2.1 hp_val)
    have hsum : (∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x)) ≤ 2 * ctx.F * ctx.B := by
      have h1 : ctx.S_scale * (∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x)) ≤ ctx.S_scale * (2 * ctx.F * ctx.B) := by
        rw [Finset.mul_sum]
        have hle1 : (∑ x ∈ Sx, ctx.S_scale * (ctx.outWidth v x + ctx.inWidth v x)) ≤ ∑ x ∈ Sx, ctx.loadNat v x :=
          Finset.sum_le_sum fun x _ => ctx.hActLoad v x hga.1
        have hle2 : (∑ x ∈ Sx, ctx.loadNat v x) ≤ 2 * ctx.F * ctx.S_scale * ctx.B :=
          ctx.sum_loadNat_goodBase_le v p_lo x' hga
        calc _ ≤ ∑ x ∈ Sx, ctx.loadNat v x := hle1
          _ ≤ 2 * ctx.F * ctx.S_scale * ctx.B := hle2
          _ = ctx.S_scale * (2 * ctx.F * ctx.B) := by ring
      exact Nat.le_of_mul_le_mul_left h1 ctx.hS1
    exact le_trans (Nat.mul_le_mul_right _ hcard) (le_trans (ctx.sum_actUnits_filter_mul_u_le v Sx) hsum)
  · have hemp : IsEmpty (ctx.ContUpAux v p_lo cIdx m x') := not_nonempty_iff.mp hne
    simp

private lemma contLoAux_card_mul_u_le (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_rc)) (x' : Fin ctx.μ_out → Bool) :
    Fintype.card (ctx.ContLoAux v p_lo cIdx m x') * ctx.u ≤ 2 * ctx.F * ctx.B := by
  by_cases hne : Nonempty (ctx.ContLoAux v p_lo cIdx m x')
  · rcases hne with ⟨ax0⟩
    have hga : ctx.isGoodAt v p_lo x' := by
      have h1 := ax0.2.2.2.1; have h2 := ax0.2.2.2.2.1; have h3 := ax0.2.2.2.2.2.1
      have hp_val : (ctx.bxOf (ctx.uBlk ax0.1.1 ax0.1.2) >>> ctx.eV v) % 2 ^ ctx.jV v = p_lo.1 := by
        have h2v : (ctx.uPLo ax0.1.1 ax0.1.2).1 = p_lo.1 := congrArg Fin.val h2
        dsimp only [uPLo] at h2v; rw [h1] at h2v; exact h2v
      have hpf : ctx.pFullOf v x' p_lo.1 = ctx.bxOf (ctx.uBlk ax0.1.1 ax0.1.2) >>> ctx.eV v :=
        (congrArg₂ (ctx.pFullOf v) h3.symm hp_val.symm).trans (ctx.pFullOf_eq_bx_shift v _)
      refine ⟨h1 ▸ ctx.uPos_not_frozen _ _, hp_val ▸ Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
      have hbad0 : ctx.isBad v (ctx.bxOf (ctx.uBlk ax0.1.1 ax0.1.2) >>> ctx.eV v) = false := by
        have hg' : ctx.isBad (ctx.uPos ax0.1.1 ax0.1.2) (ctx.bxOf (ctx.uBlk ax0.1.1 ax0.1.2) >>> ctx.eV (ctx.uPos ax0.1.1 ax0.1.2)) = false := ax0.2.1
        rwa [h1] at hg'
      rwa [hpf]
    set Sx := Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.bxOf x >>> ctx.eV v = ctx.pFullOf v x' p_lo.1)
    have hcard : Fintype.card (ctx.ContLoAux v p_lo cIdx m x') ≤
        (Finset.univ.filter fun ui : ctx.ActUnit × Bool => ctx.uPos ui.1 ui.2 = v ∧ ctx.uBlk ui.1 ui.2 ∈ Sx).card := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun ax : ctx.ContLoAux v p_lo cIdx m x' => ax.1) ?_
        (fun a _ b _ h => Subtype.ext h)
      intro ax _
      rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ax.2.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hp_val : (ctx.bxOf (ctx.uBlk ax.1.1 ax.1.2) >>> ctx.eV v) % 2 ^ ctx.jV v = p_lo.1 := by
        have h2v : (ctx.uPLo ax.1.1 ax.1.2).1 = p_lo.1 := congrArg Fin.val ax.2.2.2.2.1
        dsimp only [uPLo] at h2v; rw [ax.2.2.2.1] at h2v; exact h2v
      exact (ctx.pFullOf_eq_bx_shift v (ctx.uBlk ax.1.1 ax.1.2)).symm.trans (congrArg₂ (ctx.pFullOf v) ax.2.2.2.2.2.1 hp_val)
    have hsum : (∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x)) ≤ 2 * ctx.F * ctx.B := by
      have h1 : ctx.S_scale * (∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x)) ≤ ctx.S_scale * (2 * ctx.F * ctx.B) := by
        rw [Finset.mul_sum]
        have hle1 : (∑ x ∈ Sx, ctx.S_scale * (ctx.outWidth v x + ctx.inWidth v x)) ≤ ∑ x ∈ Sx, ctx.loadNat v x :=
          Finset.sum_le_sum fun x _ => ctx.hActLoad v x hga.1
        have hle2 : (∑ x ∈ Sx, ctx.loadNat v x) ≤ 2 * ctx.F * ctx.S_scale * ctx.B :=
          ctx.sum_loadNat_goodBase_le v p_lo x' hga
        calc _ ≤ ∑ x ∈ Sx, ctx.loadNat v x := hle1
          _ ≤ 2 * ctx.F * ctx.S_scale * ctx.B := hle2
          _ = ctx.S_scale * (2 * ctx.F * ctx.B) := by ring
      exact Nat.le_of_mul_le_mul_left h1 ctx.hS1
    exact le_trans (Nat.mul_le_mul_right _ hcard) (le_trans (ctx.sum_actUnits_filter_mul_u_le v Sx) hsum)
  · have hemp : IsEmpty (ctx.ContLoAux v p_lo cIdx m x') := not_nonempty_iff.mp hne
    simp

private lemma badTreeAux_card_mul_u_le (v : Fin ctx.H) (sl : Fin (2 * ctx.r))
    (m : Fin (treeNumNodes ctx.h_bad)) (x' : Fin ctx.μ_out → Bool) :
    Fintype.card (ctx.BadTreeAux v sl m x') * ctx.u ≤ 2 * ctx.F * ctx.B := by
  by_cases hne : Nonempty (ctx.BadTreeAux v sl m x')
  · rcases hne with ⟨ax0⟩
    have hvf : ctx.isFrozen v = false := ax0.2.2.1 ▸ ctx.uPos_not_frozen _ _
    set Sx := Finset.univ.filter (fun x : Fin ctx.μ → Bool => ctx.colSlotOf v x = sl ∧ ctx.xOutOf x = x')
    have hcard : Fintype.card (ctx.BadTreeAux v sl m x') ≤
        (Finset.univ.filter fun ui : ctx.ActUnit × Bool => ctx.uPos ui.1 ui.2 = v ∧ ctx.uBlk ui.1 ui.2 ∈ Sx).card := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun ax : ctx.BadTreeAux v sl m x' => ax.1) ?_
        (fun a _ b _ h => Subtype.ext h)
      intro ax _
      rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ax.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ax.2.2.2.2.1⟩⟩
      have hsl : ctx.colSlotOf (ctx.uPos ax.1.1 ax.1.2) (ctx.uBlk ax.1.1 ax.1.2) = sl := ax.2.2.2.1
      rwa [ax.2.2.1] at hsl
    have hsum : (∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x)) ≤ 2 * ctx.F * ctx.B := by
      have h1 : ctx.S_scale * (∑ x ∈ Sx, (ctx.outWidth v x + ctx.inWidth v x)) ≤ ctx.S_scale * (2 * ctx.F * ctx.B) := by
        rw [Finset.mul_sum]
        have hle1 : (∑ x ∈ Sx, ctx.S_scale * (ctx.outWidth v x + ctx.inWidth v x)) ≤ ∑ x ∈ Sx, ctx.loadNat v x :=
          Finset.sum_le_sum fun x _ => ctx.hActLoad v x hvf
        have hle2 := ctx.sum_loadNat_colSlot_le v sl x'
        nlinarith
      exact Nat.le_of_mul_le_mul_left h1 ctx.hS1
    exact le_trans (Nat.mul_le_mul_right _ hcard) (le_trans (ctx.sum_actUnits_filter_mul_u_le v Sx) hsum)
  · have hemp : IsEmpty (ctx.BadTreeAux v sl m x') := not_nonempty_iff.mp hne
    simp

private lemma L_slices_mul_w0_mul_u_le : ctx.L_slices * ctx.w₀ * ctx.u ≤ 11 * ctx.F * ctx.B := by
  have hY1 : 1 ≤ ctx.Y := by have := ctx.hYK1; dsimp only [Y] at *; omega
  have h1 := ctx.hL_bound
  have h2 : ctx.L_slices * 1 * ctx.w₀ * ctx.u ≤ ctx.L_slices * ctx.Y * ctx.w₀ * ctx.u :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hY1))
  simpa using le_trans h2 h1

private lemma L_slices_mul_u_le : ctx.L_slices * ctx.u ≤ 11 * ctx.F * ctx.B := by
  have h1 : ctx.L_slices * 1 * ctx.u ≤ ctx.L_slices * ctx.w₀ * ctx.u :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ctx.hw01)
  simpa using le_trans h1 ctx.L_slices_mul_w0_mul_u_le

private lemma auxPortCount_le_three (t : Fin ctx.numAuxTypes) : ctx.auxPortCount t ≤ 3 := by
  unfold auxPortCount; split_ifs with h3 h2
  · omega
  · omega
  · exact ctx.hℛ_triv _

private lemma rotTagPort_card_le (rv : Fin ctx.ℛ.numVerts) : Fintype.card (ctx.RotTagPort rv) ≤ 3 :=
  le_trans (Fintype.card_subtype_le _) (by simpa using ctx.hℛ_triv rv)

private lemma rotLocInt_card_le (rv : Fin ctx.ℛ.numVerts) : Fintype.card (ctx.RotLocInt rv) ≤ 3 := by
  have hex : ∀ ie : ctx.RotLocInt rv, ∃ p : Fin (ctx.ℛ.deg rv), ctx.ℛ.wire rv p = Sum.inl ie.1 := by
    intro ie
    have hmem : rotIntV1 ctx.ℛ ctx.hℛ_touch ie.1 ∈ rotTouchVerts ctx.ℛ ie.1 :=
      Finset.min'_mem _ (by
        rcases ctx.hℛ_touch ie.1 with ⟨v, p, hp⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp⟩⟩)
    rw [ie.2.2] at hmem; exact (Finset.mem_filter.mp hmem).2
  have hinj : Function.Injective (fun ie : ctx.RotLocInt rv => (hex ie).choose) := by
    intro a b h
    have h1 := (hex a).choose_spec; have h2 := (hex b).choose_spec
    exact Subtype.ext (Sum.inl.inj (h1.symm.trans ((congrArg (ctx.ℛ.wire rv) h).trans h2)))
  exact le_trans (Fintype.card_le_of_injective _ hinj) (by simpa using ctx.hℛ_triv rv)

private lemma card_eq_of_type_eq {α β : Type} [Fintype α] [Fintype β] (h : α = β) :
    Fintype.card α = Fintype.card β :=
  Fintype.card_congr (Equiv.cast h)

private lemma active_cell_aux_int_bounds_at (v : Fin ctx.H) (ls : ctx.LSlot)
    (x' : Fin ctx.μ_out → Bool) :
    Fintype.card (ctx.CellAuxAt v ls x') * ctx.u ≤ 44 * ctx.F * ctx.B ∧
    (∑ ax : ctx.CellAuxAt v ls x', ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) * ctx.u ≤ 66 * ctx.F * ctx.B ∧
    Fintype.card (ctx.CellIntAt v ls x') * ctx.u ≤ 66 * ctx.F * ctx.B := by
  have hLw := ctx.L_slices_mul_w0_mul_u_le
  have hLu := ctx.L_slices_mul_u_le
  have hAtt_triv : ∀ (ls' : ctx.LSlot),
      (∑ ax : ctx.CellAuxAt v ls' x', ctx.auxPortCount (ctx.cellAuxTypeAt v ls' x' ax)) ≤
        3 * Fintype.card (ctx.CellAuxAt v ls' x') := fun ls' => by
    calc _ ≤ ∑ _ax : ctx.CellAuxAt v ls' x', 3 := Finset.sum_le_sum fun ax _ => ctx.auxPortCount_le_three _
      _ = 3 * Fintype.card _ := by simp [mul_comm]
  by_cases hf : ctx.isFrozen v = true
  · have hAuxEq : ctx.CellAuxAt v ls x' = Fin 0 := by unfold CellAuxAt; rw [if_pos hf]
    have hAux0 : Fintype.card (ctx.CellAuxAt v ls x') = 0 := by rw [card_eq_of_type_eq hAuxEq]; simp
    have hE : IsEmpty (ctx.CellAuxAt v ls x') := Fintype.card_eq_zero_iff.mp hAux0
    have hInt0 : Fintype.card (ctx.CellIntAt v ls x') = 0 := by
      cases ls with
      | rotVert p_lo rv =>
        have hIntEq : ctx.CellIntAt v (.rotVert p_lo rv) x' = Fin 0 := by
          unfold CellIntAt; dsimp only; rw [if_neg fun hg => by rw [hg.1] at hf; cases hf]
        rw [card_eq_of_type_eq hIntEq]; simp
      | colSlot _ | zeroAct _ | inTerm _ _ | outTerm _ _ | inRowT _ _ _ | outRowT _ _ _ | contUpT _ _ _ | contLoT _ _ _ | badTree _ _ =>
        unfold CellIntAt; simp
    rw [hAux0, hInt0]; simp
  · cases ls with
    | colSlot sl =>
      have h0 : Fintype.card (ctx.CellAuxAt v (.colSlot sl) x') = 0 := by
        rw [card_eq_of_type_eq (by unfold CellAuxAt; rw [if_neg hf] : ctx.CellAuxAt v (.colSlot sl) x' = Fin 0)]; simp
      have h1 : Fintype.card (ctx.CellIntAt v (.colSlot sl) x') = 0 := by unfold CellIntAt; simp
      have hE : IsEmpty (ctx.CellAuxAt v (.colSlot sl) x') := Fintype.card_eq_zero_iff.mp h0
      rw [h0, h1]; simp
    | zeroAct i' =>
      have h0 : Fintype.card (ctx.CellAuxAt v (.zeroAct i') x') = 0 := by
        rw [card_eq_of_type_eq (by unfold CellAuxAt; rw [if_neg hf] : ctx.CellAuxAt v (.zeroAct i') x' = Fin 0)]; simp
      have h1 : Fintype.card (ctx.CellIntAt v (.zeroAct i') x') = 0 := by unfold CellIntAt; simp
      have hE : IsEmpty (ctx.CellAuxAt v (.zeroAct i') x') := Fintype.card_eq_zero_iff.mp h0
      rw [h0, h1]; simp
    | inTerm p_lo a =>
      have hInt0 : Fintype.card (ctx.CellIntAt v (.inTerm p_lo a) x') = 0 := by unfold CellIntAt; simp
      have hAux_le : Fintype.card (ctx.CellAuxAt v (.inTerm p_lo a) x') ≤ ctx.L_slices * ctx.w₀ := by
        by_cases hg : ctx.isGoodAt v p_lo x'
        · have heq : ctx.CellAuxAt v (.inTerm p_lo a) x' = ctx.InTermAux ⟨(v, p_lo, x'), hg⟩ a := by
            unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [dif_pos hg]
          let _ : Fintype (ctx.InTermAux ⟨(v, p_lo, x'), hg⟩ a) := Subtype.fintype _
          rw [card_eq_of_type_eq heq]
          exact le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) (by simp [Fintype.card_prod])
        · have heq : ctx.CellAuxAt v (.inTerm p_lo a) x' = Fin 0 := by
            unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [dif_neg hg]
          rw [card_eq_of_type_eq heq]; simp
      have hAtt := hAtt_triv (.inTerm p_lo a)
      exact ⟨by nlinarith, by nlinarith, by rw [hInt0]; simp⟩
    | outTerm p_lo j =>
      have hInt0 : Fintype.card (ctx.CellIntAt v (.outTerm p_lo j) x') = 0 := by unfold CellIntAt; simp
      have hAux_le : Fintype.card (ctx.CellAuxAt v (.outTerm p_lo j) x') ≤ ctx.L_slices * ctx.w₀ := by
        by_cases hg : ctx.isGoodAt v p_lo x'
        · have heq : ctx.CellAuxAt v (.outTerm p_lo j) x' = (Fin ctx.L_slices × Fin ctx.w₀) := by
            unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]
          rw [card_eq_of_type_eq heq]; simp [Fintype.card_prod]
        · have heq : ctx.CellAuxAt v (.outTerm p_lo j) x' = Fin 0 := by
            unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]
          rw [card_eq_of_type_eq heq]; simp
      have hAtt := hAtt_triv (.outTerm p_lo j)
      exact ⟨by nlinarith, by nlinarith, by rw [hInt0]; simp⟩
    | inRowT p_lo a m =>
      have hInt0 : Fintype.card (ctx.CellIntAt v (.inRowT p_lo a m) x') = 0 := by unfold CellIntAt; simp
      have hAux_le : Fintype.card (ctx.CellAuxAt v (.inRowT p_lo a m) x') ≤ ctx.L_slices * ctx.w₀ := by
        by_cases hg : ctx.isGoodAt v p_lo x'
        · have heq : ctx.CellAuxAt v (.inRowT p_lo a m) x' = ctx.RowTreeAux m := by
            unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]
          rw [card_eq_of_type_eq heq]; exact le_trans (Fintype.card_subtype_le _) (by simp [Fintype.card_prod])
        · have heq : ctx.CellAuxAt v (.inRowT p_lo a m) x' = Fin 0 := by
            unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]
          rw [card_eq_of_type_eq heq]; simp
      have hAtt := hAtt_triv (.inRowT p_lo a m)
      exact ⟨by nlinarith, by nlinarith, by rw [hInt0]; simp⟩
    | outRowT p_lo j m =>
      have hInt0 : Fintype.card (ctx.CellIntAt v (.outRowT p_lo j m) x') = 0 := by unfold CellIntAt; simp
      have hAux_le : Fintype.card (ctx.CellAuxAt v (.outRowT p_lo j m) x') ≤ ctx.L_slices * ctx.w₀ := by
        by_cases hg : ctx.isGoodAt v p_lo x'
        · have heq : ctx.CellAuxAt v (.outRowT p_lo j m) x' = ctx.RowTreeAux m := by
            unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]
          rw [card_eq_of_type_eq heq]; exact le_trans (Fintype.card_subtype_le _) (by simp [Fintype.card_prod])
        · have heq : ctx.CellAuxAt v (.outRowT p_lo j m) x' = Fin 0 := by
            unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]
          rw [card_eq_of_type_eq heq]; simp
      have hAtt := hAtt_triv (.outRowT p_lo j m)
      exact ⟨by nlinarith, by nlinarith, by rw [hInt0]; simp⟩
    | rotVert p_lo rv =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · have htp := ctx.rotTagPort_card_le rv
        have hli := ctx.rotLocInt_card_le rv
        have hAuxEq : ctx.CellAuxAt v (.rotVert p_lo rv) x' = ctx.RotVertAux rv := by
          unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]
        have hAux_card : Fintype.card (ctx.CellAuxAt v (.rotVert p_lo rv) x') ≤ 4 * ctx.L_slices := by
          rw [card_eq_of_type_eq hAuxEq]; dsimp only [RotVertAux]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
          have hmul : ctx.L_slices * Fintype.card (ctx.RotTagPort rv) ≤ ctx.L_slices * 3 := Nat.mul_le_mul_left _ htp
          omega
        have hInt_card : Fintype.card (ctx.CellIntAt v (.rotVert p_lo rv) x') ≤ 6 * ctx.L_slices := by
          have hIntEq : ctx.CellIntAt v (.rotVert p_lo rv) x' = ctx.RotIntBundle rv := by
            unfold CellIntAt; dsimp only; rw [if_pos hg]
          rw [card_eq_of_type_eq hIntEq]; dsimp only [RotIntBundle]
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
          have hm1 : ctx.L_slices * Fintype.card (ctx.RotTagPort rv) ≤ ctx.L_slices * 3 := Nat.mul_le_mul_left _ htp
          have hm2 : ctx.L_slices * Fintype.card (ctx.RotLocInt rv) ≤ ctx.L_slices * 3 := Nat.mul_le_mul_left _ hli
          omega
        have hAtt_le : (∑ ax : ctx.CellAuxAt v (.rotVert p_lo rv) x', ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax)) ≤
            6 * ctx.L_slices := by
          let e := Equiv.cast hAuxEq
          have hre := Fintype.sum_equiv e (fun ax => ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax))
            (fun r => ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' (e.symm r)))
            (fun ax => by rw [Equiv.symm_apply_apply])
          rw [hre]; dsimp only [RotVertAux]; rw [Fintype.sum_sum_type]
          have hL : (∑ l : Fin ctx.L_slices, ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' (e.symm (Sum.inl l)))) ≤ 3 * ctx.L_slices := by
            calc _ ≤ ∑ _l : Fin ctx.L_slices, 3 := Finset.sum_le_sum fun _ _ => ctx.auxPortCount_le_three _
              _ = 3 * ctx.L_slices := by simp [mul_comm]
          have hR : (∑ lp : Fin ctx.L_slices × ctx.RotTagPort rv,
              ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' (e.symm (Sum.inr lp)))) ≤ 3 * ctx.L_slices := by
            have h1 : ∀ lp : Fin ctx.L_slices × ctx.RotTagPort rv,
                ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' (e.symm (Sum.inr lp))) = 1 := by
              intro lp; unfold cellAuxTypeAt; rw [dif_neg hf]; dsimp only; rw [dif_pos hg]
              have hcast : cast hAuxEq (e.symm (Sum.inr lp)) = (Sum.inr lp : ctx.RotVertAux rv) :=
                Equiv.apply_symm_apply e (Sum.inr lp)
              rw [hcast]; unfold rotVertAuxType; dsimp only; split_ifs <;> (unfold auxPortCount; simp)
            calc _ = ∑ _lp : Fin ctx.L_slices × ctx.RotTagPort rv, 1 := Finset.sum_congr rfl fun lp _ => h1 lp
              _ = ctx.L_slices * Fintype.card (ctx.RotTagPort rv) := by simp [Fintype.card_prod]
              _ ≤ 3 * ctx.L_slices := by
                have hmul : ctx.L_slices * Fintype.card (ctx.RotTagPort rv) ≤ ctx.L_slices * 3 := Nat.mul_le_mul_left _ htp
                linarith
          exact le_trans (Nat.add_le_add hL hR) (by omega)
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · have h0 : Fintype.card (ctx.CellAuxAt v (.rotVert p_lo rv) x') = 0 := by
          rw [card_eq_of_type_eq (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg] : ctx.CellAuxAt v (.rotVert p_lo rv) x' = Fin 0)]; simp
        have h1 : Fintype.card (ctx.CellIntAt v (.rotVert p_lo rv) x') = 0 := by
          rw [card_eq_of_type_eq (by unfold CellIntAt; dsimp only; rw [if_neg hg] : ctx.CellIntAt v (.rotVert p_lo rv) x' = Fin 0)]; simp
        have hE : IsEmpty (ctx.CellAuxAt v (.rotVert p_lo rv) x') := Fintype.card_eq_zero_iff.mp h0
        rw [h0, h1]; simp
    | contUpT p_lo cIdx m =>
      have hInt0 : Fintype.card (ctx.CellIntAt v (.contUpT p_lo cIdx m) x') = 0 := by unfold CellIntAt; simp
      have hAuxEq : ctx.CellAuxAt v (.contUpT p_lo cIdx m) x' = ctx.ContUpAux v p_lo cIdx m x' := by
        unfold CellAuxAt; rw [if_neg hf]
      have hcu := ctx.contUpAux_card_mul_u_le v p_lo cIdx m x'
      have hAtt := hAtt_triv (.contUpT p_lo cIdx m)
      have hcard := card_eq_of_type_eq hAuxEq
      rw [hcard] at hAtt; rw [hInt0, hcard]; exact ⟨by nlinarith, by nlinarith, by simp⟩
    | contLoT p_lo cIdx m =>
      have hInt0 : Fintype.card (ctx.CellIntAt v (.contLoT p_lo cIdx m) x') = 0 := by unfold CellIntAt; simp
      have hAuxEq : ctx.CellAuxAt v (.contLoT p_lo cIdx m) x' = ctx.ContLoAux v p_lo cIdx m x' := by
        unfold CellAuxAt; rw [if_neg hf]
      have hcl := ctx.contLoAux_card_mul_u_le v p_lo cIdx m x'
      have hAtt := hAtt_triv (.contLoT p_lo cIdx m)
      have hcard := card_eq_of_type_eq hAuxEq
      rw [hcard] at hAtt; rw [hInt0, hcard]; exact ⟨by nlinarith, by nlinarith, by simp⟩
    | badTree sl m =>
      have hInt0 : Fintype.card (ctx.CellIntAt v (.badTree sl m) x') = 0 := by unfold CellIntAt; simp
      have hAuxEq : ctx.CellAuxAt v (.badTree sl m) x' = ctx.BadTreeAux v sl m x' := by
        unfold CellAuxAt; rw [if_neg hf]
      have hbt := ctx.badTreeAux_card_mul_u_le v sl m x'
      have hAtt := hAtt_triv (.badTree sl m)
      have hcard := card_eq_of_type_eq hAuxEq
      rw [hcard] at hAtt; rw [hInt0, hcard]; exact ⟨by nlinarith, by nlinarith, by simp⟩

private lemma active_cell_aux_int_bounds (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) :
    ctx.cellNumAux v' x' ≤ 88 * ctx.F * (ctx.B / ctx.u) ∧
    (∑ a : Fin (ctx.cellNumAux v' x'), ctx.auxArity (ctx.cellAuxType v' x' a)) ≤ 66 * ctx.F * ctx.B ∧
    Fintype.card (ctx.AuxPortAtt v' x') ≤ 132 * ctx.F * (ctx.B / ctx.u) ∧
    ctx.cellNumIntBundles v' x' ≤ 132 * ctx.F * (ctx.B / ctx.u) ∧
    (∑ ib : Fin (ctx.cellNumIntBundles v' x'), ctx.cellIntBundleWidth v' x' ib) ≤ 66 * ctx.F * ctx.B := by
  have hArity_eq : (∑ a : Fin (ctx.cellNumAux v' x'), ctx.auxArity (ctx.cellAuxType v' x' a)) =
      Fintype.card (ctx.AuxPortAtt v' x') * ctx.u := by
    dsimp only [AuxPortAtt]; rw [Fintype.card_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.card_fin]; exact ctx.auxArity_eq_mul _
  have hInt_sum : (∑ ib : Fin (ctx.cellNumIntBundles v' x'), ctx.cellIntBundleWidth v' x' ib) =
      ctx.cellNumIntBundles v' x' * ctx.u := by
    simp [cellIntBundleWidth]
  have hAuxAtt : Fintype.card (ctx.AuxPortAtt v' x') =
      ∑ ax : ctx.CellAux v' x', ctx.auxPortCount (ctx.cellAuxTypeOf v' x' ax) := by
    dsimp only [AuxPortAtt]; rw [Fintype.card_sigma]
    refine Fintype.sum_equiv (Fintype.equivFin (ctx.CellAux v' x')).symm _ _ fun a => ?_
    rw [Fintype.card_fin]; rfl
  have h := ctx.active_cell_aux_int_bounds_at (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'
  refine ⟨?_, by rw [hArity_eq, hAuxAtt]; exact h.2.1, ?_, ?_, by rw [hInt_sum]; exact h.2.2⟩
  · have h1 : ctx.cellNumAux v' x' ≤ 2 * (44 * ctx.F) * (ctx.B / ctx.u) :=
      ctx.card_mul_u_le_to_div (K := 44 * ctx.F) h.1
    exact le_trans h1 (le_of_eq (by ring))
  · have h2 : Fintype.card (ctx.AuxPortAtt v' x') ≤ 2 * (66 * ctx.F) * (ctx.B / ctx.u) :=
      ctx.card_mul_u_le_to_div (K := 66 * ctx.F) (by rw [hAuxAtt]; exact h.2.1)
    exact le_trans h2 (le_of_eq (by ring))
  · have h3 : ctx.cellNumIntBundles v' x' ≤ 2 * (66 * ctx.F) * (ctx.B / ctx.u) :=
      ctx.card_mul_u_le_to_div (K := 66 * ctx.F) h.2.2
    exact le_trans h3 (le_of_eq (by ring))

private lemma cellNumAtt_le_of_0u (h0u : ∀ e x, ctx.width e x = 0 ∨ ctx.u ≤ ctx.width e x)
    (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool) :
    ctx.cellNumAtt v' x' ≤ ctx.c_B_res * (ctx.B / ctx.u) := by
  have h1 : Fintype.card (ctx.MemActAtt v' x') ≤ 6 * ctx.F * (ctx.B / ctx.u) := by
    have := ctx.card_mul_u_le_to_div (K := 3 * ctx.F) (ctx.memActAtt_card_mul_u_le v' x')
    nlinarith
  have h2 := ctx.memTethAtt_card_le_of_0u h0u v' x'
  have h3 := (ctx.active_cell_aux_int_bounds v' x').2.2.1
  have hcb : 200 * ctx.F ≤ ctx.c_B_res := by dsimp only [c_B_res]; nlinarith
  have hcard : ctx.cellNumAtt v' x' =
      Fintype.card (ctx.MemActAtt v' x') + Fintype.card (ctx.MemTethAtt v' x') + Fintype.card (ctx.AuxPortAtt v' x') := by
    dsimp only [cellNumAtt, CellAtt]; simp [Fintype.card_sum, Nat.add_assoc]
  rw [hcard]
  have hle : 144 * ctx.F * (ctx.B / ctx.u) ≤ ctx.c_B_res * (ctx.B / ctx.u) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

private lemma int_bundle_fanout_le_two_at (v : Fin ctx.H) (ls : ctx.LSlot)
    (x' : Fin ctx.μ_out → Bool) (ib0 : ctx.CellIntAt v ls x') :
    (Finset.univ.filter fun p : Σ ax : ctx.CellAuxAt v ls x', Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) =>
      ctx.auxSlotTargetAt v ls x' p.1 p.2 = Sum.inl ib0).card ≤ 2 := by
  cases ls with
  | rotVert p_lo rv =>
    by_cases hg : ctx.isGoodAt v p_lo x'
    · have hfF : ctx.isFrozen v = false := hg.1
      have hnf : ¬(ctx.isFrozen v = true) := by rw [hfF]; decide
      have hIntEq : ctx.RotIntBundle rv = ctx.CellIntAt v (.rotVert p_lo rv) x' := by
        unfold CellIntAt; dsimp only; rw [if_pos hg]
      have hAuxEq : ctx.CellAuxAt v (.rotVert p_lo rv) x' = ctx.RotVertAux rv := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]
      have cast_inj : ∀ {α β : Type} (h : α = β) {a b : α}, cast h a = cast h b → a = b := by
        intro _ _ h _ _ e; cases h; exact e
      have cast_symm_cancel : ∀ {α β : Type} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
        intro _ _ h _; cases h; rfl
      let ibR : ctx.RotIntBundle rv := cast hIntEq.symm ib0
      have hib0_eq : cast hIntEq ibR = ib0 := cast_symm_cancel hIntEq ib0
      set S := Finset.univ.filter fun p : Σ ax : ctx.CellAuxAt v (.rotVert p_lo rv) x',
          Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax)) =>
        ctx.auxSlotTargetAt v (.rotVert p_lo rv) x' p.1 p.2 = Sum.inl ib0
      have hdec : ∀ (p : Σ ax : ctx.CellAuxAt v (.rotVert p_lo rv) x',
            Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax))),
          ctx.auxSlotTargetAt v (.rotVert p_lo rv) x' p.1 p.2 = Sum.inl ib0 →
          (∀ lp, ibR = Sum.inl lp → (cast hAuxEq p.1 = Sum.inl lp.1 ∧ p.2.1 = lp.2.1.1) ∨ (cast hAuxEq p.1 = Sum.inr lp ∧ p.2.1 = 0)) ∧
          (∀ lie, ibR = Sum.inr lie → cast hAuxEq p.1 = Sum.inl lie.1 ∧ ∃ hdeg : p.2.1 < ctx.ℛ.deg rv, ctx.ℛ.wire rv ⟨p.2.1, hdeg⟩ = Sum.inl lie.2.1) := by
        intro ⟨ax, sl⟩ hst
        unfold auxSlotTargetAt at hst; rw [dif_neg hnf] at hst; dsimp only at hst; rw [dif_pos hg] at hst
        have htype_inl : ∀ l, cast hAuxEq ax = Sum.inl l →
            ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax = ⟨3 + rv.1, by dsimp only [numAuxTypes]; have := rv.2; omega⟩ := by
          intro l hl; unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
          exact (congrArg (ctx.rotVertAuxType v p_lo rv x') hl)
        have hpc_inr : ∀ lp', cast hAuxEq ax = Sum.inr lp' →
            ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax) = 1 := by
          intro lp' hlp; unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
          rw [congrArg (ctx.rotVertAuxType v p_lo rv x') hlp]; unfold rotVertAuxType; dsimp only
          split_ifs <;> (unfold auxPortCount; simp)
        have hstep_tgt : ∀ (axR : ctx.RotVertAux rv) (heq : axR = cast hAuxEq ax),
            (match hax0 : axR with
             | Sum.inr lp => (Sum.inl (cast hIntEq (Sum.inl lp)) : ctx.AuxTargetAt v (.rotVert p_lo rv) x')
             | Sum.inl l =>
               have hslot_deg : sl.1 < ctx.ℛ.deg rv := by
                 have h1 : sl.1 < ctx.auxPortCount ⟨3 + rv.1, by dsimp only [numAuxTypes]; have := rv.2; omega⟩ :=
                   Nat.lt_of_lt_of_eq sl.2 (congrArg ctx.auxPortCount (htype_inl l (heq.symm.trans hax0)))
                 exact Nat.lt_of_lt_of_eq h1 (ctx.auxPortCount_rotVert rv)
               ctx.auxTarget_rotVert v p_lo rv x' hg l ⟨sl.1, hslot_deg⟩) = Sum.inl ib0 →
            (∀ lp', axR = Sum.inr lp' → Sum.inl (cast hIntEq (Sum.inl lp')) = (Sum.inl ib0 : ctx.AuxTargetAt v (.rotVert p_lo rv) x')) ∧
            (∀ l (hdeg : sl.1 < ctx.ℛ.deg rv), axR = Sum.inl l → ctx.auxTarget_rotVert v p_lo rv x' hg l ⟨sl.1, hdeg⟩ = Sum.inl ib0) := by
          intro axR heq h1
          cases axR with
          | inr lp => exact ⟨(fun _ h => by cases h; exact h1), (fun _ _ h => by cases h)⟩
          | inl l => exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h; exact h1)⟩
        cases hax : cast hAuxEq ax with
        | inr lp' =>
          have hst' := (hstep_tgt (cast hAuxEq ax) rfl hst).1 lp' hax
          have hib_eq : (Sum.inl lp' : ctx.RotIntBundle rv) = ibR := cast_inj hIntEq ((Sum.inl.inj hst').trans hib0_eq.symm)
          have hsl0 : sl.1 = 0 := by
            have hlt1 : sl.1 < 1 := Nat.lt_of_lt_of_eq sl.2 (hpc_inr lp' hax)
            omega
          exact ⟨fun lp hlp => Or.inr ⟨congrArg Sum.inr (Sum.inl.inj (hib_eq.trans hlp)), hsl0⟩,
            fun lie hlie => by exfalso; have := hib_eq.trans hlie; cases this⟩
        | inl l =>
          have hdeg : sl.1 < ctx.ℛ.deg rv := by
            have hlt : sl.1 < ctx.auxPortCount ⟨3 + rv.1, by dsimp only [numAuxTypes]; have := rv.2; omega⟩ :=
              Nat.lt_of_lt_of_eq sl.2 (congrArg ctx.auxPortCount (htype_inl l hax))
            exact Nat.lt_of_lt_of_eq hlt (ctx.auxPortCount_rotVert rv)
          have hst' := (hstep_tgt (cast hAuxEq ax) rfl hst).2 l hdeg hax
          unfold auxTarget_rotVert at hst'; dsimp only at hst'
          split at hst'
          · rename_i ie hw
            split_ifs at hst' with hloc
            · have hib_eq : (Sum.inr (l, ⟨ie, hloc, (rotInt_local_owner ctx.ℛ ctx.hℛ_touch ie hloc rv ⟨sl.1, hdeg⟩ hw).symm⟩) :
                  ctx.RotIntBundle rv) = ibR := cast_inj hIntEq ((Sum.inl.inj hst').trans hib0_eq.symm)
              refine ⟨(fun lp hlp => by exfalso; have := hib_eq.trans hlp; cases this),
                (fun lie hlie => ?_)⟩
              have hpair := Sum.inr.inj (hib_eq.trans hlie)
              have hl_eq : l = lie.1 := (Prod.mk.inj hpair).1
              have hie_eq : ie = lie.2.1 := congrArg Subtype.val (Prod.mk.inj hpair).2
              exact ⟨congrArg Sum.inl hl_eq, hdeg, hw.trans (congrArg Sum.inl hie_eq)⟩
          · rename_i extBit hw
            split_ifs at hst' with h1 h2
            · have hib_eq : (Sum.inl (l, ⟨⟨sl.1, hdeg⟩, by unfold isRotTagPort; rw [hw]; exact decide_eq_true h1⟩) :
                  ctx.RotIntBundle rv) = ibR := cast_inj hIntEq ((Sum.inl.inj hst').trans hib0_eq.symm)
              refine ⟨(fun lp hlp => Or.inl ?_), (fun lie hlie => by exfalso; have := hib_eq.trans hlie; cases this)⟩
              have hpair := Sum.inl.inj (hib_eq.trans hlp)
              have hl_eq : l = lp.1 := (Prod.mk.inj hpair).1
              have hp_eq : sl.1 = lp.2.1.1 := congrArg (fun z : ctx.RotTagPort rv => z.1.1) (Prod.mk.inj hpair).2
              exact ⟨congrArg Sum.inl hl_eq, hp_eq⟩
      cases hib : ibR with
      | inl lp =>
        have hle : S.card ≤ (Finset.univ : Finset Bool).card := by
          refine Finset.card_le_card_of_injOn (fun p => (cast hAuxEq p.1).isLeft) (fun _ _ => Finset.mem_univ _) ?_
          intro p₁ hp₁ p₂ hp₂ hbeq
          have d₁ := (hdec p₁ (Finset.mem_filter.mp hp₁).2).1 lp hib
          have d₂ := (hdec p₂ (Finset.mem_filter.mp hp₂).2).1 lp hib
          rcases d₁ with ⟨ha1, hs1⟩ | ⟨ha1, hs1⟩ <;> rcases d₂ with ⟨ha2, hs2⟩ | ⟨ha2, hs2⟩
          · have hax := cast_inj hAuxEq (ha1.trans ha2.symm)
            rcases p₁ with ⟨ax₁, sl₁⟩; rcases p₂ with ⟨ax₂, sl₂⟩; dsimp only at hax hs1 hs2; subst hax
            exact congrArg (Sigma.mk ax₁) (Fin.ext (hs1.trans hs2.symm))
          · exfalso; dsimp only at hbeq; rw [ha1, ha2] at hbeq; cases hbeq
          · exfalso; dsimp only at hbeq; rw [ha1, ha2] at hbeq; cases hbeq
          · have hax := cast_inj hAuxEq (ha1.trans ha2.symm)
            rcases p₁ with ⟨ax₁, sl₁⟩; rcases p₂ with ⟨ax₂, sl₂⟩; dsimp only at hax hs1 hs2; subst hax
            exact congrArg (Sigma.mk ax₁) (Fin.ext (hs1.trans hs2.symm))
        simpa using hle
      | inr lie =>
        set T := Finset.univ.filter fun vp : Σ v₀ : Fin ctx.ℛ.numVerts, Fin (ctx.ℛ.deg v₀) =>
          ctx.ℛ.wire vp.1 vp.2 = Sum.inl lie.2.1
        rw [← Finset.card_attach]
        have hle : S.attach.card ≤ T.card := by
          refine Finset.card_le_card_of_injOn (fun p =>
            have hd := (hdec p.1 (Finset.mem_filter.mp p.2).2).2 lie hib
            ⟨rv, ⟨p.1.2.1, hd.2.choose⟩⟩) ?_ ?_
          · intro p _
            have hd := (hdec p.1 (Finset.mem_filter.mp p.2).2).2 lie hib
            rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hd.2.choose_spec⟩
          · intro ⟨p₁, hp₁⟩ _ ⟨p₂, hp₂⟩ _ hvp
            have d₁ := (hdec p₁ (Finset.mem_filter.mp hp₁).2).2 lie hib
            have d₂ := (hdec p₂ (Finset.mem_filter.mp hp₂).2).2 lie hib
            have hax := cast_inj hAuxEq (d₁.1.trans d₂.1.symm)
            have hsl : p₁.2.1 = p₂.2.1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hvp).2)
            apply Subtype.ext; rcases p₁ with ⟨ax₁, sl₁⟩; rcases p₂ with ⟨ax₂, sl₂⟩
            dsimp only at hax hsl; subst hax; exact congrArg (Sigma.mk ax₁) (Fin.ext hsl)
        exact le_trans hle (ctx.ℛ.int_deg_le_two lie.2.1)
    · have hE : IsEmpty (ctx.CellIntAt v (.rotVert p_lo rv) x') := by unfold CellIntAt; dsimp only; rw [if_neg hg]; exact Fin.isEmpty
      exact hE.elim ib0
  | colSlot _ | zeroAct _ | inTerm _ _ | outTerm _ _ | inRowT _ _ _ | outRowT _ _ _ | contUpT _ _ _ | contLoT _ _ _ | badTree _ _ =>
    exact Fin.elim0 ib0

private lemma int_bundle_fanout_le_two (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (ib : Fin (ctx.cellNumIntBundles v' x')) :
    (Finset.univ.filter fun j : Fin (ctx.cellNumAtt v' x') =>
      ctx.cellAtt v' x' j 5 = 0 ∧ ctx.cellAtt v' x' j 6 = ib.1).card ≤ 2 := by
  set ib0 := (Fintype.equivFin (ctx.CellInt v' x')).symm ib
  set S := Finset.univ.filter fun j : Fin (ctx.cellNumAtt v' x') =>
    ctx.cellAtt v' x' j 5 = 0 ∧ ctx.cellAtt v' x' j 6 = ib.1
  have haux_only : ∀ j ∈ S, ∃ (a : Fin (ctx.cellNumAux v' x'))
      (slot : Fin (ctx.auxPortCount (ctx.cellAuxType v' x' a))),
      (Fintype.equivFin (ctx.CellAtt v' x')).symm j = Sum.inr (Sum.inr ⟨a, slot⟩) ∧
      ctx.auxSlotTargetAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'
        ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot = Sum.inl ib0 := by
    intro j hj
    have h56 := (Finset.mem_filter.mp hj).2
    dsimp only [cellAtt] at h56
    cases hcat : (Fintype.equivFin (ctx.CellAtt v' x')).symm j with
    | inl ma => rw [hcat] at h56; simp [cellAttFields] at h56
    | inr r =>
      cases r with
      | inl mt => rw [hcat] at h56; simp [cellAttFields] at h56
      | inr ap =>
        rcases ap with ⟨a, slot⟩
        rw [hcat] at h56; dsimp only [cellAttFields] at h56
        cases htgt : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot with
        | inr tgt => rw [htgt] at h56; simp at h56
        | inl ib' =>
          rw [htgt] at h56; simp only [Matrix.cons_val] at h56
          have hib_eq : ib' = ib0 := (Equiv.eq_symm_apply (Fintype.equivFin (ctx.CellInt v' x'))).mpr (Fin.ext h56.2)
          have hstAt : ctx.auxSlotTargetAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'
              ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot = Sum.inl ib' := by
            unfold auxSlotTarget at htgt; dsimp only at htgt
            cases h2 : ctx.auxSlotTargetAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'
                ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot with
            | inl ib'' => rw [h2] at htgt; exact congrArg Sum.inl (Sum.inl.inj htgt)
            | inr tgt => rcases tgt with ⟨ao, hw, hend⟩; rw [h2] at htgt; cases htgt
          exact ⟨a, slot, rfl, hib_eq ▸ hstAt⟩
  rw [← Finset.card_attach]
  have hle : S.attach.card ≤ (Finset.univ.filter fun p : Σ ax : ctx.CellAuxAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x',
      Fin (ctx.auxPortCount (ctx.cellAuxTypeAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ax)) =>
      ctx.auxSlotTargetAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' p.1 p.2 = Sum.inl ib0).card := by
    refine Finset.card_le_card_of_injOn (fun p =>
      ⟨(Fintype.equivFin (ctx.CellAux v' x')).symm (haux_only p.1 p.2).choose,
        (haux_only p.1 p.2).choose_spec.choose⟩) ?_ ?_
    · intro p _
      rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, (haux_only p.1 p.2).choose_spec.choose_spec.2⟩
    · intro ⟨j₁, hj₁⟩ _ ⟨j₂, hj₂⟩ _ heq
      set a₁ := (haux_only j₁ hj₁).choose; set sl₁ := (haux_only j₁ hj₁).choose_spec.choose
      have hs₁ := (haux_only j₁ hj₁).choose_spec.choose_spec
      set a₂ := (haux_only j₂ hj₂).choose; set sl₂ := (haux_only j₂ hj₂).choose_spec.choose
      have hs₂ := (haux_only j₂ hj₂).choose_spec.choose_spec
      have ha : a₁ = a₂ := (Fintype.equivFin (ctx.CellAux v' x')).symm.injective (congrArg Sigma.fst heq)
      have hheq := (Sigma.mk.inj heq).2
      apply Subtype.ext; apply (Fintype.equivFin (ctx.CellAtt v' x')).symm.injective
      rw [hs₁.1, hs₂.1]; congr 2
      have hsig_mk : ∀ (x y : Fin (ctx.cellNumAux v' x'))
          (sx : Fin (ctx.auxPortCount (ctx.cellAuxType v' x' x)))
          (sy : Fin (ctx.auxPortCount (ctx.cellAuxType v' x' y))),
          x = y → HEq sx sy → (⟨x, sx⟩ : ctx.AuxPortAtt v' x') = ⟨y, sy⟩ := by
        rintro x _ sx sy rfl h; exact congrArg (Sigma.mk x) (eq_of_heq h)
      exact hsig_mk a₁ a₂ sl₁ sl₂ ha hheq
  exact le_trans hle (ctx.int_bundle_fanout_le_two_at (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ib0)

private lemma edgeWidthAt_le_B (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (q : Fin (ctx.cellNumIn v' x'))
    (e : Fin ctx.E) (isDst : Bool)
    (he : if isDst then ctx.dst e = (ctx.cellInList v' x' q).1 else ctx.src e = (ctx.cellInList v' x' q).1) :
    ctx.edgeWidthAt e isDst (ctx.cellInList v' x' q).2 ≤ ctx.B := by
  have hvf := (ctx.active_cell_member_props v' x' q).1
  have h1 := ctx.hActLoad (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 hvf
  have h2 := ctx.hLoadCap (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2
  have h3 : ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 +
            ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 ≤ ctx.B :=
    Nat.le_of_mul_le_mul_left (le_trans h1 h2) ctx.hS1
  cases isDst
  · dsimp only [edgeWidthAt]; simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
    have hle : ctx.width e (ctx.cellInList v' x' q).2 ≤ ctx.outWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 :=
      Finset.single_le_sum (f := fun e' => ctx.width e' (ctx.cellInList v' x' q).2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    omega
  · dsimp only [edgeWidthAt]; simp only [↓reduceIte] at he ⊢
    have hle : ctx.width e (xorVec (ctx.cellInList v' x' q).2 (ctx.shift e)) ≤
        ctx.inWidth (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 :=
      Finset.single_le_sum (f := fun e' => ctx.width e' (xorVec (ctx.cellInList v' x' q).2 (ctx.shift e'))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    omega

private lemma att_field_bounds (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (j : Fin (ctx.cellNumAtt v' x')) :
    ctx.cellAtt v' x' j 0 ≤ 1 ∧
    (ctx.cellAtt v' x' j 0 = 0 →
      ctx.cellAtt v' x' j 1 < ctx.cellNumIn v' x' ∧
      ctx.cellAtt v' x' j 2 < ctx.E ∧ ctx.cellAtt v' x' j 3 ≤ 1) ∧
    (ctx.cellAtt v' x' j 0 = 1 →
      ctx.cellAtt v' x' j 1 < ctx.cellNumAux v' x') ∧
    ctx.cellAtt v' x' j 4 ≤ 3 * ctx.B ∧
    ctx.cellAtt v' x' j 5 ≤ 1 ∧
    (ctx.cellAtt v' x' j 5 = 0 → ctx.cellAtt v' x' j 6 < ctx.cellNumIntBundles v' x') ∧
    (ctx.cellAtt v' x' j 5 = 1 → ctx.cellAtt v' x' j 6 < ctx.numAtomOuter) := by
  dsimp only [cellAtt]
  cases h : (Fintype.equivFin (ctx.CellAtt v' x')).symm j with
  | inl ma =>
    dsimp only [cellAttFields]
    have hch_mul : ma.1.2.2.2.1 * ctx.u ≤ ctx.B := by
      have h1 : ma.1.2.2.2.1 * ctx.u ≤ (ctx.edgeWidthAt ma.1.2.1 ma.1.2.2.1 (ctx.cellInList v' x' ma.1.1).2 / ctx.u) * ctx.u :=
        Nat.mul_le_mul_right _ (le_of_lt ma.2.2.2)
      exact le_trans h1 (le_trans (Nat.div_mul_le_self _ _) (ctx.edgeWidthAt_le_B v' x' ma.1.1 ma.1.2.1 ma.1.2.2.1 ma.2.2.1))
    refine ⟨by simp, fun _ => ⟨ma.1.1.2, ma.1.2.1.2, by dsimp only [Matrix.cons_val]; split_ifs <;> omega⟩,
      fun h0 => by simp at h0, by simp; omega, by simp, fun h5 => by simp at h5, fun _ => (ctx.atomEquiv _).2⟩
  | inr r =>
    cases r with
    | inl mt =>
      dsimp only [cellAttFields]
      refine ⟨by simp, fun _ => ⟨mt.1.1.2, mt.1.2.1.2, by dsimp only [Matrix.cons_val]; split_ifs <;> omega⟩,
        fun h0 => by simp at h0, by simp, by simp, fun h5 => by simp at h5, fun _ => (ctx.atomEquiv _).2⟩
    | inr ap =>
      rcases ap with ⟨a, slot⟩
      dsimp only [cellAttFields]
      have hsl_le : slot.1 * ctx.u ≤ 3 * ctx.B := by
        have h1 : slot.1 ≤ 3 := le_trans (le_of_lt slot.2) (ctx.auxPortCount_le_three _)
        exact le_trans (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_left 3 ctx.huB)
      cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot with
      | inl ib =>
        refine ⟨by simp, fun h0 => by simp at h0, fun _ => a.2, by simp; exact hsl_le,
          by simp, fun _ => (Fintype.equivFin _ ib).2, fun h5 => by simp at h5⟩
      | inr tgt =>
        refine ⟨by simp, fun h0 => by simp at h0, fun _ => a.2, by simp; exact hsl_le,
          by simp, fun h5 => by simp at h5, fun _ => (ctx.atomEquiv tgt.1).2⟩

private lemma att_sound_dir (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (q : Fin (ctx.cellNumIn v' x'))
    (e : Fin ctx.E) (isDst : Bool)
    (he : if isDst then ctx.dst e = (ctx.cellInList v' x' q).1 else ctx.src e = (ctx.cellInList v' x' q).1)
    (bit : Fin (ctx.edgeWidthAt e isDst (ctx.cellInList v' x' q).2)) :
    ∃ j : Fin (ctx.cellNumAtt v' x'),
      ctx.cellAtt v' x' j 0 = 0 ∧ ctx.cellAtt v' x' j 1 = q.1 ∧
      ctx.cellAtt v' x' j 2 = e.1 ∧ ctx.cellAtt v' x' j 3 = (if isDst then 1 else 0) ∧
      ctx.cellAtt v' x' j 4 ≤ bit.1 ∧
      Sum.casesOn (motive := fun _ => Prop) (ctx.inPortWireDir v' x' q e isDst he bit)
        (fun p => ctx.cellAtt v' x' j 5 = 0 ∧ ctx.cellAtt v' x' j 6 = p.1.1 ∧ bit.1 = ctx.cellAtt v' x' j 4 + p.2.1)
        (fun op =>
          ∃ (ao : Fin ctx.numAtomOuter) (off : Fin (ctx.atomWWidth (ctx.atomEquiv.symm ao))),
            ctx.cellAtt v' x' j 5 = 1 ∧ ctx.cellAtt v' x' j 6 = ao.1 ∧
            bit.1 = ctx.cellAtt v' x' j 4 + off.1 ∧
            Sum.casesOn (motive := fun _ => Prop) op
              (fun p => p.1 = ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) ∧
                        p.2.2.1 = ctx.atomWOff (ctx.atomEquiv.symm ao) + off.1)
              (fun p => p.1 = ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) ∧
                        p.2.2.1 = ctx.atomWOff (ctx.atomEquiv.symm ao) + off.1)) := by
  by_cases hact : ctx.isActEdge e = true
  · set mem := (Fintype.equivFin (ctx.CellMember v' x')).symm q
    have hdiv := ctx.hDiv e (if isDst then xorVec mem.1.2 (ctx.shift e) else mem.1.2) hact
    have hw_eq : ctx.edgeWidthAt e isDst mem.1.2 = ctx.u * (ctx.edgeWidthAt e isDst mem.1.2 / ctx.u) := by
      have h' : ctx.u ∣ ctx.edgeWidthAt e isDst mem.1.2 := by cases isDst <;> exact hdiv
      exact (Nat.mul_div_cancel' h').symm
    have hch_lt : bit.1 / ctx.u < ctx.edgeWidthAt e isDst mem.1.2 / ctx.u :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq bit.2 hw_eq)
    have hch_B : bit.1 / ctx.u < ctx.B := by
      cases isDst
      · exact ctx.width_div_u_lt_B e mem.1.2 hact hch_lt
      · exact ctx.width_div_u_lt_B e (xorVec mem.1.2 (ctx.shift e)) hact hch_lt
    let ma : ctx.MemActAtt v' x' := ⟨(q, e, isDst, ⟨bit.1 / ctx.u, hch_B⟩), hact, he, hch_lt⟩
    let j := Fintype.equivFin (ctx.CellAtt v' x') (Sum.inl ma)
    refine ⟨j, ?_⟩
    have hj : ctx.cellAtt v' x' j = ctx.cellAttFields v' x' (Sum.inl ma) := by
      dsimp only [cellAtt, j]; rw [Equiv.symm_apply_apply]
    rw [hj]; unfold inPortWireDir; rw [dif_pos hact]; dsimp only [cellAttFields]
    set tgt := ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt
    refine ⟨rfl, rfl, rfl, rfl, Nat.div_mul_le_self bit.1 ctx.u, ?_⟩
    refine ⟨ctx.atomEquiv tgt.1,
      ⟨bit.1 % ctx.u, by rw [Equiv.symm_apply_apply, tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩,
      rfl, rfl, by simp only [Matrix.cons_val]; exact (Nat.div_add_mod' bit.1 ctx.u).symm, ?_⟩
    simpa only [Equiv.symm_apply_apply] using ctx.outPortOfAtom_spec v' x' tgt.1 tgt.2.2
      ⟨bit.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩
  · set mem := (Fintype.equivFin (ctx.CellMember v' x')).symm q
    have hteth : ctx.isTether e = true := by
      have hf : ctx.isFrozen (if isDst then ctx.dst e else ctx.src e) = false := by
        have h : (if isDst then ctx.dst e else ctx.src e) = mem.1.1 := by cases isDst <;> exact he
        rw [h]; exact mem.2.1
      cases isDst <;> dsimp only [isActEdge, isTether] at hact ⊢ <;>
        (cases h1 : ctx.isFrozen (ctx.src e) <;> cases h2 : ctx.isFrozen (ctx.dst e) <;> simp [h1, h2] at hf hact ⊢)
    have hwpos : 0 < ctx.edgeWidthAt e isDst mem.1.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
    let mt : ctx.MemTethAtt v' x' := ⟨(q, e, isDst), hteth, he, hwpos⟩
    let j := Fintype.equivFin (ctx.CellAtt v' x') (Sum.inr (Sum.inl mt))
    refine ⟨j, ?_⟩
    have hj : ctx.cellAtt v' x' j = ctx.cellAttFields v' x' (Sum.inr (Sum.inl mt)) := by
      dsimp only [cellAtt, j]; rw [Equiv.symm_apply_apply]
    rw [hj]; unfold inPortWireDir; rw [dif_neg hact]; dsimp only [cellAttFields]
    set tgt := ctx.memTethTarget v' x' mem e isDst hteth he hwpos
    refine ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, ?_⟩
    refine ⟨ctx.atomEquiv tgt.1,
      ⟨bit.1, by rw [Equiv.symm_apply_apply, tgt.2.1]; exact bit.2⟩,
      rfl, rfl, by simp, ?_⟩
    simpa only [Equiv.symm_apply_apply] using ctx.outPortOfAtom_spec v' x' tgt.1 tgt.2.2
      ⟨bit.1, by rw [tgt.2.1]; exact bit.2⟩

private lemma auxPortWire_eq_inl (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (a : Fin (ctx.cellNumAux v' x'))
    (p : Fin (ctx.auxArity (ctx.cellAuxType v' x' a)))
    (slot : Fin (ctx.auxPortCount (ctx.cellAuxType v' x' a))) (hdiv : p.1 / ctx.u = slot.1)
    (ib : ctx.CellInt v' x')
    (ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot = Sum.inl ib) :
    ctx.auxPortWire v' x' a p = Sum.inl ⟨Fintype.equivFin (ctx.CellInt v' x') ib, ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩⟩ := by
  unfold auxPortWire; dsimp only
  let R := (Σ ib' : Fin (ctx.cellNumIntBundles v' x'), Fin (ctx.cellIntBundleWidth v' x' ib')) ⊕ ctx.OutPort v' x'
  have hstep : ∀ (s : Fin (ctx.auxPortCount (ctx.cellAuxType v' x' a))), s = slot →
      (match ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) s with
       | Sum.inl ib' => (Sum.inl ⟨Fintype.equivFin (ctx.CellInt v' x') ib', ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩⟩ : R)
       | Sum.inr tgt => (Sum.inr (ctx.outPortOfAtom v' x' tgt.1 tgt.2.2 ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩) : R)) =
      (Sum.inl ⟨Fintype.equivFin (ctx.CellInt v' x') ib, ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩⟩ : R) := by
    rintro _ rfl; rw [ht]
  exact hstep _ (Fin.ext hdiv)

private lemma auxPortWire_eq_inr (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (a : Fin (ctx.cellNumAux v' x'))
    (p : Fin (ctx.auxArity (ctx.cellAuxType v' x' a)))
    (slot : Fin (ctx.auxPortCount (ctx.cellAuxType v' x' a))) (hdiv : p.1 / ctx.u = slot.1)
    (tgt : { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧ (ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x')) })
    (ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot = Sum.inr tgt) :
    ctx.auxPortWire v' x' a p =
      Sum.inr (ctx.outPortOfAtom v' x' tgt.1 tgt.2.2 ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩) := by
  unfold auxPortWire; dsimp only
  let R := (Σ ib' : Fin (ctx.cellNumIntBundles v' x'), Fin (ctx.cellIntBundleWidth v' x' ib')) ⊕ ctx.OutPort v' x'
  have hstep : ∀ (s : Fin (ctx.auxPortCount (ctx.cellAuxType v' x' a))), s = slot →
      (match ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) s with
       | Sum.inl ib' => (Sum.inl ⟨Fintype.equivFin (ctx.CellInt v' x') ib', ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩⟩ : R)
       | Sum.inr tgt' => (Sum.inr (ctx.outPortOfAtom v' x' tgt'.1 tgt'.2.2 ⟨p.1 % ctx.u, by rw [tgt'.2.1]; exact Nat.mod_lt _ ctx.hu1⟩) : R)) =
      (Sum.inr (ctx.outPortOfAtom v' x' tgt.1 tgt.2.2 ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩) : R) := by
    rintro _ rfl; rw [ht]
  exact hstep _ (Fin.ext hdiv)

private lemma att_sound_aux (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (a : Fin (ctx.cellNumAux v' x'))
    (p : Fin (ctx.auxArity (ctx.cellAuxType v' x' a))) :
    ∃ j : Fin (ctx.cellNumAtt v' x'),
      ctx.cellAtt v' x' j 0 = 1 ∧ ctx.cellAtt v' x' j 1 = a.1 ∧
      ctx.cellAtt v' x' j 4 ≤ p.1 ∧
      Sum.casesOn (motive := fun _ => Prop) (ctx.auxPortWire v' x' a p)
        (fun q => ctx.cellAtt v' x' j 5 = 0 ∧ ctx.cellAtt v' x' j 6 = q.1.1 ∧ p.1 = ctx.cellAtt v' x' j 4 + q.2.1)
        (fun op =>
          ∃ (ao : Fin ctx.numAtomOuter) (off : Fin (ctx.atomWWidth (ctx.atomEquiv.symm ao))),
            ctx.cellAtt v' x' j 5 = 1 ∧ ctx.cellAtt v' x' j 6 = ao.1 ∧
            p.1 = ctx.cellAtt v' x' j 4 + off.1 ∧
            Sum.casesOn (motive := fun _ => Prop) op
              (fun q => q.1 = ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) ∧
                        q.2.2.1 = ctx.atomWOff (ctx.atomEquiv.symm ao) + off.1)
              (fun q => q.1 = ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) ∧
                        q.2.2.1 = ctx.atomWOff (ctx.atomEquiv.symm ao) + off.1)) := by
  have hslot_lt : p.1 / ctx.u < ctx.auxPortCount (ctx.cellAuxType v' x' a) :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))
  let slot : Fin (ctx.auxPortCount (ctx.cellAuxType v' x' a)) := ⟨p.1 / ctx.u, hslot_lt⟩
  let j := Fintype.equivFin (ctx.CellAtt v' x') (Sum.inr (Sum.inr ⟨a, slot⟩))
  refine ⟨j, ?_⟩
  have hj : ctx.cellAtt v' x' j = ctx.cellAttFields v' x' (Sum.inr (Sum.inr ⟨a, slot⟩)) := by
    dsimp only [cellAtt, j]; rw [Equiv.symm_apply_apply]
  rw [hj]; dsimp only [cellAttFields]
  cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot with
  | inl ib =>
    rw [ctx.auxPortWire_eq_inl v' x' a p slot rfl ib ht]
    refine ⟨rfl, rfl, Nat.div_mul_le_self p.1 ctx.u, rfl, rfl, (Nat.div_add_mod' p.1 ctx.u).symm⟩
  | inr tgt =>
    rw [ctx.auxPortWire_eq_inr v' x' a p slot rfl tgt ht]
    refine ⟨rfl, rfl, Nat.div_mul_le_self p.1 ctx.u,
      ctx.atomEquiv tgt.1, ⟨p.1 % ctx.u, by rw [Equiv.symm_apply_apply, tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩,
      rfl, rfl, (Nat.div_add_mod' p.1 ctx.u).symm, ?_⟩
    simpa only [Equiv.symm_apply_apply] using ctx.outPortOfAtom_spec v' x' tgt.1 tgt.2.2
      ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩

private lemma att_uniq_dir (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (j : Fin (ctx.cellNumAtt v' x'))
    (q : Fin (ctx.cellNumIn v' x')) (e : Fin ctx.E) (isDst : Bool)
    (he : if isDst then ctx.dst e = (ctx.cellInList v' x' q).1 else ctx.src e = (ctx.cellInList v' x' q).1)
    (bit : Fin (ctx.edgeWidthAt e isDst (ctx.cellInList v' x' q).2))
    (h0 : ctx.cellAtt v' x' j 0 = 0) (h1 : ctx.cellAtt v' x' j 1 = q.1)
    (h2 : ctx.cellAtt v' x' j 2 = e.1) (h3 : ctx.cellAtt v' x' j 3 = (if isDst then 1 else 0))
    (h4 : ctx.cellAtt v' x' j 4 ≤ bit.1) :
    (∀ (_h5 : ctx.cellAtt v' x' j 5 = 0) (hlt : ctx.cellAtt v' x' j 6 < ctx.cellNumIntBundles v' x'),
      bit.1 < ctx.cellAtt v' x' j 4 + ctx.cellIntBundleWidth v' x' ⟨ctx.cellAtt v' x' j 6, hlt⟩ →
      Sum.casesOn (motive := fun _ => Prop) (ctx.inPortWireDir v' x' q e isDst he bit)
        (fun p => p.1.1 = ctx.cellAtt v' x' j 6 ∧ bit.1 = ctx.cellAtt v' x' j 4 + p.2.1) (fun _ => False)) ∧
    (∀ (_h5 : ctx.cellAtt v' x' j 5 = 1) (hlt : ctx.cellAtt v' x' j 6 < ctx.numAtomOuter),
      bit.1 < ctx.cellAtt v' x' j 4 + ctx.atomWWidth (ctx.atomEquiv.symm ⟨ctx.cellAtt v' x' j 6, hlt⟩) →
      Sum.casesOn (motive := fun _ => Prop) (ctx.inPortWireDir v' x' q e isDst he bit)
        (fun _ => False)
        (fun op =>
          let ao : Fin ctx.numAtomOuter := ⟨ctx.cellAtt v' x' j 6, hlt⟩
          Sum.casesOn (motive := fun _ => Prop) op
            (fun p => p.1 = ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) ∧
                      p.2.2.1 = ctx.atomWOff (ctx.atomEquiv.symm ao) + (bit.1 - ctx.cellAtt v' x' j 4))
            (fun p => p.1 = ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) ∧
                      p.2.2.1 = ctx.atomWOff (ctx.atomEquiv.symm ao) + (bit.1 - ctx.cellAtt v' x' j 4)))) := by
  dsimp only [cellAtt] at h0 h1 h2 h3 h4 ⊢
  cases hc : (Fintype.equivFin (ctx.CellAtt v' x')).symm j with
  | inl ma =>
    rw [hc] at h0 h1 h2 h3 h4; dsimp only [cellAttFields] at h0 h1 h2 h3 h4 ⊢
    simp only [Matrix.cons_val] at h0 h1 h2 h3 h4
    have hq : ma.1.1 = q := Fin.ext h1
    have hed : ma.1.2.1 = e := Fin.ext h2
    have hdir : ma.1.2.2.1 = isDst := by cases hm : ma.1.2.2.1 <;> cases isDst <;> simp [hm] at h3 ⊢
    refine ⟨fun h5 _ _ => by simp at h5, fun _ hlt hltb => ?_⟩
    simp only [Matrix.cons_val] at hltb ⊢
    set tgtMa := ctx.memActTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm ma.1.1)
      ma.1.2.1 ma.1.2.2.1 ma.2.1 ma.2.2.1 ma.1.2.2.2 ma.2.2.2
    have hao_eq : ctx.atomEquiv.symm ⟨(ctx.atomEquiv tgtMa.1).1, hlt⟩ = tgtMa.1 := by
      have : (⟨(ctx.atomEquiv tgtMa.1).1, hlt⟩ : Fin ctx.numAtomOuter) = ctx.atomEquiv tgtMa.1 := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    rw [hao_eq] at hltb ⊢
    rw [tgtMa.2.1] at hltb
    have hdiv_eq : bit.1 / ctx.u = ma.1.2.2.2.1 := by
      have hlo : ma.1.2.2.2.1 ≤ bit.1 / ctx.u := (Nat.le_div_iff_mul_le ctx.hu1).mpr h4
      have hhi : bit.1 / ctx.u < ma.1.2.2.2.1 + 1 :=
        (Nat.div_lt_iff_lt_mul ctx.hu1).mpr (by rw [Nat.succ_mul]; exact hltb)
      omega
    have hmod_eq : bit.1 % ctx.u = bit.1 - ma.1.2.2.2.1 * ctx.u := by
      have := Nat.div_add_mod' bit.1 ctx.u; rw [hdiv_eq] at this; omega
    have hact : ctx.isActEdge e = true := hed ▸ ma.2.1
    set mem := (Fintype.equivFin (ctx.CellMember v' x')).symm q
    have hdiv := ctx.hDiv e (if isDst then xorVec mem.1.2 (ctx.shift e) else mem.1.2) hact
    have hw_eq : ctx.edgeWidthAt e isDst mem.1.2 = ctx.u * (ctx.edgeWidthAt e isDst mem.1.2 / ctx.u) := by
      have h' : ctx.u ∣ ctx.edgeWidthAt e isDst mem.1.2 := by cases isDst <;> exact hdiv
      exact (Nat.mul_div_cancel' h').symm
    have hch_lt : bit.1 / ctx.u < ctx.edgeWidthAt e isDst mem.1.2 / ctx.u :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq bit.2 hw_eq)
    have hch_B : bit.1 / ctx.u < ctx.B := by
      cases isDst
      · exact ctx.width_div_u_lt_B e mem.1.2 hact hch_lt
      · exact ctx.width_div_u_lt_B e (xorVec mem.1.2 (ctx.shift e)) hact hch_lt
    unfold inPortWireDir; rw [dif_pos hact]; dsimp only
    have htgt_eq : ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt = tgtMa := by
      have hch_fin : (⟨bit.1 / ctx.u, hch_B⟩ : Fin ctx.B) = ma.1.2.2.2 := Fin.ext hdiv_eq
      dsimp only [tgtMa, mem]; subst hq; subst hed; subst hdir; congr 1
    have hsp := ctx.outPortOfAtom_spec v' x'
      (ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt).1
      (ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt).2.2
      ⟨bit.1 % ctx.u, by rw [(ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt).2.1]; exact Nat.mod_lt _ ctx.hu1⟩
    cases ho : ctx.outPortOfAtom v' x'
        (ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt).1
        (ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt).2.2
        ⟨bit.1 % ctx.u, by rw [(ctx.memActTarget v' x' mem e isDst hact he ⟨bit.1 / ctx.u, hch_B⟩ hch_lt).2.1]; exact Nat.mod_lt _ ctx.hu1⟩ <;>
      (rw [ho] at hsp; exact ⟨hsp.1.trans (congrArg (fun a => ctx.hostEquiv (ctx.atomWHost a)) (congrArg Subtype.val htgt_eq)),
        hsp.2.trans (congrArg₂ (· + ·) (congrArg ctx.atomWOff (congrArg Subtype.val htgt_eq)) hmod_eq)⟩)
  | inr r =>
    cases r with
    | inl mt =>
      rw [hc] at h0 h1 h2 h3 h4; dsimp only [cellAttFields] at h0 h1 h2 h3 h4 ⊢
      simp only [Matrix.cons_val] at h0 h1 h2 h3 h4
      have hq : mt.1.1 = q := Fin.ext h1
      have hed : mt.1.2.1 = e := Fin.ext h2
      have hdir : mt.1.2.2 = isDst := by cases hm : mt.1.2.2 <;> cases isDst <;> simp [hm] at h3 ⊢
      refine ⟨fun h5 _ _ => by simp at h5, fun _ hlt _ => ?_⟩
      simp only [Matrix.cons_val, Nat.sub_zero]
      have hao_eq : ctx.atomEquiv.symm ⟨(ctx.atomEquiv (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm mt.1.1)
          mt.1.2.1 mt.1.2.2 mt.2.1 mt.2.2.1 mt.2.2.2).1).1, hlt⟩ =
          (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm mt.1.1)
            mt.1.2.1 mt.1.2.2 mt.2.1 mt.2.2.1 mt.2.2.2).1 := by
        have : (⟨(ctx.atomEquiv _).1, hlt⟩ : Fin ctx.numAtomOuter) = ctx.atomEquiv _ := Fin.ext rfl
        rw [this, Equiv.symm_apply_apply]
      rw [hao_eq]
      have hnotact : ¬(ctx.isActEdge e = true) := by
        have ht := hed ▸ mt.2.1; dsimp only [isTether, isActEdge] at ht ⊢
        cases h1' : ctx.isFrozen (ctx.src e) <;> cases h2' : ctx.isFrozen (ctx.dst e) <;> simp [h1', h2'] at ht ⊢
      have hteth : ctx.isTether e = true := hed ▸ mt.2.1
      have hwpos : 0 < ctx.edgeWidthAt e isDst ((Fintype.equivFin (ctx.CellMember v' x')).symm q).1.2 :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
      unfold inPortWireDir; rw [dif_neg hnotact]; dsimp only
      have htgt_eq : (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst hteth he hwpos).1 =
          (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm mt.1.1) mt.1.2.1 mt.1.2.2
            mt.2.1 mt.2.2.1 mt.2.2.2).1 := by
        subst hq; subst hed; subst hdir; rfl
      have hsp := ctx.outPortOfAtom_spec v' x'
        (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst hteth he hwpos).1
        (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst hteth he hwpos).2.2
        ⟨bit.1, by rw [(ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst hteth he hwpos).2.1]; exact bit.2⟩
      cases ho : ctx.outPortOfAtom v' x'
          (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst hteth he hwpos).1
          (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst hteth he hwpos).2.2
          ⟨bit.1, by rw [(ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm q) e isDst hteth he hwpos).2.1]; exact bit.2⟩ <;>
        (rw [ho] at hsp; exact ⟨hsp.1.trans (congrArg (fun a => ctx.hostEquiv (ctx.atomWHost a)) htgt_eq),
          hsp.2.trans (congrArg (· + bit.1) (congrArg ctx.atomWOff htgt_eq))⟩)
    | inr ap =>
      rcases ap with ⟨a, slot⟩
      rw [hc] at h0; dsimp only [cellAttFields] at h0
      cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot <;>
        (rw [ht] at h0; simp at h0)

private lemma att_uniq_aux (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (j : Fin (ctx.cellNumAtt v' x'))
    (a : Fin (ctx.cellNumAux v' x')) (p : Fin (ctx.auxArity (ctx.cellAuxType v' x' a)))
    (h0 : ctx.cellAtt v' x' j 0 = 1) (h1 : ctx.cellAtt v' x' j 1 = a.1)
    (h4 : ctx.cellAtt v' x' j 4 ≤ p.1) :
    (∀ (_h5 : ctx.cellAtt v' x' j 5 = 0) (hlt : ctx.cellAtt v' x' j 6 < ctx.cellNumIntBundles v' x'),
      p.1 < ctx.cellAtt v' x' j 4 + ctx.cellIntBundleWidth v' x' ⟨ctx.cellAtt v' x' j 6, hlt⟩ →
      Sum.casesOn (motive := fun _ => Prop) (ctx.auxPortWire v' x' a p)
        (fun q => q.1.1 = ctx.cellAtt v' x' j 6 ∧ p.1 = ctx.cellAtt v' x' j 4 + q.2.1) (fun _ => False)) ∧
    (∀ (_h5 : ctx.cellAtt v' x' j 5 = 1) (hlt : ctx.cellAtt v' x' j 6 < ctx.numAtomOuter),
      p.1 < ctx.cellAtt v' x' j 4 + ctx.atomWWidth (ctx.atomEquiv.symm ⟨ctx.cellAtt v' x' j 6, hlt⟩) →
      Sum.casesOn (motive := fun _ => Prop) (ctx.auxPortWire v' x' a p)
        (fun _ => False)
        (fun op =>
          let ao : Fin ctx.numAtomOuter := ⟨ctx.cellAtt v' x' j 6, hlt⟩
          Sum.casesOn (motive := fun _ => Prop) op
            (fun q => q.1 = ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) ∧
                      q.2.2.1 = ctx.atomWOff (ctx.atomEquiv.symm ao) + (p.1 - ctx.cellAtt v' x' j 4))
            (fun q => q.1 = ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) ∧
                      q.2.2.1 = ctx.atomWOff (ctx.atomEquiv.symm ao) + (p.1 - ctx.cellAtt v' x' j 4)))) := by
  dsimp only [cellAtt] at h0 h1 h4 ⊢
  cases hc : (Fintype.equivFin (ctx.CellAtt v' x')).symm j with
  | inl ma => rw [hc] at h0; simp [cellAttFields] at h0
  | inr r =>
    cases r with
    | inl mt => rw [hc] at h0; simp [cellAttFields] at h0
    | inr ap =>
      rcases ap with ⟨a', slot'⟩
      rw [hc] at h0 h1 h4; dsimp only [cellAttFields] at h0 h1 h4 ⊢
      have ha : a' = a := Fin.ext (by
        cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a') slot' <;>
          (rw [ht] at h1; simpa using h1))
      subst ha
      cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a') slot' with
      | inl ib =>
        rw [ht] at h4; simp only [Matrix.cons_val] at h4
        refine ⟨fun _ _ hltp => ?_, fun h5 _ _ => by simp at h5⟩
        simp only [Matrix.cons_val, cellIntBundleWidth] at hltp ⊢
        have hdiv : p.1 / ctx.u = slot'.1 := by
          have hlo : slot'.1 ≤ p.1 / ctx.u := (Nat.le_div_iff_mul_le ctx.hu1).mpr h4
          have hhi : p.1 / ctx.u < slot'.1 + 1 := (Nat.div_lt_iff_lt_mul ctx.hu1).mpr (by rw [Nat.succ_mul]; exact hltp)
          omega
        rw [ctx.auxPortWire_eq_inl v' x' a' p slot' hdiv ib ht]
        exact ⟨rfl, by rw [← hdiv]; exact (Nat.div_add_mod' p.1 ctx.u).symm⟩
      | inr tgt =>
        rw [ht] at h4; simp only [Matrix.cons_val] at h4
        refine ⟨fun h5 _ _ => by simp at h5, fun _ hlt hltp => ?_⟩
        simp only [Matrix.cons_val] at hltp ⊢
        have hao_eq : ctx.atomEquiv.symm ⟨(ctx.atomEquiv tgt.1).1, hlt⟩ = tgt.1 := by
          have : (⟨(ctx.atomEquiv tgt.1).1, hlt⟩ : Fin ctx.numAtomOuter) = ctx.atomEquiv tgt.1 := Fin.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hao_eq] at hltp ⊢
        rw [tgt.2.1] at hltp
        have hdiv : p.1 / ctx.u = slot'.1 := by
          have hlo : slot'.1 ≤ p.1 / ctx.u := (Nat.le_div_iff_mul_le ctx.hu1).mpr h4
          have hhi : p.1 / ctx.u < slot'.1 + 1 := (Nat.div_lt_iff_lt_mul ctx.hu1).mpr (by rw [Nat.succ_mul]; exact hltp)
          omega
        have hmod : p.1 % ctx.u = p.1 - slot'.1 * ctx.u := by
          have := Nat.div_add_mod' p.1 ctx.u; rw [hdiv] at this; omega
        rw [ctx.auxPortWire_eq_inr v' x' a' p slot' hdiv tgt ht]
        have hsp := ctx.outPortOfAtom_spec v' x' tgt.1 tgt.2.2 ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩
        cases ho : ctx.outPortOfAtom v' x' tgt.1 tgt.2.2 ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩ <;>
          (rw [ho] at hsp; exact ⟨hsp.1, hsp.2.trans (congrArg (ctx.atomWOff tgt.1 + ·) hmod)⟩)

/-! ## Section 4c2: Outer Atomic Wire Fanout ≤ 2, Active Load Bounds, and Total Outer Atom Count -/

private lemma cast_cast_eq {α β : Type} (h₁ : α = β) (h₂ : β = α) (x : β) : cast h₁ (cast h₂ x) = x := by
  cases h₁; rfl

private lemma cast_symm_cancel {α β : Type} (h : α = β) (x : β) : cast h (cast h.symm x) = x := by
  cases h; rfl

private lemma cast_inj_eq {α β : Type} (h : α = β) {a b : α} (e : cast h a = cast h b) : a = b := by
  cases h; exact e

private lemma treeNumNodes_pos (h : ℕ) : 0 < treeNumNodes h := by
  unfold treeNumNodes; have : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow; omega

private lemma treeNodeLev_zero (h : ℕ) :
    treeNodeLev h ⟨0, treeNumNodes_pos h⟩ = ⟨0, Nat.succ_pos h⟩ := by
  have h0 : treeNodeAt h ⟨0, Nat.two_pow_pos h⟩ ⟨0, Nat.succ_pos h⟩ = ⟨0, treeNumNodes_pos h⟩ :=
    treeNodeAt_zero h ⟨0, Nat.two_pow_pos h⟩
  rw [← h0]; exact treeNodeLev_nodeAt h _ _

private noncomputable def attOuterTarget (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) : ctx.CellAtt v' x' → Option ctx.AtomWire
  | Sum.inl ma =>
    some (ctx.memActTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm ma.1.1)
      ma.1.2.1 ma.1.2.2.1 ma.2.1 ma.2.2.1 ma.1.2.2.2 ma.2.2.2).1
  | Sum.inr (Sum.inl mt) =>
    some (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm mt.1.1)
      mt.1.2.1 mt.1.2.2 mt.2.1 mt.2.2.1 mt.2.2.2).1
  | Sum.inr (Sum.inr ⟨a, slot⟩) =>
    match ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot with
    | Sum.inl _ => none
    | Sum.inr tgt => some tgt.1

private lemma attOuterTarget_iff (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (j : Fin (ctx.cellNumAtt v' x')) (ao : Fin ctx.numAtomOuter) :
    (ctx.cellAtt v' x' j 5 = 1 ∧ ctx.cellAtt v' x' j 6 = ao.1) ↔
      ctx.attOuterTarget v' x' ((Fintype.equivFin (ctx.CellAtt v' x')).symm j) = some (ctx.atomEquiv.symm ao) := by
  dsimp only [cellAtt]
  cases hc : (Fintype.equivFin (ctx.CellAtt v' x')).symm j with
  | inl ma =>
    dsimp only [cellAttFields, attOuterTarget, Matrix.cons_val]
    constructor
    · intro ⟨_, h6⟩; congr 1
      have hfin : ctx.atomEquiv (ctx.memActTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm ma.1.1)
          ma.1.2.1 ma.1.2.2.1 ma.2.1 ma.2.2.1 ma.1.2.2.2 ma.2.2.2).1 = ao := Fin.ext h6
      rw [← hfin, Equiv.symm_apply_apply]
    · intro h; refine ⟨rfl, ?_⟩
      have h1 := Option.some.inj h; rw [h1, Equiv.apply_symm_apply]
  | inr r =>
    cases r with
    | inl mt =>
      dsimp only [cellAttFields, attOuterTarget, Matrix.cons_val]
      constructor
      · intro ⟨_, h6⟩; congr 1
        have hfin : ctx.atomEquiv (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm mt.1.1)
            mt.1.2.1 mt.1.2.2 mt.2.1 mt.2.2.1 mt.2.2.2).1 = ao := Fin.ext h6
        rw [← hfin, Equiv.symm_apply_apply]
      · intro h; refine ⟨rfl, ?_⟩
        have h1 := Option.some.inj h; rw [h1, Equiv.apply_symm_apply]
    | inr ap =>
      rcases ap with ⟨a, slot⟩
      dsimp only [cellAttFields, attOuterTarget]
      cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot with
      | inl ib => simp [Matrix.cons_val]
      | inr tgt =>
        dsimp only [Matrix.cons_val]
        constructor
        · intro ⟨_, h6⟩; congr 1
          have hfin : ctx.atomEquiv tgt.1 = ao := Fin.ext h6
          rw [← hfin, Equiv.symm_apply_apply]
        · intro h; refine ⟨rfl, ?_⟩
          have h1 := Option.some.inj h; rw [h1, Equiv.apply_symm_apply]

private lemma attOuterTarget_endpoints (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (att : ctx.CellAtt v' x') (ao : ctx.AtomWire)
    (h : ctx.attOuterTarget v' x' att = some ao) :
    ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x') := by
  cases att with
  | inl ma =>
    dsimp only [attOuterTarget] at h; rw [← Option.some.inj h]
    exact (ctx.memActTarget v' x' _ ma.1.2.1 ma.1.2.2.1 ma.2.1 ma.2.2.1 ma.1.2.2.2 ma.2.2.2).2.2
  | inr r =>
    cases r with
    | inl mt =>
      dsimp only [attOuterTarget] at h; rw [← Option.some.inj h]
      exact (ctx.memTethTarget v' x' _ mt.1.2.1 mt.1.2.2 mt.2.1 mt.2.2.1 mt.2.2.2).2.2
    | inr ap =>
      rcases ap with ⟨a, slot⟩; unfold attOuterTarget at h; dsimp only at h
      split at h
      · cases h
      · rename_i tgt _; rw [← Option.some.inj h]; exact tgt.2.2

private lemma slotOfEndpt_val_eq {gb₁ gb₂ : ctx.GoodBase} {a₁ a₂ j₁ j₂ : Fin ctx.Y}
    {ep₁ : ctx.GoodEndpt gb₁ a₁ j₁} {ep₂ : ctx.GoodEndpt gb₂ a₂ j₂}
    (hgb : gb₁ = gb₂) (ha : a₁ = a₂) (hj : j₁ = j₂) (hval : ep₁.1 = ep₂.1) :
    (ctx.slotOfEndpt gb₁ a₁ j₁ ep₁).1 = (ctx.slotOfEndpt gb₂ a₂ j₂ ep₂).1 := by
  subst hgb; subst ha; subst hj
  have hep : ep₁ = ep₂ := Subtype.ext hval
  subst hep; rfl

private lemma inRowRootW_slotOfEndpt_eq {gb₁ gb₂ : ctx.GoodBase} {a₁ a₂ j₁ j₂ : Fin ctx.Y}
    {ep₁ : ctx.GoodEndpt gb₁ a₁ j₁} {ep₂ : ctx.GoodEndpt gb₂ a₂ j₂}
    (hgb : gb₁ = gb₂) (ha : a₁ = a₂) (hj : j₁ = j₂) (hval : ep₁.1 = ep₂.1) :
    (AtomWireRaw.inRowRootW gb₁ a₁ (ctx.slotOfEndpt gb₁ a₁ j₁ ep₁).1.1 (ctx.slotOfEndpt gb₁ a₁ j₁ ep₁).1.2 : ctx.AtomWire) =
    (AtomWireRaw.inRowRootW gb₂ a₂ (ctx.slotOfEndpt gb₂ a₂ j₂ ep₂).1.1 (ctx.slotOfEndpt gb₂ a₂ j₂ ep₂).1.2 : ctx.AtomWire) := by
  subst hgb; subst ha; subst hj
  have hep : ep₁ = ep₂ := Subtype.ext hval
  subst hep; rfl

private lemma outSlotEndpt_of_uGoodEndpt (U : ctx.ActUnit) (isDst : Bool)
    (hg : ctx.uIsBad U isDst = false) :
    let gb := ctx.uGoodBase U isDst hg
    let a := ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst)
    let j := ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1
    let sl := ctx.slotOfEndpt gb a j (ctx.uGoodEndpt U isDst hg)
    ∃ ep : ctx.GoodEndpt gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j,
      ctx.outSlotEndpt gb j sl.1.1 sl.1.2 = some ep ∧
      ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep = (U, isDst) := by
  intro gb a j sl
  have ha_eq : (ctx.bvnPermEquiv gb sl.1.1).symm j = a := by
    apply (ctx.bvnPermEquiv gb sl.1.1).injective
    rw [Equiv.apply_symm_apply]; exact sl.2.symm
  have hgen : ∀ (a' : Fin ctx.Y) (ha' : a' = a)
      (hperm : ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) sl.1.1 a' = j),
      ∃ ep : ctx.GoodEndpt gb a' j,
        ctx.endptOfSlot gb a' j ⟨(sl.1.1, sl.1.2), hperm⟩ = some ep ∧
        ctx.endptToUnit gb a' j ep = (U, isDst) := by
    rintro _ rfl hperm
    refine ⟨ctx.uGoodEndpt U isDst hg, ?_, ctx.endptToUnit_uGoodEndpt U isDst hg⟩
    have hsl_eq : (⟨(sl.1.1, sl.1.2), hperm⟩ : ctx.GoodSlot gb a j) = sl := Subtype.ext rfl
    rw [hsl_eq]; exact ctx.endptOfSlot_slotOfEndpt gb a j (ctx.uGoodEndpt U isDst hg)
  exact hgen ((ctx.bvnPermEquiv gb sl.1.1).symm j) ha_eq ((ctx.bvnPermEquiv gb sl.1.1).apply_symm_apply j)

private lemma memActTarget_inj (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) {ma₁ ma₂ : ctx.MemActAtt v' x'}
    (heq : (ctx.memActTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm ma₁.1.1)
        ma₁.1.2.1 ma₁.1.2.2.1 ma₁.2.1 ma₁.2.2.1 ma₁.1.2.2.2 ma₁.2.2.2).1 =
      (ctx.memActTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm ma₂.1.1)
        ma₂.1.2.1 ma₂.1.2.2.1 ma₂.2.1 ma₂.2.2.1 ma₂.1.2.2.2 ma₂.2.2.2).1) :
    ma₁ = ma₂ := by
  have mkU : ∀ (ma : ctx.MemActAtt v' x'),
      let mem := (Fintype.equivFin (ctx.CellMember v' x')).symm ma.1.1
      let xSrc := if ma.1.2.2.1 then xorVec mem.1.2 (ctx.shift ma.1.2.1) else mem.1.2
      ma.1.2.2.2.1 < ctx.width ma.1.2.1 xSrc / ctx.u := by
    intro ma; have h := ma.2.2.2; dsimp only [edgeWidthAt, cellInList] at h
    cases hb : ma.1.2.2.1 <;> (rw [hb] at h; exact h)
  have hrec : ∀ (ma : ctx.MemActAtt v' x'),
      let mem := (Fintype.equivFin (ctx.CellMember v' x')).symm ma.1.1
      let xSrc := if ma.1.2.2.1 then xorVec mem.1.2 (ctx.shift ma.1.2.1) else mem.1.2
      let U : ctx.ActUnit := ⟨(ma.1.2.1, xSrc, ma.1.2.2.2), ma.2.1, mkU ma⟩
      ctx.uPos U ma.1.2.2.1 = mem.1.1 ∧ ctx.uBlk U ma.1.2.2.1 = mem.1.2 := by
    intro ma; refine ⟨?_, ?_⟩
    · dsimp only [uPos]; have h := ma.2.2.1; dsimp only [cellInList] at h
      cases hb : ma.1.2.2.1 <;> (rw [hb] at h; exact h)
    · dsimp only [uBlk]; cases ma.1.2.2.1
      · rfl
      · exact xorVec_invol _ _
  have hfinish : ∀ {U₁ U₂ : ctx.ActUnit} {b₁ b₂ : Bool},
      U₁ = U₂ → b₁ = b₂ →
      U₁.1.1 = ma₁.1.2.1 → U₁.1.2.2 = ma₁.1.2.2.2 → b₁ = ma₁.1.2.2.1 →
      U₂.1.1 = ma₂.1.2.1 → U₂.1.2.2 = ma₂.1.2.2.2 → b₂ = ma₂.1.2.2.1 →
      ctx.uPos U₁ b₁ = (ctx.cellInList v' x' ma₁.1.1).1 → ctx.uBlk U₁ b₁ = (ctx.cellInList v' x' ma₁.1.1).2 →
      ctx.uPos U₂ b₂ = (ctx.cellInList v' x' ma₂.1.1).1 → ctx.uBlk U₂ b₂ = (ctx.cellInList v' x' ma₂.1.1).2 →
      ma₁ = ma₂ := by
    intro U₁ U₂ b₁ b₂ hU hb he1 hch1 hb1 he2 hch2 hb2 hp1 hbl1 hp2 hbl2
    subst hU; subst hb
    have hq_val : ((Fintype.equivFin (ctx.CellMember v' x')).symm ma₁.1.1 : ctx.CellMember v' x') =
        (Fintype.equivFin (ctx.CellMember v' x')).symm ma₂.1.1 :=
      Subtype.ext (Prod.ext (hp1.symm.trans hp2) (hbl1.symm.trans hbl2))
    have hq : ma₁.1.1 = ma₂.1.1 := (Fintype.equivFin (ctx.CellMember v' x')).symm.injective hq_val
    exact Subtype.ext (Prod.ext hq (Prod.ext (he1.symm.trans he2) (Prod.ext (hb1.symm.trans hb2) (hch1.symm.trans hch2))))
  set mem₁ := (Fintype.equivFin (ctx.CellMember v' x')).symm ma₁.1.1
  set mem₂ := (Fintype.equivFin (ctx.CellMember v' x')).symm ma₂.1.1
  set U₁ : ctx.ActUnit := ⟨(ma₁.1.2.1, if ma₁.1.2.2.1 then xorVec mem₁.1.2 (ctx.shift ma₁.1.2.1) else mem₁.1.2, ma₁.1.2.2.2),
    ma₁.2.1, mkU ma₁⟩
  set U₂ : ctx.ActUnit := ⟨(ma₂.1.2.1, if ma₂.1.2.2.1 then xorVec mem₂.1.2 (ctx.shift ma₂.1.2.1) else mem₂.1.2, ma₂.1.2.2.2),
    ma₂.2.1, mkU ma₂⟩
  unfold memActTarget at heq; dsimp only at heq
  by_cases hb₁ : ctx.uIsBad U₁ ma₁.1.2.2.1 = false <;> by_cases hb₂ : ctx.uIsBad U₂ ma₂.1.2.2.1 = false
  · rw [dif_pos hb₁, dif_pos hb₂] at heq; dsimp only at heq
    injection heq with hgb ha hl hlane
    have hj : ctx.unitOutTerm (ctx.uPos U₁ ma₁.1.2.2.1) (ctx.uBlk U₁ ma₁.1.2.2.1) (ctx.uActIdx U₁ ma₁.1.2.2.1) U₁.1.2.2.1 =
        ctx.unitOutTerm (ctx.uPos U₂ ma₂.1.2.2.1) (ctx.uBlk U₂ ma₂.1.2.2.1) (ctx.uActIdx U₂ ma₂.1.2.2.1) U₂.1.2.2.1 := by
      have hs1 := (ctx.slotOfEndpt _ _ _ (ctx.uGoodEndpt U₁ ma₁.1.2.2.1 hb₁)).2
      have hs2 := (ctx.slotOfEndpt _ _ _ (ctx.uGoodEndpt U₂ ma₂.1.2.2.1 hb₂)).2
      rw [← hs1, ← hs2, hl, ha, hgb]
    have hpair : (U₁, ma₁.1.2.2.1) = (U₂, ma₂.1.2.2.1) := by
      rw [← ctx.endptToUnit_uGoodEndpt U₁ ma₁.1.2.2.1 hb₁, ← ctx.endptToUnit_uGoodEndpt U₂ ma₂.1.2.2.1 hb₂]
      have hgen : ∀ {gb₁ gb₂ : ctx.GoodBase} {a₁ a₂ j₁ j₂ : Fin ctx.Y}
          {ep₁ : ctx.GoodEndpt gb₁ a₁ j₁} {ep₂ : ctx.GoodEndpt gb₂ a₂ j₂},
          gb₁ = gb₂ → a₁ = a₂ → j₁ = j₂ →
          (ctx.slotOfEndpt gb₁ a₁ j₁ ep₁).1 = (ctx.slotOfEndpt gb₂ a₂ j₂ ep₂).1 →
          ctx.endptToUnit gb₁ a₁ j₁ ep₁ = ctx.endptToUnit gb₂ a₂ j₂ ep₂ := by
        rintro gb _ a _ j _ ep₁ ep₂ rfl rfl rfl hsl
        have h1 := ctx.endptOfSlot_slotOfEndpt gb a j ep₁
        have h2 := ctx.endptOfSlot_slotOfEndpt gb a j ep₂
        have hsl' : ctx.slotOfEndpt gb a j ep₁ = ctx.slotOfEndpt gb a j ep₂ := Subtype.ext hsl
        rw [hsl', h2] at h1; rw [Option.some.inj h1]
      exact hgen hgb ha hj (Prod.ext hl hlane)
    exact hfinish (congrArg Prod.fst hpair) (congrArg Prod.snd hpair) rfl rfl rfl rfl rfl rfl
      (hrec ma₁).1 (hrec ma₁).2 (hrec ma₂).1 (hrec ma₂).2
  · rw [dif_pos hb₁, dif_neg hb₂] at heq; cases heq
  · rw [dif_neg hb₁, dif_pos hb₂] at heq; cases heq
  · rw [dif_neg hb₁, dif_neg hb₂] at heq; dsimp only at heq
    injection heq with hs
    have hpr : (U₁, UnitStep.badRoot ma₁.1.2.2.1) = (U₂, UnitStep.badRoot ma₂.1.2.2.1) := congrArg Subtype.val hs
    have hU : U₁ = U₂ := congrArg Prod.fst hpr
    have hst : UnitStep.badRoot ma₁.1.2.2.1 = UnitStep.badRoot ma₂.1.2.2.1 := congrArg Prod.snd hpr
    injection hst with hb
    exact hfinish hU hb rfl rfl rfl rfl rfl rfl (hrec ma₁).1 (hrec ma₁).2 (hrec ma₂).1 (hrec ma₂).2

private lemma memTethTarget_inj (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) {mt₁ mt₂ : ctx.MemTethAtt v' x'}
    (heq : (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm mt₁.1.1)
        mt₁.1.2.1 mt₁.1.2.2 mt₁.2.1 mt₁.2.2.1 mt₁.2.2.2).1 =
      (ctx.memTethTarget v' x' ((Fintype.equivFin (ctx.CellMember v' x')).symm mt₂.1.1)
        mt₂.1.2.1 mt₂.1.2.2 mt₂.2.1 mt₂.2.2.1 mt₂.2.2.2).1) :
    mt₁ = mt₂ := by
  unfold memTethTarget at heq; dsimp only at heq
  injection heq with hT
  have hpr : (mt₁.1.2.1, if mt₁.1.2.2 then xorVec (ctx.cellInList v' x' mt₁.1.1).2 (ctx.shift mt₁.1.2.1) else (ctx.cellInList v' x' mt₁.1.1).2) =
      (mt₂.1.2.1, if mt₂.1.2.2 then xorVec (ctx.cellInList v' x' mt₂.1.1).2 (ctx.shift mt₂.1.2.1) else (ctx.cellInList v' x' mt₂.1.1).2) :=
    congrArg Subtype.val hT
  have he : mt₁.1.2.1 = mt₂.1.2.1 := (Prod.mk.inj hpr).1
  have hxSrc := (Prod.mk.inj hpr).2
  have hb : mt₁.1.2.2 = mt₂.1.2.2 := by
    by_contra hne
    have h1 : ctx.isFrozen (ctx.cellInList v' x' mt₁.1.1).1 = false := ((Fintype.equivFin (ctx.CellMember v' x')).symm mt₁.1.1).2.1
    have h2 : ctx.isFrozen (ctx.cellInList v' x' mt₂.1.1).1 = false := ((Fintype.equivFin (ctx.CellMember v' x')).symm mt₂.1.1).2.1
    cases hb1 : mt₁.1.2.2 <;> cases hb2 : mt₂.1.2.2
    · exact hne (hb1.trans hb2.symm)
    · have hs : ctx.src mt₁.1.2.1 = (ctx.cellInList v' x' mt₁.1.1).1 := by have := mt₁.2.2.1; rw [hb1] at this; exact this
      have hd : ctx.dst mt₁.1.2.1 = (ctx.cellInList v' x' mt₂.1.1).1 := by have := mt₂.2.2.1; rw [hb2, ← he] at this; exact this
      have ht := mt₁.2.1; dsimp only [isTether] at ht; rw [hs, hd, h1, h2] at ht; cases ht
    · have hd : ctx.dst mt₁.1.2.1 = (ctx.cellInList v' x' mt₁.1.1).1 := by have := mt₁.2.2.1; rw [hb1] at this; exact this
      have hs : ctx.src mt₁.1.2.1 = (ctx.cellInList v' x' mt₂.1.1).1 := by have := mt₂.2.2.1; rw [hb2, ← he] at this; exact this
      have ht := mt₁.2.1; dsimp only [isTether] at ht; rw [hs, hd, h1, h2] at ht; cases ht
    · exact hne (hb1.trans hb2.symm)
  have hv_eq : (ctx.cellInList v' x' mt₁.1.1).1 = (ctx.cellInList v' x' mt₂.1.1).1 := by
    have h1 := mt₁.2.2.1; have h2 := mt₂.2.2.1
    rw [← hb, ← he] at h2
    cases hb1 : mt₁.1.2.2 <;> (rw [hb1] at h1 h2; exact h1.symm.trans h2)
  have hx_eq : (ctx.cellInList v' x' mt₁.1.1).2 = (ctx.cellInList v' x' mt₂.1.1).2 := by
    rw [← hb, ← he] at hxSrc
    cases hb1 : mt₁.1.2.2
    · rw [hb1] at hxSrc; exact hxSrc
    · rw [hb1] at hxSrc; simp only [↓reduceIte] at hxSrc
      rw [← xorVec_invol (ctx.cellInList v' x' mt₁.1.1).2 (ctx.shift mt₁.1.2.1), hxSrc, xorVec_invol]
  have hq : mt₁.1.1 = mt₂.1.1 :=
    (Fintype.equivFin (ctx.CellMember v' x')).symm.injective (Subtype.ext (Prod.ext hv_eq hx_eq))
  exact Subtype.ext (Prod.ext hq (Prod.ext he hb))

private lemma auxSlotTargetAt_rotVert_eq_inr (v : Fin ctx.H) (p_lo : Fin ctx.r) (rv : Fin ctx.ℛ.numVerts)
    (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x')
    (hAuxEq : ctx.CellAuxAt v (.rotVert p_lo rv) x' = ctx.RotVertAux rv)
    (ax : ctx.CellAuxAt v (.rotVert p_lo rv) x')
    (sl : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax)))
    {tgt : { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (ctx.encPos v (.rotVert p_lo rv), x') ∨ ctx.atomWDst ao = (ctx.encPos v (.rotVert p_lo rv), x')) }}
    (h : ctx.auxSlotTargetAt v (.rotVert p_lo rv) x' ax sl = Sum.inr tgt) :
    ∃ (l : Fin ctx.L_slices) (hdeg : sl.1 < ctx.ℛ.deg rv),
      cast hAuxEq ax = Sum.inl l ∧
      ctx.auxTarget_rotVert v p_lo rv x' hg l ⟨sl.1, hdeg⟩ = Sum.inr tgt := by
  have hnf : ¬(ctx.isFrozen v = true) := by rw [hg.1]; decide
  have hIntEq : ctx.RotIntBundle rv = ctx.CellIntAt v (.rotVert p_lo rv) x' := by
    unfold CellIntAt; dsimp only; rw [if_pos hg]
  have htype_inl : ∀ l, cast hAuxEq ax = Sum.inl l →
      ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax = ⟨3 + rv.1, by dsimp only [numAuxTypes]; have := rv.2; omega⟩ := by
    intro l hl; unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
    exact congrArg (ctx.rotVertAuxType v p_lo rv x') hl
  unfold auxSlotTargetAt at h; rw [dif_neg hnf] at h; dsimp only at h; rw [dif_pos hg] at h
  have hstep : ∀ (axR : ctx.RotVertAux rv) (heq : axR = cast hAuxEq ax),
      (match hax0 : axR with
       | Sum.inr lp => (Sum.inl (cast hIntEq (Sum.inl lp)) : ctx.AuxTargetAt v (.rotVert p_lo rv) x')
       | Sum.inl l =>
         have hslot_deg : sl.1 < ctx.ℛ.deg rv :=
           Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq sl.2 (congrArg ctx.auxPortCount (htype_inl l (heq.symm.trans hax0))))
             (ctx.auxPortCount_rotVert rv)
         ctx.auxTarget_rotVert v p_lo rv x' hg l ⟨sl.1, hslot_deg⟩) = Sum.inr tgt →
      ∃ (l : Fin ctx.L_slices) (hdeg : sl.1 < ctx.ℛ.deg rv),
        axR = Sum.inl l ∧ ctx.auxTarget_rotVert v p_lo rv x' hg l ⟨sl.1, hdeg⟩ = Sum.inr tgt := by
    intro axR heq h1
    cases axR with
    | inr lp => cases h1
    | inl l =>
      have hdeg : sl.1 < ctx.ℛ.deg rv :=
        Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq sl.2 (congrArg ctx.auxPortCount (htype_inl l heq.symm)))
          (ctx.auxPortCount_rotVert rv)
      exact ⟨l, hdeg, rfl, h1⟩
  exact hstep (cast hAuxEq ax) rfl h

private lemma auxSlotTargetAt_outTerm_eq_inr (v : Fin ctx.H) (p_lo : Fin ctx.r) (j : Fin ctx.Y)
    (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x')
    (hAuxEq : ctx.CellAuxAt v (.outTerm p_lo j) x' = (Fin ctx.L_slices × Fin ctx.w₀))
    (ax : ctx.CellAuxAt v (.outTerm p_lo j) x')
    (sl : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax)))
    {tgt : { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (ctx.encPos v (.outTerm p_lo j), x') ∨ ctx.atomWDst ao = (ctx.encPos v (.outTerm p_lo j), x')) }}
    (h : ctx.auxSlotTargetAt v (.outTerm p_lo j) x' ax sl = Sum.inr tgt) :
    let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
    let s : Fin ctx.L_slices × Fin ctx.w₀ := cast hAuxEq ax
    (sl.1 = 0 ∧ tgt.1 = .outRowRootW gb j s.1 s.2) ∨
    (sl.1 = 1 ∧ ∃ ep, ctx.outSlotEndpt gb j s.1 s.2 = some ep ∧
      ctx.auxTarget_outTerm_used v p_lo j x' hg s.1 ep = Sum.inr tgt) := by
  have hnf : ¬(ctx.isFrozen v = true) := by rw [hg.1]; decide
  unfold auxSlotTargetAt at h; rw [dif_neg hnf] at h; dsimp only at h; rw [dif_pos hg] at h
  split_ifs at h with hs0
  · left; refine ⟨hs0, ?_⟩; injection h with ht; exact congrArg Subtype.val ht.symm
  · right
    have hlt2 : sl.1 < 2 := by
      have hle : ctx.auxPortCount (ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax) ≤ 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
        cases ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j (cast hAuxEq ax).1 (cast hAuxEq ax).2 with
        | none => simp only [Option.elim_none]; unfold auxPortCount; rw [dif_pos (by dsimp only; omega)]; simp only [Nat.reduceEqDiff, ↓reduceIte]; omega
        | some _ => simp only [Option.elim_some]; unfold auxPortCount; rw [dif_pos (by dsimp only; omega)]; simp only [↓reduceIte]; omega
      exact lt_of_lt_of_le sl.2 hle
    refine ⟨by omega, ?_⟩
    set gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
    set s : Fin ctx.L_slices × Fin ctx.w₀ := cast hAuxEq ax
    have hstep : ∀ (o : Option (ctx.GoodEndpt gb ((ctx.bvnPermEquiv gb s.1).symm j) j))
        (ho : o = ctx.outSlotEndpt gb j s.1 s.2),
        (match ho0 : o with
         | none => False.elim (by
             have htp : ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax = ⟨0, by dsimp only [numAuxTypes]; omega⟩ := by
               unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
               change Option.elim (ctx.outSlotEndpt gb j s.1 s.2) _ _ = _; rw [← ho, ho0]; rfl
             have h1 : sl.1 < ctx.auxPortCount ⟨0, by dsimp only [numAuxTypes]; omega⟩ :=
               Nat.lt_of_lt_of_eq sl.2 (congrArg ctx.auxPortCount htp)
             have hpc : ctx.auxPortCount ⟨0, by dsimp only [numAuxTypes]; omega⟩ = 1 := by
               unfold auxPortCount; rw [dif_pos (by dsimp only; omega)]; rfl
             have := Nat.lt_of_lt_of_eq h1 hpc; omega)
         | some ep => ctx.auxTarget_outTerm_used v p_lo j x' hg s.1 ep) = Sum.inr tgt →
        ∃ ep, o = some ep ∧ ctx.auxTarget_outTerm_used v p_lo j x' hg s.1 ep = Sum.inr tgt := by
      intro o ho h1
      cases o with
      | none => exact False.elim (by
          have htp : ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax = ⟨0, by dsimp only [numAuxTypes]; omega⟩ := by
            unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
            change Option.elim (ctx.outSlotEndpt gb j s.1 s.2) _ _ = _; rw [← ho]; rfl
          have h1' : sl.1 < ctx.auxPortCount ⟨0, by dsimp only [numAuxTypes]; omega⟩ :=
            Nat.lt_of_lt_of_eq sl.2 (congrArg ctx.auxPortCount htp)
          have hpc : ctx.auxPortCount ⟨0, by dsimp only [numAuxTypes]; omega⟩ = 1 := by
            unfold auxPortCount; rw [dif_pos (by dsimp only; omega)]; rfl
          have := Nat.lt_of_lt_of_eq h1' hpc; omega)
      | some ep => exact ⟨ep, rfl, h1⟩
    exact hstep (ctx.outSlotEndpt gb j s.1 s.2) rfl h

private lemma auxSlotTargetAt_rotVert_outer_inj (v : Fin ctx.H) (p_lo : Fin ctx.r) (rv : Fin ctx.ℛ.numVerts)
    (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x')
    {ax₁ ax₂ : ctx.CellAuxAt v (.rotVert p_lo rv) x'}
    {sl₁ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax₁))}
    {sl₂ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.rotVert p_lo rv) x' ax₂))}
    {tgt₁ tgt₂ : { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (ctx.encPos v (.rotVert p_lo rv), x') ∨ ctx.atomWDst ao = (ctx.encPos v (.rotVert p_lo rv), x')) }}
    (h1 : ctx.auxSlotTargetAt v (.rotVert p_lo rv) x' ax₁ sl₁ = Sum.inr tgt₁)
    (h2 : ctx.auxSlotTargetAt v (.rotVert p_lo rv) x' ax₂ sl₂ = Sum.inr tgt₂)
    (hao : tgt₁.1 = tgt₂.1) :
    ax₁ = ax₂ ∧ sl₁.1 = sl₂.1 := by
  have hnf : ¬(ctx.isFrozen v = true) := by rw [hg.1]; decide
  have hAuxEq : ctx.CellAuxAt v (.rotVert p_lo rv) x' = ctx.RotVertAux rv := by
    unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]
  rcases ctx.auxSlotTargetAt_rotVert_eq_inr v p_lo rv x' hg hAuxEq ax₁ sl₁ h1 with ⟨l₁, hd₁, hax₁, hr₁⟩
  rcases ctx.auxSlotTargetAt_rotVert_eq_inr v p_lo rv x' hg hAuxEq ax₂ sl₂ h2 with ⟨l₂, hd₂, hax₂, hr₂⟩
  unfold auxTarget_rotVert at hr₁ hr₂; dsimp only at hr₁ hr₂
  split at hr₁
  · rename_i ie₁ hw₁
    by_cases hl1 : rotIntIsLocal ctx.ℛ ie₁ = true
    · rw [dif_pos hl1] at hr₁; cases hr₁
    · rw [dif_neg hl1] at hr₁
      split at hr₂
      · rename_i ie₂ hw₂
        by_cases hl2 : rotIntIsLocal ctx.ℛ ie₂ = true
        · rw [dif_pos hl2] at hr₂; cases hr₂
        · rw [dif_neg hl2] at hr₂
          injection hr₁ with ht1; injection hr₂ with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with _ hl hie
          have hie_eq : ie₁ = ie₂ := congrArg Subtype.val hie
          subst hie_eq
          have hout := rotInt_outer_endpoints ctx.ℛ ctx.hℛ_touch ie₁ (Bool.eq_false_iff.mpr hl1)
          have hp_eq : (⟨sl₁.1, hd₁⟩ : Fin (ctx.ℛ.deg rv)) = ⟨sl₂.1, hd₂⟩ := by
            rcases hout.2.2.2 rv ⟨sl₁.1, hd₁⟩ hw₁ with rfl | rfl
            · exact (hout.2.1.choose_spec.2 ⟨sl₁.1, hd₁⟩ hw₁).trans (hout.2.1.choose_spec.2 ⟨sl₂.1, hd₂⟩ hw₂).symm
            · exact (hout.2.2.1.choose_spec.2 ⟨sl₁.1, hd₁⟩ hw₁).trans (hout.2.2.1.choose_spec.2 ⟨sl₂.1, hd₂⟩ hw₂).symm
          exact ⟨cast_inj_eq hAuxEq (hax₁.trans ((congrArg Sum.inl hl).trans hax₂.symm)), congrArg Fin.val hp_eq⟩
      · split_ifs at hr₂
        · injection hr₁ with ht1; injection hr₂ with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
        · injection hr₁ with ht1; injection hr₂ with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
  · rename_i ext₁ hw₁
    split at hr₂
    · split_ifs at hr₁ hr₂ <;>
        (injection hr₁ with ht1; injection hr₂ with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw)
    · rename_i ext₂ hw₂
      split_ifs at hr₁ with ha1 ha2
      · split_ifs at hr₂ with hb1 hb2
        · injection hr₁ with ht1; injection hr₂ with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with _ ha hl hlane
          have hsub : (finProdFinEquiv.symm ext₁).2.1 = (finProdFinEquiv.symm ext₂).2.1 := by
            have := congrArg Fin.val hlane; dsimp only at this; omega
          have hext : ext₁ = ext₂ := finProdFinEquiv.symm.injective (Prod.ext ha (Fin.ext hsub))
          have huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.1
            (finProdFinEquiv.symm ext₁).1 ⟨(finProdFinEquiv.symm ext₁).2.1 - ctx.y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ha1) ha2⟩
          have he1 : finProdFinEquiv ((finProdFinEquiv.symm ext₁).1, ⟨ctx.y + ((finProdFinEquiv.symm ext₁).2.1 - ctx.y), by have := (finProdFinEquiv.symm ext₁).2.2; omega⟩) = ext₁ := by
            have hpair : ((finProdFinEquiv.symm ext₁).1, (⟨ctx.y + ((finProdFinEquiv.symm ext₁).2.1 - ctx.y), by have := (finProdFinEquiv.symm ext₁).2.2; omega⟩ : Fin (ctx.y + 2 * ctx.w₀))) = finProdFinEquiv.symm ext₁ :=
              Prod.ext rfl (Fin.ext (by dsimp only; omega))
            rw [hpair]; exact Equiv.apply_symm_apply _ _
          have hp1 := huniq.choose_spec.2 ⟨rv, ⟨sl₁.1, hd₁⟩⟩ (hw₁.trans (congrArg Sum.inr he1.symm))
          have hp2 := huniq.choose_spec.2 ⟨rv, ⟨sl₂.1, hd₂⟩⟩ (hw₂.trans (congrArg Sum.inr (hext.symm.trans he1.symm)))
          have hp_eq : (⟨sl₁.1, hd₁⟩ : Fin (ctx.ℛ.deg rv)) = ⟨sl₂.1, hd₂⟩ := eq_of_heq (Sigma.mk.inj (hp1.trans hp2.symm)).2
          exact ⟨cast_inj_eq hAuxEq (hax₁.trans ((congrArg Sum.inl hl).trans hax₂.symm)), congrArg Fin.val hp_eq⟩
        · injection hr₁ with ht1; injection hr₂ with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
      · split_ifs at hr₂ with hb1 hb2
        · injection hr₁ with ht1; injection hr₂ with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
        · injection hr₁ with ht1; injection hr₂ with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with _ ha hl hlane
          have hsub : (finProdFinEquiv.symm ext₁).2.1 = (finProdFinEquiv.symm ext₂).2.1 := by
            have := congrArg Fin.val hlane; dsimp only at this; omega
          have hext : ext₁ = ext₂ := finProdFinEquiv.symm.injective (Prod.ext ha (Fin.ext hsub))
          have huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.2
            (finProdFinEquiv.symm ext₁).1 ⟨(finProdFinEquiv.symm ext₁).2.1 - (ctx.y + ctx.w₀), by have := (finProdFinEquiv.symm ext₁).2.2; dsimp only [y, w₀] at *; omega⟩
          have he1 : finProdFinEquiv ((finProdFinEquiv.symm ext₁).1, ⟨ctx.y + ctx.w₀ + ((finProdFinEquiv.symm ext₁).2.1 - (ctx.y + ctx.w₀)), by have := (finProdFinEquiv.symm ext₁).2.2; dsimp only [y, w₀] at *; omega⟩) = ext₁ := by
            have hpair : ((finProdFinEquiv.symm ext₁).1, (⟨ctx.y + ctx.w₀ + ((finProdFinEquiv.symm ext₁).2.1 - (ctx.y + ctx.w₀)), by have := (finProdFinEquiv.symm ext₁).2.2; dsimp only [y, w₀] at *; omega⟩ : Fin (ctx.y + 2 * ctx.w₀))) = finProdFinEquiv.symm ext₁ :=
              Prod.ext rfl (Fin.ext (by dsimp only; omega))
            rw [hpair]; exact Equiv.apply_symm_apply _ _
          have hp1 := huniq.choose_spec.2 ⟨rv, ⟨sl₁.1, hd₁⟩⟩ (hw₁.trans (congrArg Sum.inr he1.symm))
          have hp2 := huniq.choose_spec.2 ⟨rv, ⟨sl₂.1, hd₂⟩⟩ (hw₂.trans (congrArg Sum.inr (hext.symm.trans he1.symm)))
          have hp_eq : (⟨sl₁.1, hd₁⟩ : Fin (ctx.ℛ.deg rv)) = ⟨sl₂.1, hd₂⟩ := eq_of_heq (Sigma.mk.inj (hp1.trans hp2.symm)).2
          exact ⟨cast_inj_eq hAuxEq (hax₁.trans ((congrArg Sum.inl hl).trans hax₂.symm)), congrArg Fin.val hp_eq⟩

private lemma ggCross_src_eq (U : ctx.ActUnit)
    (hvalid : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.ggCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true) :
    ctx.atomWSrc (.unitW ⟨(U, .ggCross), hvalid⟩) =
      (ctx.encPos (ctx.uPos U false) (.outTerm (ctx.uPLo U false)
        (ctx.unitOutTerm (ctx.uPos U false) (ctx.uBlk U false) (ctx.uActIdx U false) U.1.2.2.1)),
       ctx.uXOut U false) := by
  have hb : ctx.uIsBad U false = false := by
    simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using (Bool.and_eq_true _ _ |>.mp hvalid).1
  have hout := ctx.uOutTerm_good_spec U false hb
  apply Prod.ext
  · dsimp only [atomWSrc, atomWHost, hostSrc, hostSrcSlot, uPos, uBlk, uActIdx]
    apply ctx.encPos_eq rfl
    congr 1; apply Fin.ext
    dsimp only [uPos, uBlk, uActIdx] at hout
    simp only [Bool.false_eq_true, ↓reduceIte] at hout
    exact hout.2.1.symm
  · rfl

private lemma ggCross_endpt_eq (U : ctx.ActUnit)
    (hvalid : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.ggCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true)
    (isDst : Bool) :
    (if isDst then ctx.atomWDst (.unitW ⟨(U, .ggCross), hvalid⟩) else ctx.atomWSrc (.unitW ⟨(U, .ggCross), hvalid⟩)) =
      (ctx.encPos (ctx.uPos U isDst) (.outTerm (ctx.uPLo U isDst)
        (ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1)),
       ctx.uXOut U isDst) := by
  cases isDst
  · exact ctx.ggCross_src_eq U hvalid
  · exact ctx.ggCross_dst_eq U hvalid

private lemma ggCross_ne_same_outTerm (U : ctx.ActUnit)
    (hvalid : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.ggCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true)
    (gb : ctx.GoodBase) (j : Fin ctx.Y)
    (a₁ : Fin ctx.Y) (ep₁ : ctx.GoodEndpt gb a₁ j)
    (a₂ : Fin ctx.Y) (ep₂ : ctx.GoodEndpt gb a₂ j)
    (h1 : (ctx.endptToUnit gb a₁ j ep₁).1 = U) (h2 : (ctx.endptToUnit gb a₂ j ep₂).1 = U)
    (hb1 : (ctx.endptToUnit gb a₁ j ep₁).2 = false) (hb2 : (ctx.endptToUnit gb a₂ j ep₂).2 = true) :
    False := by
  have hEnd : ∀ (a : Fin ctx.Y) (ep : ctx.GoodEndpt gb a j) (b : Bool),
      (ctx.endptToUnit gb a j ep).1 = U → (ctx.endptToUnit gb a j ep).2 = b →
      (if b then ctx.atomWDst (.unitW ⟨(U, .ggCross), hvalid⟩) else ctx.atomWSrc (.unitW ⟨(U, .ggCross), hvalid⟩)) =
        (ctx.encPos gb.1.1 (.outTerm gb.1.2.1 j), gb.1.2.2) := by
    intro a ep b hU hb
    rw [ctx.ggCross_endpt_eq U hvalid b]
    have hp := ctx.endptToUnit_good_props gb a j ep
    have hpos : ctx.uPos U b = gb.1.1 := by rw [← hU, ← hb]; exact hp.1
    have hplo : ctx.uPLo U b = gb.1.2.1 := by rw [← hU, ← hb]; exact congrArg (fun g => g.1.2.1) hp.2.2.2.2.1
    have hxout : ctx.uXOut U b = gb.1.2.2 := by rw [← hU, ← hb]; exact congrArg (fun g => g.1.2.2) hp.2.2.2.2.1
    have hj : ctx.unitOutTerm (ctx.uPos U b) (ctx.uBlk U b) (ctx.uActIdx U b) U.1.2.2.1 = j := by
      rw [← hU, ← hb]; exact hp.2.2.2.2.2.2
    exact Prod.ext (ctx.encPos_eq hpos (congrArg₂ LocalSlot.outTerm hplo hj)) hxout
  have hsrc := hEnd a₁ ep₁ false h1 hb1
  have hdst := hEnd a₂ ep₂ true h2 hb2
  simp only [Bool.false_eq_true, ↓reduceIte] at hsrc hdst
  exact ctx.hostSrc_ne_dst (ctx.atomWHost (.unitW ⟨(U, .ggCross), hvalid⟩)) (congrArg Prod.fst (hsrc.trans hdst.symm))

private lemma auxSlotTargetAt_outTerm_outer_inj (v : Fin ctx.H) (p_lo : Fin ctx.r) (j : Fin ctx.Y)
    (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x')
    {ax₁ ax₂ : ctx.CellAuxAt v (.outTerm p_lo j) x'}
    {sl₁ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax₁))}
    {sl₂ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax₂))}
    {tgt₁ tgt₂ : { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (ctx.encPos v (.outTerm p_lo j), x') ∨ ctx.atomWDst ao = (ctx.encPos v (.outTerm p_lo j), x')) }}
    (h1 : ctx.auxSlotTargetAt v (.outTerm p_lo j) x' ax₁ sl₁ = Sum.inr tgt₁)
    (h2 : ctx.auxSlotTargetAt v (.outTerm p_lo j) x' ax₂ sl₂ = Sum.inr tgt₂)
    (hao : tgt₁.1 = tgt₂.1) :
    ax₁ = ax₂ ∧ sl₁.1 = sl₂.1 := by
  have hnf : ¬(ctx.isFrozen v = true) := by rw [hg.1]; decide
  have hAuxEq : ctx.CellAuxAt v (.outTerm p_lo j) x' = (Fin ctx.L_slices × Fin ctx.w₀) := by
    unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]
  rcases ctx.auxSlotTargetAt_outTerm_eq_inr v p_lo j x' hg hAuxEq ax₁ sl₁ h1 with ⟨hs1, hw1⟩ | ⟨hs1, ep₁, ho1, hu1⟩
  · rcases ctx.auxSlotTargetAt_outTerm_eq_inr v p_lo j x' hg hAuxEq ax₂ sl₂ h2 with ⟨hs2, hw2⟩ | ⟨_, ep₂, _, hu2⟩
    · have hw : (AtomWireRaw.outRowRootW ⟨(v, p_lo, x'), hg⟩ j (cast hAuxEq ax₁).1 (cast hAuxEq ax₁).2 : ctx.AtomWire) =
          AtomWireRaw.outRowRootW ⟨(v, p_lo, x'), hg⟩ j (cast hAuxEq ax₂).1 (cast hAuxEq ax₂).2 :=
        hw1.symm.trans (hao.trans hw2)
      injection hw with _ _ hl hlane
      exact ⟨cast_inj_eq hAuxEq (Prod.ext hl hlane), hs1.trans hs2.symm⟩
    · exfalso; unfold auxTarget_outTerm_used at hu2; dsimp only at hu2
      split_ifs at hu2 <;> (injection hu2 with ht2; have hw := hw1.symm.trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw)
  · rcases ctx.auxSlotTargetAt_outTerm_eq_inr v p_lo j x' hg hAuxEq ax₂ sl₂ h2 with ⟨_, hw2⟩ | ⟨hs2, ep₂, ho2, hu2⟩
    · exfalso; unfold auxTarget_outTerm_used at hu1; dsimp only at hu1
      split_ifs at hu1 <;> (injection hu1 with ht1; have hw := (congrArg Subtype.val ht1).trans (hao.trans hw2); cases hw)
    · let gb : ctx.GoodBase := ⟨(v, p_lo, x'), hg⟩
      let s₁ := cast hAuxEq ax₁; let s₂ := cast hAuxEq ax₂
      unfold auxTarget_outTerm_used at hu1 hu2; dsimp only at hu1 hu2
      let ui₁ := ctx.endptToUnit gb ((ctx.bvnPermEquiv gb s₁.1).symm j) j ep₁
      let ui₂ := ctx.endptToUnit gb ((ctx.bvnPermEquiv gb s₂.1).symm j) j ep₂
      have hui : ui₁ = ui₂ := by
        by_cases hop1 : ctx.uIsBad ui₁.1 (!ui₁.2) = false <;> by_cases hop2 : ctx.uIsBad ui₂.1 (!ui₂.2) = false
        · rw [dif_pos hop1] at hu1; rw [dif_pos hop2] at hu2
          injection hu1 with ht1; injection hu2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU : ui₁.1 = ui₂.1 := congrArg (fun z => z.1.1) hsub
          have hb : ui₁.2 = ui₂.2 := by
            by_contra hne
            have h1b : ctx.uIsBad ui₁.1 ui₁.2 = false := (ctx.endptToUnit_good_props gb _ j ep₁).2.2.2.1
            have hval1 : unitStepValid (ctx.uIsBad ui₁.1 false) (ctx.uIsBad ui₁.1 true) (.ggCross : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true := by
              cases h : ui₁.2
              · rw [h] at h1b hop1; simp only [Bool.not_false] at hop1; simp [unitStepValid, h1b, hop1]
              · rw [h] at h1b hop1; simp only [Bool.not_true] at hop1; simp [unitStepValid, h1b, hop1]
            cases hb1 : ui₁.2 <;> cases hb2 : ui₂.2
            · exact hne (hb1.trans hb2.symm)
            · exact ctx.ggCross_ne_same_outTerm ui₁.1 hval1 gb j _ ep₁ _ ep₂ rfl hU.symm hb1 hb2
            · exact ctx.ggCross_ne_same_outTerm ui₁.1 hval1 gb j _ ep₂ _ ep₁ hU.symm rfl hb2 hb1
            · exact hne (hb1.trans hb2.symm)
          exact Prod.ext hU hb
        · rw [dif_pos hop1] at hu1; rw [dif_neg hop2] at hu2
          injection hu1 with ht1; injection hu2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_neg hop1] at hu1; rw [dif_pos hop2] at hu2
          injection hu1 with ht1; injection hu2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_neg hop1] at hu1; rw [dif_neg hop2] at hu2
          injection hu1 with ht1; injection hu2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub
          have hU : ui₁.1 = ui₂.1 := congrArg (fun z => z.1.1) hsub
          have hst : UnitStep.contUpAtt ui₁.2 = UnitStep.contUpAtt ui₂.2 := congrArg (fun z => z.1.2) hsub
          injection hst with hb
          exact Prod.ext hU hb
      have hp1 := ctx.endptToUnit_good_props gb ((ctx.bvnPermEquiv gb s₁.1).symm j) j ep₁
      have hp2 := ctx.endptToUnit_good_props gb ((ctx.bvnPermEquiv gb s₂.1).symm j) j ep₂
      have ha_eq : (ctx.bvnPermEquiv gb s₁.1).symm j = (ctx.bvnPermEquiv gb s₂.1).symm j :=
        hp1.2.2.2.2.2.1.symm.trans ((congrArg (fun u => ctx.termOf (ctx.uPos u.1 u.2) (ctx.uBlk u.1 u.2)) hui).trans hp2.2.2.2.2.2.1)
      have hep_val : ep₁.1 = ep₂.1 := by
        have hch1 : ep₁.1.2.2 = ui₁.1.1.2.2 := rfl
        have hch2 : ep₂.1.2.2 = ui₂.1.1.2.2 := rfl
        exact Prod.ext (hp1.2.1.symm.trans ((congrArg (fun u => ctx.uBlk u.1 u.2) hui).trans hp2.2.1))
          (Prod.ext (hp1.2.2.1.symm.trans ((congrArg (fun u => ctx.uActIdx u.1 u.2) hui).trans hp2.2.2.1))
            (hch1.trans ((congrArg (fun u => u.1.1.2.2) hui).trans hch2.symm)))
      have hs_eq : s₁ = s₂ := by
        unfold outSlotEndpt at ho1 ho2
        have hslot1 := ctx.slotOfEndpt_of_endptOfSlot gb ((ctx.bvnPermEquiv gb s₁.1).symm j) j
          ⟨(s₁.1, s₁.2), (ctx.bvnPermEquiv gb s₁.1).apply_symm_apply j⟩ ep₁ ho1
        have hslot2 := ctx.slotOfEndpt_of_endptOfSlot gb ((ctx.bvnPermEquiv gb s₂.1).symm j) j
          ⟨(s₂.1, s₂.2), (ctx.bvnPermEquiv gb s₂.1).apply_symm_apply j⟩ ep₂ ho2
        have hval := ctx.slotOfEndpt_val_eq rfl ha_eq rfl hep_val
        rw [hslot1, hslot2] at hval; exact hval
      exact ⟨cast_inj_eq hAuxEq hs_eq, hs1.trans hs2.symm⟩

private lemma auxSlotTargetAt_badTree_outer_inj (v : Fin ctx.H) (sl : Fin (2 * ctx.r))
    (m : Fin (treeNumNodes ctx.h_bad)) (x' : Fin ctx.μ_out → Bool) (hnf : ¬(ctx.isFrozen v = true))
    {ax₁ ax₂ : ctx.CellAuxAt v (.badTree sl m) x'}
    {sl₁ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.badTree sl m) x' ax₁))}
    {sl₂ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v (.badTree sl m) x' ax₂))}
    {tgt₁ tgt₂ : { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (ctx.encPos v (.badTree sl m), x') ∨ ctx.atomWDst ao = (ctx.encPos v (.badTree sl m), x')) }}
    (h1 : ctx.auxSlotTargetAt v (.badTree sl m) x' ax₁ sl₁ = Sum.inr tgt₁)
    (h2 : ctx.auxSlotTargetAt v (.badTree sl m) x' ax₂ sl₂ = Sum.inr tgt₂)
    (hao : tgt₁.1 = tgt₂.1) :
    ax₁ = ax₂ ∧ sl₁.1 = sl₂.1 := by
  have hAuxEq : ctx.CellAuxAt v (.badTree sl m) x' = ctx.BadTreeAux v sl m x' := by unfold CellAuxAt; rw [if_neg hnf]
  have hpc : ∀ ax : ctx.CellAuxAt v (.badTree sl m) x', ctx.auxPortCount (ctx.cellAuxTypeAt v (.badTree sl m) x' ax) = 2 := by
    intro ax; unfold cellAuxTypeAt; rw [dif_neg hnf]; unfold auxPortCount; simp
  have hs1lt : sl₁.1 < 2 := Nat.lt_of_lt_of_eq sl₁.2 (hpc ax₁)
  have hs2lt : sl₂.1 < 2 := Nat.lt_of_lt_of_eq sl₂.2 (hpc ax₂)
  unfold auxSlotTargetAt at h1 h2; rw [dif_neg hnf] at h1 h2; dsimp only at h1 h2
  unfold auxTarget_badTree at h1 h2; dsimp only at h1 h2
  set a₁ := cast hAuxEq ax₁; set a₂ := cast hAuxEq ax₂
  by_cases hs10 : sl₁.1 = 0 <;> by_cases hs20 : sl₂.1 = 0
  · rw [if_pos hs10] at h1; rw [if_pos hs20] at h2
    by_cases h0 : (treeNodeLev ctx.h_bad m).1 = 0
    · rw [dif_pos h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
      have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
      injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub
      have hst : UnitStep.badRoot a₁.1.2 = UnitStep.badRoot a₂.1.2 := congrArg (fun z => z.1.2) hsub
      injection hst with hb
      exact ⟨cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb)), hs10.trans hs20.symm⟩
    · rw [dif_neg h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
      have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
      injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub
      have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb _
      exact ⟨cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb)), hs10.trans hs20.symm⟩
  · exfalso; rw [if_pos hs10] at h1; rw [if_neg hs20] at h2
    by_cases h0 : (treeNodeLev ctx.h_bad m).1 = 0
    · rw [dif_pos h0] at h1; by_cases hl : (treeNodeLev ctx.h_bad m).1 < ctx.h_bad
      · rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2
        have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
        injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
      · rw [dif_neg hl] at h2; split_ifs at h2 <;>
          (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
           injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
    · rw [dif_neg h0] at h1; by_cases hl : (treeNodeLev ctx.h_bad m).1 < ctx.h_bad
      · rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2
        have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
        injection hw with hsub; have hst := congrArg (fun z => z.1.2) hsub
        injection hst with _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
      · rw [dif_neg hl] at h2; split_ifs at h2 <;>
          (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
           injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
  · exfalso; rw [if_neg hs10] at h1; rw [if_pos hs20] at h2
    by_cases h0 : (treeNodeLev ctx.h_bad m).1 = 0
    · rw [dif_pos h0] at h2; by_cases hl : (treeNodeLev ctx.h_bad m).1 < ctx.h_bad
      · rw [dif_pos hl] at h1; injection h1 with ht1; injection h2 with ht2
        have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
        injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
      · rw [dif_neg hl] at h1; split_ifs at h1 <;>
          (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
           injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
    · rw [dif_neg h0] at h2; by_cases hl : (treeNodeLev ctx.h_bad m).1 < ctx.h_bad
      · rw [dif_pos hl] at h1; injection h1 with ht1; injection h2 with ht2
        have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
        injection hw with hsub; have hst := congrArg (fun z => z.1.2) hsub
        injection hst with _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
      · rw [dif_neg hl] at h1; split_ifs at h1 <;>
          (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
           injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
  · rw [if_neg hs10] at h1; rw [if_neg hs20] at h2
    have hsl_eq : sl₁.1 = sl₂.1 := by omega
    by_cases hl : (treeNodeLev ctx.h_bad m).1 < ctx.h_bad
    · rw [dif_pos hl] at h1 h2; injection h1 with ht1; injection h2 with ht2
      have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
      injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub
      have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb _
      exact ⟨cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb)), hsl_eq⟩
    · rw [dif_neg hl] at h1 h2
      have hlast : treeNodeLev ctx.h_bad m = ⟨ctx.h_bad, Nat.lt_succ_self ctx.h_bad⟩ :=
        Fin.ext (by dsimp only; have := (treeNodeLev ctx.h_bad m).2; omega)
      by_cases hop1 : ctx.uIsBad a₁.1.1 (!a₁.1.2) = true <;> by_cases hop2 : ctx.uIsBad a₂.1.1 (!a₂.1.2) = true
      · rw [dif_pos hop1] at h1; rw [dif_pos hop2] at h2
        injection h1 with ht1; injection h2 with ht2
        have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
        injection hw with hsub; have hU : a₁.1.1 = a₂.1.1 := congrArg (fun z => z.1.1) hsub
        have hb : a₁.1.2 = a₂.1.2 := by
          by_contra hne
          have hsrc : ctx.atomWSrc tgt₁.1 = (ctx.encPos v (.badTree sl m), x') := by
            cases hb1 : a₁.1.2
            · rw [← congrArg Subtype.val ht1]; dsimp only [atomWSrc, atomWHost, hostSrc, hostSrcSlot, atomWSrcBlk]
              have hm1 : treeLeafNode ctx.h_bad (ctx.uBadLeaf a₁.1.1 a₁.1.2) = m := by rw [← treeNodeAt_last, ← hlast]; exact a₁.2.2.2.2.2
              rw [hb1] at hm1
              refine Prod.ext (ctx.encPos_eq (by have := a₁.2.2.1; rw [hb1] at this; exact this) (congrArg₂ LocalSlot.badTree (by have := a₁.2.2.2.1; rw [hb1] at this; exact this) hm1)) (by have := a₁.2.2.2.2.1; rw [hb1] at this; exact this)
            · have hb2 : a₂.1.2 = false := by cases h : a₂.1.2 <;> simp_all
              rw [hao, ← congrArg Subtype.val ht2]; dsimp only [atomWSrc, atomWHost, hostSrc, hostSrcSlot, atomWSrcBlk]
              have hm2 : treeLeafNode ctx.h_bad (ctx.uBadLeaf a₂.1.1 a₂.1.2) = m := by rw [← treeNodeAt_last, ← hlast]; exact a₂.2.2.2.2.2
              rw [hb2] at hm2
              refine Prod.ext (ctx.encPos_eq (by have := a₂.2.2.1; rw [hb2] at this; exact this) (congrArg₂ LocalSlot.badTree (by have := a₂.2.2.2.1; rw [hb2] at this; exact this) hm2)) (by have := a₂.2.2.2.2.1; rw [hb2] at this; exact this)
          have hdst : ctx.atomWDst tgt₁.1 = (ctx.encPos v (.badTree sl m), x') := by
            cases hb1 : a₁.1.2
            · have hb2 : a₂.1.2 = true := by cases h : a₂.1.2 <;> simp_all
              rw [hao, ← congrArg Subtype.val ht2, ctx.bbCross_dst_eq]
              have hm2 : treeLeafNode ctx.h_bad (ctx.uBadLeaf a₂.1.1 a₂.1.2) = m := by rw [← treeNodeAt_last, ← hlast]; exact a₂.2.2.2.2.2
              rw [hb2] at hm2
              refine Prod.ext (ctx.encPos_eq (by have := a₂.2.2.1; rw [hb2] at this; exact this) (congrArg₂ LocalSlot.badTree (by have := a₂.2.2.2.1; rw [hb2] at this; exact this) hm2)) (by have := a₂.2.2.2.2.1; rw [hb2] at this; exact this)
            · rw [← congrArg Subtype.val ht1, ctx.bbCross_dst_eq]
              have hm1 : treeLeafNode ctx.h_bad (ctx.uBadLeaf a₁.1.1 a₁.1.2) = m := by rw [← treeNodeAt_last, ← hlast]; exact a₁.2.2.2.2.2
              rw [hb1] at hm1
              refine Prod.ext (ctx.encPos_eq (by have := a₁.2.2.1; rw [hb1] at this; exact this) (congrArg₂ LocalSlot.badTree (by have := a₁.2.2.2.1; rw [hb1] at this; exact this) hm1)) (by have := a₁.2.2.2.2.1; rw [hb1] at this; exact this)
          exact ctx.hostSrc_ne_dst (ctx.atomWHost tgt₁.1) (congrArg Prod.fst (hsrc.trans hdst.symm))
        exact ⟨cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb)), hsl_eq⟩
      · exfalso; rw [dif_pos hop1] at h1; rw [dif_neg hop2] at h2; split_ifs at h2 <;>
          (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
           injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
      · exfalso; rw [dif_neg hop1] at h1; rw [dif_pos hop2] at h2; split_ifs at h1 <;>
          (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
           injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
      · rw [dif_neg hop1] at h1; rw [dif_neg hop2] at h2
        by_cases hd1 : a₁.1.2 = true <;> by_cases hd2 : a₂.1.2 = true
        · rw [dif_pos hd1] at h1; rw [dif_pos hd2] at h2
          injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU : a₁.1.1 = a₂.1.1 := congrArg (fun z => z.1.1) hsub
          exact ⟨cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU (hd1.trans hd2.symm))), hsl_eq⟩
        · exfalso; rw [dif_pos hd1] at h1; rw [dif_neg hd2] at h2
          injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · exfalso; rw [dif_neg hd1] at h1; rw [dif_pos hd2] at h2
          injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_neg hd1] at h1; rw [dif_neg hd2] at h2
          injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU : a₁.1.1 = a₂.1.1 := congrArg (fun z => z.1.1) hsub
          exact ⟨cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU ((Bool.eq_false_iff.mpr hd1).trans (Bool.eq_false_iff.mpr hd2).symm))), hsl_eq⟩

private lemma auxSlotTargetAt_outer_inj (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool)
    {ax₁ ax₂ : ctx.CellAuxAt v ls x'}
    {sl₁ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax₁))}
    {sl₂ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax₂))}
    {tgt₁ tgt₂ : { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧
      (ctx.atomWSrc ao = (ctx.encPos v ls, x') ∨ ctx.atomWDst ao = (ctx.encPos v ls, x')) }}
    (h1 : ctx.auxSlotTargetAt v ls x' ax₁ sl₁ = Sum.inr tgt₁)
    (h2 : ctx.auxSlotTargetAt v ls x' ax₂ sl₂ = Sum.inr tgt₂)
    (hao : tgt₁.1 = tgt₂.1) :
    (⟨ax₁, sl₁⟩ : Σ ax : ctx.CellAuxAt v ls x', Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax))) = ⟨ax₂, sl₂⟩ := by
  have mk_sigma_eq : ax₁ = ax₂ → sl₁.1 = sl₂.1 →
      (⟨ax₁, sl₁⟩ : Σ ax : ctx.CellAuxAt v ls x', Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax))) = ⟨ax₂, sl₂⟩ := by
    intro hax hsl; subst hax; exact congrArg (Sigma.mk ax₁) (Fin.ext hsl)
  by_cases hf : ctx.isFrozen v = true
  · exfalso; exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_pos hf]) ax₁)
  · cases ls with
    | colSlot _ => exfalso; exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]) ax₁)
    | zeroAct _ => exfalso; exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]) ax₁)
    | inTerm p_lo a =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · have hAuxEq : ctx.CellAuxAt v (.inTerm p_lo a) x' = ctx.InTermAux ⟨(v, p_lo, x'), hg⟩ a := by
          unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [dif_pos hg]
        unfold auxSlotTargetAt at h1 h2; rw [dif_neg hf] at h1 h2; dsimp only at h1 h2; rw [dif_pos hg] at h1 h2
        injection h1 with ht1; injection h2 with ht2
        have hwa : (AtomWireRaw.inRowRootW ⟨(v, p_lo, x'), hg⟩ a (cast hAuxEq ax₁).1.1 (cast hAuxEq ax₁).1.2 : ctx.AtomWire) =
            AtomWireRaw.inRowRootW ⟨(v, p_lo, x'), hg⟩ a (cast hAuxEq ax₂).1.1 (cast hAuxEq ax₂).1.2 :=
          (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
        injection hwa with _ _ hl hlane
        have hpc : ∀ ax : ctx.CellAuxAt v (.inTerm p_lo a) x', ctx.auxPortCount (ctx.cellAuxTypeAt v (.inTerm p_lo a) x' ax) = 1 := by
          intro ax; unfold cellAuxTypeAt; rw [dif_neg hf]; dsimp only; rw [dif_pos hg]; unfold auxPortCount; simp
        exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl hlane)))
          (by have := Nat.lt_of_lt_of_eq sl₁.2 (hpc ax₁); have := Nat.lt_of_lt_of_eq sl₂.2 (hpc ax₂); omega)
      · exfalso; exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [dif_neg hg]) ax₁)
    | inRowT p_lo a m =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · have hAuxEq : ctx.CellAuxAt v (.inRowT p_lo a m) x' = ctx.RowTreeAux m := by
          unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]
        have hpc : ∀ ax : ctx.CellAuxAt v (.inRowT p_lo a m) x', ctx.auxPortCount (ctx.cellAuxTypeAt v (.inRowT p_lo a m) x' ax) = 2 := by
          intro ax; unfold cellAuxTypeAt; rw [dif_neg hf]; dsimp only; rw [dif_pos hg]; unfold auxPortCount; simp
        have hs1 : sl₁.1 < 2 := Nat.lt_of_lt_of_eq sl₁.2 (hpc ax₁)
        have hs2 : sl₂.1 < 2 := Nat.lt_of_lt_of_eq sl₂.2 (hpc ax₂)
        unfold auxSlotTargetAt at h1 h2; rw [dif_neg hf] at h1 h2; dsimp only at h1 h2; rw [dif_pos hg] at h1 h2
        unfold auxTarget_inRowT at h1 h2; dsimp only at h1 h2
        by_cases hs10 : sl₁.1 = 0 <;> by_cases hs20 : sl₂.1 = 0
        · rw [if_pos hs10] at h1; rw [if_pos hs20] at h2
          by_cases h0 : (treeNodeLev ctx.h_row m).1 = 0
          · rw [dif_pos h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with _ _ hl hlane
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl hlane))) (hs10.trans hs20.symm)
          · rw [dif_neg h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with _ _ hl hlane _
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl hlane))) (hs10.trans hs20.symm)
        · exfalso; rw [if_pos hs10] at h1; rw [if_neg hs20] at h2
          by_cases h0 : (treeNodeLev ctx.h_row m).1 = 0 <;> by_cases hl : (treeNodeLev ctx.h_row m).1 < ctx.h_row
          · rw [dif_pos h0] at h1; rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
          · rw [dif_pos h0] at h1; rw [dif_neg hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
          · rw [dif_neg h0] at h1; rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with _ _ _ _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
          · rw [dif_neg h0] at h1; rw [dif_neg hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
        · exfalso; rw [if_neg hs10] at h1; rw [if_pos hs20] at h2
          by_cases h0 : (treeNodeLev ctx.h_row m).1 = 0 <;> by_cases hl : (treeNodeLev ctx.h_row m).1 < ctx.h_row
          · rw [dif_pos hl] at h1; rw [dif_pos h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
          · rw [dif_neg hl] at h1; rw [dif_pos h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
          · rw [dif_pos hl] at h1; rw [dif_neg h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with _ _ _ _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
          · rw [dif_neg hl] at h1; rw [dif_neg h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
        · rw [if_neg hs10] at h1; rw [if_neg hs20] at h2
          by_cases hl : (treeNodeLev ctx.h_row m).1 < ctx.h_row
          · rw [dif_pos hl] at h1 h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with _ _ hl' hlane _
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl' hlane))) (by omega)
          · rw [dif_neg hl] at h1 h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with _ _ hl' hlane
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl' hlane))) (by omega)
      · exfalso; exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax₁)
    | outRowT p_lo j m =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · have hAuxEq : ctx.CellAuxAt v (.outRowT p_lo j m) x' = ctx.RowTreeAux m := by
          unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]
        have hpc : ∀ ax : ctx.CellAuxAt v (.outRowT p_lo j m) x', ctx.auxPortCount (ctx.cellAuxTypeAt v (.outRowT p_lo j m) x' ax) = 2 := by
          intro ax; unfold cellAuxTypeAt; rw [dif_neg hf]; dsimp only; rw [dif_pos hg]; unfold auxPortCount; simp
        have hs1 : sl₁.1 < 2 := Nat.lt_of_lt_of_eq sl₁.2 (hpc ax₁)
        have hs2 : sl₂.1 < 2 := Nat.lt_of_lt_of_eq sl₂.2 (hpc ax₂)
        unfold auxSlotTargetAt at h1 h2; rw [dif_neg hf] at h1 h2; dsimp only at h1 h2; rw [dif_pos hg] at h1 h2
        unfold auxTarget_outRowT at h1 h2; dsimp only at h1 h2
        by_cases hs10 : sl₁.1 = 0 <;> by_cases hs20 : sl₂.1 = 0
        · rw [if_pos hs10] at h1; rw [if_pos hs20] at h2
          by_cases h0 : (treeNodeLev ctx.h_row m).1 = 0
          · rw [dif_pos h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with _ _ hl hlane
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl hlane))) (hs10.trans hs20.symm)
          · rw [dif_neg h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with _ _ hl hlane _
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl hlane))) (hs10.trans hs20.symm)
        · exfalso; rw [if_pos hs10] at h1; rw [if_neg hs20] at h2
          by_cases h0 : (treeNodeLev ctx.h_row m).1 = 0 <;> by_cases hl : (treeNodeLev ctx.h_row m).1 < ctx.h_row
          · rw [dif_pos h0] at h1; rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
          · rw [dif_pos h0] at h1; rw [dif_neg hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
          · rw [dif_neg h0] at h1; rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with _ _ _ _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
          · rw [dif_neg h0] at h1; rw [dif_neg hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
        · exfalso; rw [if_neg hs10] at h1; rw [if_pos hs20] at h2
          by_cases h0 : (treeNodeLev ctx.h_row m).1 = 0 <;> by_cases hl : (treeNodeLev ctx.h_row m).1 < ctx.h_row
          · rw [dif_pos hl] at h1; rw [dif_pos h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
          · rw [dif_neg hl] at h1; rw [dif_pos h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
          · rw [dif_pos hl] at h1; rw [dif_neg h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with _ _ _ _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
          · rw [dif_neg hl] at h1; rw [dif_neg h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); cases hw
        · rw [if_neg hs10] at h1; rw [if_neg hs20] at h2
          by_cases hl : (treeNodeLev ctx.h_row m).1 < ctx.h_row
          · rw [dif_pos hl] at h1 h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with _ _ hl' hlane _
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl' hlane))) (by omega)
          · rw [dif_neg hl] at h1 h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with _ _ hl' hlane
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hl' hlane))) (by omega)
      · exfalso; exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax₁)
    | rotVert p_lo rv =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · have hr := ctx.auxSlotTargetAt_rotVert_outer_inj v p_lo rv x' hg h1 h2 hao
        exact mk_sigma_eq hr.1 hr.2
      · exfalso; exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax₁)
    | outTerm p_lo j =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · have hr := ctx.auxSlotTargetAt_outTerm_outer_inj v p_lo j x' hg h1 h2 hao
        exact mk_sigma_eq hr.1 hr.2
      · exfalso; exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax₁)
    | contUpT p_lo cIdx m =>
      have hAuxEq : ctx.CellAuxAt v (.contUpT p_lo cIdx m) x' = ctx.ContUpAux v p_lo cIdx m x' := by unfold CellAuxAt; rw [if_neg hf]
      have hpc : ∀ ax : ctx.CellAuxAt v (.contUpT p_lo cIdx m) x', ctx.auxPortCount (ctx.cellAuxTypeAt v (.contUpT p_lo cIdx m) x' ax) = 2 := by
        intro ax; unfold cellAuxTypeAt; rw [dif_neg hf]; unfold auxPortCount; simp
      have hs1 : sl₁.1 < 2 := Nat.lt_of_lt_of_eq sl₁.2 (hpc ax₁)
      have hs2 : sl₂.1 < 2 := Nat.lt_of_lt_of_eq sl₂.2 (hpc ax₂)
      unfold auxSlotTargetAt at h1 h2; rw [dif_neg hf] at h1 h2; dsimp only at h1 h2
      unfold auxTarget_contUpT at h1 h2; dsimp only at h1 h2
      by_cases hs10 : sl₁.1 = 0 <;> by_cases hs20 : sl₂.1 = 0
      · rw [if_pos hs10] at h1; rw [if_pos hs20] at h2
        by_cases h0 : (treeNodeLev ctx.y m).1 = 0
        · rw [dif_pos h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb
          exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb))) (hs10.trans hs20.symm)
        · rw [dif_neg h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb _
          exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb))) (hs10.trans hs20.symm)
      · exfalso; rw [if_pos hs10] at h1; rw [if_neg hs20] at h2
        by_cases h0 : (treeNodeLev ctx.y m).1 = 0 <;> by_cases hl : (treeNodeLev ctx.y m).1 < ctx.y
        · rw [dif_pos h0] at h1; rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_pos h0] at h1; rw [dif_neg hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_neg h0] at h1; rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
        · rw [dif_neg h0] at h1; rw [dif_neg hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
      · exfalso; rw [if_neg hs10] at h1; rw [if_pos hs20] at h2
        by_cases h0 : (treeNodeLev ctx.y m).1 = 0 <;> by_cases hl : (treeNodeLev ctx.y m).1 < ctx.y
        · rw [dif_pos hl] at h1; rw [dif_pos h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_neg hl] at h1; rw [dif_pos h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_pos hl] at h1; rw [dif_neg h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
        · rw [dif_neg hl] at h1; rw [dif_neg h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
      · rw [if_neg hs10] at h1; rw [if_neg hs20] at h2
        by_cases hl : (treeNodeLev ctx.y m).1 < ctx.y
        · rw [dif_pos hl] at h1 h2; injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb _
          exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb))) (by omega)
        · rw [dif_neg hl] at h1 h2; injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb
          exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb))) (by omega)
    | contLoT p_lo cIdx m =>
      have hAuxEq : ctx.CellAuxAt v (.contLoT p_lo cIdx m) x' = ctx.ContLoAux v p_lo cIdx m x' := by unfold CellAuxAt; rw [if_neg hf]
      have hpc : ∀ ax : ctx.CellAuxAt v (.contLoT p_lo cIdx m) x', ctx.auxPortCount (ctx.cellAuxTypeAt v (.contLoT p_lo cIdx m) x' ax) = 2 := by
        intro ax; unfold cellAuxTypeAt; rw [dif_neg hf]; unfold auxPortCount; simp
      have hs1 : sl₁.1 < 2 := Nat.lt_of_lt_of_eq sl₁.2 (hpc ax₁)
      have hs2 : sl₂.1 < 2 := Nat.lt_of_lt_of_eq sl₂.2 (hpc ax₂)
      unfold auxSlotTargetAt at h1 h2; rw [dif_neg hf] at h1 h2; dsimp only at h1 h2
      unfold auxTarget_contLoT at h1 h2; dsimp only at h1 h2
      by_cases hs10 : sl₁.1 = 0 <;> by_cases hs20 : sl₂.1 = 0
      · rw [if_pos hs10] at h1; rw [if_pos hs20] at h2
        by_cases h0 : (treeNodeLev ctx.h_rc m).1 = 0
        · rw [dif_pos h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb
          exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb))) (hs10.trans hs20.symm)
        · rw [dif_neg h0] at h1 h2; injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb _
          exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb))) (hs10.trans hs20.symm)
      · exfalso; rw [if_pos hs10] at h1; rw [if_neg hs20] at h2
        by_cases h0 : (treeNodeLev ctx.h_rc m).1 = 0 <;> by_cases hl : (treeNodeLev ctx.h_rc m).1 < ctx.h_rc
        · rw [dif_pos h0] at h1; rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_pos h0] at h1; rw [dif_neg hl] at h2; split_ifs at h2 <;> (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
        · rw [dif_neg h0] at h1; rw [dif_pos hl] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
        · rw [dif_neg h0] at h1; rw [dif_neg hl] at h2; split_ifs at h2 <;> (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
      · exfalso; rw [if_neg hs10] at h1; rw [if_pos hs20] at h2
        by_cases h0 : (treeNodeLev ctx.h_rc m).1 = 0 <;> by_cases hl : (treeNodeLev ctx.h_rc m).1 < ctx.h_rc
        · rw [dif_pos hl] at h1; rw [dif_pos h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
        · rw [dif_neg hl] at h1; rw [dif_pos h0] at h2; split_ifs at h1 <;> (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
        · rw [dif_pos hl] at h1; rw [dif_neg h0] at h2; injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with _ hlv; have := congrArg Fin.val hlv; dsimp only at this; omega
        · rw [dif_neg hl] at h1; rw [dif_neg h0] at h2; split_ifs at h1 <;> (injection h1 with ht1; injection h2 with ht2; have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm); injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this)
      · rw [if_neg hs10] at h1; rw [if_neg hs20] at h2
        by_cases hl : (treeNodeLev ctx.h_rc m).1 < ctx.h_rc
        · rw [dif_pos hl] at h1 h2; injection h1 with ht1; injection h2 with ht2
          have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
          injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub; have hst := congrArg (fun z => z.1.2) hsub; injection hst with hb _
          exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU hb))) (by omega)
        · rw [dif_neg hl] at h1 h2
          by_cases hd1 : (cast hAuxEq ax₁).1.2 = true <;> by_cases hd2 : (cast hAuxEq ax₂).1.2 = true
          · rw [dif_pos hd1] at h1; rw [dif_pos hd2] at h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU (hd1.trans hd2.symm)))) (by omega)
          · exfalso; rw [dif_pos hd1] at h1; rw [dif_neg hd2] at h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
          · exfalso; rw [dif_neg hd1] at h1; rw [dif_pos hd2] at h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with hsub; have := congrArg (fun z => z.1.2) hsub; cases this
          · rw [dif_neg hd1] at h1; rw [dif_neg hd2] at h2; injection h1 with ht1; injection h2 with ht2
            have hw := (congrArg Subtype.val ht1).trans (hao.trans (congrArg Subtype.val ht2).symm)
            injection hw with hsub; have hU := congrArg (fun z => z.1.1) hsub
            exact mk_sigma_eq (cast_inj_eq hAuxEq (Subtype.ext (Prod.ext hU ((Bool.eq_false_iff.mpr hd1).trans (Bool.eq_false_iff.mpr hd2).symm)))) (by omega)
    | badTree sl m =>
      have hr := ctx.auxSlotTargetAt_badTree_outer_inj v sl m x' hf h1 h2 hao
      exact mk_sigma_eq hr.1 hr.2

private lemma auxSlotTargetAt_ne_tethW (v : Fin ctx.H) (ls : ctx.LSlot)
    (x' : Fin ctx.μ_out → Bool) (ax : ctx.CellAuxAt v ls x')
    (slot : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax))) (T : ctx.TethInst) :
    ∀ tgt, ctx.auxSlotTargetAt v ls x' ax slot = Sum.inr tgt → tgt.1 ≠ .tethW T := by
  intro tgt0 h0 ht0
  by_cases hf : ctx.isFrozen v = true
  · exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_pos hf]) ax)
  · cases ls with
    | colSlot _ => exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]) ax)
    | zeroAct _ => exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]) ax)
    | inTerm p_lo a =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · unfold auxSlotTargetAt at h0; rw [dif_neg hf] at h0; dsimp only at h0; rw [dif_pos hg] at h0
        injection h0 with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0
      · exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [dif_neg hg]) ax)
    | inRowT p_lo a m =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · unfold auxSlotTargetAt at h0; rw [dif_neg hf] at h0; dsimp only at h0; rw [dif_pos hg] at h0
        unfold auxTarget_inRowT at h0; dsimp only at h0
        split_ifs at h0 <;> (injection h0 with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0)
      · exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
    | outRowT p_lo j m =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · unfold auxSlotTargetAt at h0; rw [dif_neg hf] at h0; dsimp only at h0; rw [dif_pos hg] at h0
        unfold auxTarget_outRowT at h0; dsimp only at h0
        split_ifs at h0 <;> (injection h0 with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0)
      · exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
    | rotVert p_lo rv =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · have hAuxEq : ctx.CellAuxAt v (.rotVert p_lo rv) x' = ctx.RotVertAux rv := by
          unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]
        rcases ctx.auxSlotTargetAt_rotVert_eq_inr v p_lo rv x' hg hAuxEq ax slot h0 with ⟨l, hd, _, hr⟩
        unfold auxTarget_rotVert at hr; dsimp only at hr
        split at hr
        · split_ifs at hr
          injection hr with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0
        · split_ifs at hr <;> (injection hr with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0)
      · exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
    | outTerm p_lo j =>
      by_cases hg : ctx.isGoodAt v p_lo x'
      · have hAuxEq : ctx.CellAuxAt v (.outTerm p_lo j) x' = (Fin ctx.L_slices × Fin ctx.w₀) := by
          unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_pos hg]
        rcases ctx.auxSlotTargetAt_outTerm_eq_inr v p_lo j x' hg hAuxEq ax slot h0 with ⟨_, hw⟩ | ⟨_, ep, _, hu⟩
        · rw [ht0] at hw; cases hw
        · unfold auxTarget_outTerm_used at hu; dsimp only at hu
          split_ifs at hu <;> (injection hu with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0)
      · exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hf]; dsimp only; rw [if_neg hg]) ax)
    | contUpT p_lo cIdx m =>
      unfold auxSlotTargetAt at h0; rw [dif_neg hf] at h0; dsimp only at h0
      unfold auxTarget_contUpT at h0; dsimp only at h0
      split_ifs at h0 <;> (injection h0 with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0)
    | contLoT p_lo cIdx m =>
      unfold auxSlotTargetAt at h0; rw [dif_neg hf] at h0; dsimp only at h0
      unfold auxTarget_contLoT at h0; dsimp only at h0
      split_ifs at h0 <;> (injection h0 with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0)
    | badTree sl m =>
      unfold auxSlotTargetAt at h0; rw [dif_neg hf] at h0; dsimp only at h0
      unfold auxTarget_badTree at h0; dsimp only at h0
      split_ifs at h0 <;> (injection h0 with hs; rw [← congrArg Subtype.val hs] at ht0; cases ht0)

private lemma auxSlotTarget_ne_tethW (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (ax : ctx.CellAux v' x')
    (slot : Fin (ctx.auxPortCount (ctx.cellAuxTypeOf v' x' ax))) (T : ctx.TethInst) :
    ∀ tgt, ctx.auxSlotTarget v' x' ax slot = Sum.inr tgt → tgt.1 ≠ .tethW T := by
  intro tgt h heq
  unfold auxSlotTarget at h; dsimp only at h
  split at h
  · cases h
  · rename_i ao0 hw0 hend0 h0
    injection h with hsub
    exact ctx.auxSlotTargetAt_ne_tethW (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ax slot T
      ⟨ao0, hw0, hend0⟩ h0 ((congrArg Subtype.val hsub).trans heq)

private lemma memAct_aux_disjoint (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (ma : ctx.MemActAtt v' x') (ap : ctx.AuxPortAtt v' x')
    (ao : ctx.AtomWire)
    (h1 : ctx.attOuterTarget v' x' (Sum.inl ma) = some ao)
    (h2 : ctx.attOuterTarget v' x' (Sum.inr (Sum.inr ap)) = some ao) : False := by
  set mem := (Fintype.equivFin (ctx.CellMember v' x')).symm ma.1.1
  have hcell : ctx.cellOfIn mem.1.1 mem.1.2 = (v', x') := mem.2.2
  have hv' : (ctx.posEquiv.symm v').1 = mem.1.1 := by
    have h1 := (ctx.cellOfIn_origin_and_blk mem.1.1 mem.1.2).1
    rw [hcell] at h1
    have h2 : ctx.originPos v' = (ctx.posEquiv.symm v').1 := by
      have he : ctx.encPos (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 = v' := ctx.posEquiv.apply_symm_apply v'
      conv_lhs => rw [← he]
      exact ctx.originPos_encPos _ _
    exact h2.symm.trans h1
  have hnf : ¬(ctx.isFrozen (ctx.posEquiv.symm v').1 = true) := by rw [hv', mem.2.1]; decide
  have hls_cases : ∀ ls : ctx.LSlot, (ctx.posEquiv.symm v').2 = ls →
      (∃ sl, ls = .colSlot sl) ∨ (∃ za, ls = .zeroAct za) ∨ (∃ p_lo a, ls = .inTerm p_lo a) := by
    intro ls hls
    have hpos : ctx.encPos mem.1.1 ls = (ctx.cellOfIn mem.1.1 mem.1.2).1 := by
      rw [hcell, ← hv', ← hls]; exact ctx.posEquiv.apply_symm_apply v'
    unfold cellOfIn at hpos; dsimp only at hpos
    rw [if_neg (by rw [mem.2.1]; decide)] at hpos
    split_ifs at hpos with hz hgood
    · right; left; exact ⟨_, (Prod.mk.inj (ctx.posEquiv.injective hpos)).2⟩
    · right; right; exact ⟨_, _, (Prod.mk.inj (ctx.posEquiv.injective hpos)).2⟩
    · left; exact ⟨_, (Prod.mk.inj (ctx.posEquiv.injective hpos)).2⟩
  rcases hls_cases (ctx.posEquiv.symm v').2 rfl with ⟨sl, hls⟩ | ⟨za, hls⟩ | ⟨p_lo, a, hls⟩
  · have ax := (Fintype.equivFin (ctx.CellAux v' x')).symm ap.1
    exact Fin.elim0 (cast (by unfold CellAux CellAuxAt; rw [hls, if_neg hnf]) ax)
  · have ax := (Fintype.equivFin (ctx.CellAux v' x')).symm ap.1
    exact Fin.elim0 (cast (by unfold CellAux CellAuxAt; rw [hls, if_neg hnf]) ax)
  · rcases ap with ⟨aIdx, slIdx⟩
    unfold attOuterTarget at h1 h2; dsimp only at h1 h2
    split at h2
    · cases h2
    · rename_i tgt ht
      unfold auxSlotTarget at ht; dsimp only at ht
      split at ht
      · cases ht
      · rename_i ao0 hw0 hend0 h0
        injection ht with hsub
        let tgt0 : { a0 : ctx.AtomWire // ctx.atomWWidth a0 = ctx.u ∧ (ctx.atomWSrc a0 = (ctx.encPos (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2, x') ∨ ctx.atomWDst a0 = (ctx.encPos (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2, x')) } := ⟨ao0, hw0, hend0⟩
        have ht0 : ao = tgt0.1 := (Option.some.inj h2).symm.trans (congrArg Subtype.val hsub).symm
        let v := (ctx.posEquiv.symm v').1
        have hstep : ∀ (ls : ctx.LSlot) (hl : ls = .inTerm p_lo a)
            (ax : ctx.CellAuxAt v ls x') (sl : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)))
            (tgt' : { a0 : ctx.AtomWire // ctx.atomWWidth a0 = ctx.u ∧ (ctx.atomWSrc a0 = (ctx.encPos v ls, x') ∨ ctx.atomWDst a0 = (ctx.encPos v ls, x')) }),
            ctx.auxSlotTargetAt v ls x' ax sl = Sum.inr tgt' →
            ∃ (hg : ctx.isGoodAt v p_lo x') (l : Fin ctx.L_slices) (lane : Fin ctx.w₀),
              ctx.inSlotEndpt ⟨(v, p_lo, x'), hg⟩ a l lane = none ∧
              tgt'.1 = .inRowRootW ⟨(v, p_lo, x'), hg⟩ a l lane := by
          rintro _ rfl ax sl tgt' hAt
          by_cases hg : ctx.isGoodAt v p_lo x'
          · have hAuxEq : ctx.CellAuxAt v (.inTerm p_lo a) x' = ctx.InTermAux ⟨(v, p_lo, x'), hg⟩ a := by
              unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [dif_pos hg]
            unfold auxSlotTargetAt at hAt; rw [dif_neg hnf] at hAt; dsimp only at hAt; rw [dif_pos hg] at hAt
            injection hAt with hs
            exact ⟨hg, (cast hAuxEq ax).1.1, (cast hAuxEq ax).1.2, (cast hAuxEq ax).2, (congrArg Subtype.val hs).symm⟩
          · exact Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [dif_neg hg]) ax)
        rcases hstep _ hls _ slIdx tgt0 h0 with ⟨hg, l, lane, hnone, hwt⟩
        rw [← ht0, ← Option.some.inj h1] at hwt
        unfold memActTarget at hwt; dsimp only at hwt
        let U : ctx.ActUnit := ⟨(ma.1.2.1, if ma.1.2.2.1 then xorVec ((Fintype.equivFin (ctx.CellMember v' x')).symm ma.1.1).1.2 (ctx.shift ma.1.2.1) else ((Fintype.equivFin (ctx.CellMember v' x')).symm ma.1.1).1.2, ma.1.2.2.2),
          ma.2.1, by have h2 := ma.2.2.2; dsimp only [edgeWidthAt, cellInList] at h2; split_ifs at h2 ⊢ <;> exact h2⟩
        by_cases hbad : ctx.uIsBad U ma.1.2.2.1 = false
        · rw [dif_pos hbad] at hwt; dsimp only at hwt
          injection hwt with hgb ha hl hlane
          set gb₁ := ctx.uGoodBase U ma.1.2.2.1 hbad
          set a₁ := ctx.termOf (ctx.uPos U ma.1.2.2.1) (ctx.uBlk U ma.1.2.2.1)
          set j₁ := ctx.unitOutTerm (ctx.uPos U ma.1.2.2.1) (ctx.uBlk U ma.1.2.2.1) (ctx.uActIdx U ma.1.2.2.1) U.1.2.2.1
          set sl₁ := ctx.slotOfEndpt gb₁ a₁ j₁ (ctx.uGoodEndpt U ma.1.2.2.1 hbad)
          have hsome : ctx.inSlotEndpt gb₁ a₁ sl₁.1.1 sl₁.1.2 ≠ none := by
            unfold inSlotEndpt
            have hj_eq : ctx.bvnPerm gb₁.1.1 (ctx.pFullOf gb₁.1.1 gb₁.1.2.2 gb₁.1.2.1.1) sl₁.1.1 a₁ = j₁ := sl₁.2
            have hgen : ∀ (j' : Fin ctx.Y) (hj' : j' = j₁) (hp : ctx.bvnPerm gb₁.1.1 (ctx.pFullOf gb₁.1.1 gb₁.1.2.2 gb₁.1.2.1.1) sl₁.1.1 a₁ = j'),
                ctx.endptOfSlot gb₁ a₁ j' ⟨(sl₁.1.1, sl₁.1.2), hp⟩ ≠ none := by
              rintro _ rfl hp
              have hsl' : (⟨(sl₁.1.1, sl₁.1.2), hp⟩ : ctx.GoodSlot gb₁ a₁ j₁) = sl₁ := Subtype.ext rfl
              rw [hsl', ctx.endptOfSlot_slotOfEndpt]; simp
            exact hgen _ hj_eq rfl
          have heq_opt : ∀ {gb₂ : ctx.GoodBase} {a₂ : Fin ctx.Y} {l₂ : Fin ctx.L_slices} {lane₂ : Fin ctx.w₀},
              gb₁ = gb₂ → a₁ = a₂ → sl₁.1.1 = l₂ → sl₁.1.2 = lane₂ →
              ctx.inSlotEndpt gb₂ a₂ l₂ lane₂ = none → False := by
            rintro _ _ _ _ rfl rfl rfl rfl h; exact hsome h
          exact heq_opt hgb ha hl hlane hnone
        · rw [dif_neg hbad] at hwt; dsimp only at hwt; cases hwt

private lemma attOuterTarget_inj (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) {att₁ att₂ : ctx.CellAtt v' x'} {ao : ctx.AtomWire}
    (h1 : ctx.attOuterTarget v' x' att₁ = some ao)
    (h2 : ctx.attOuterTarget v' x' att₂ = some ao) : att₁ = att₂ := by
  cases att₁ with
  | inl ma₁ =>
    cases att₂ with
    | inl ma₂ =>
      unfold attOuterTarget at h1 h2; dsimp only at h1 h2
      exact congrArg Sum.inl (ctx.memActTarget_inj v' x' ((Option.some.inj h1).trans (Option.some.inj h2).symm))
    | inr r₂ =>
      cases r₂ with
      | inl mt₂ =>
        exfalso; unfold attOuterTarget at h1 h2; dsimp only at h1 h2
        have hw := (Option.some.inj h1).trans (Option.some.inj h2).symm
        unfold memActTarget memTethTarget at hw; dsimp only at hw
        by_cases hb : ctx.uIsBad ⟨(ma₁.1.2.1, if ma₁.1.2.2.1 then xorVec ((Fintype.equivFin (ctx.CellMember v' x')).symm ma₁.1.1).1.2 (ctx.shift ma₁.1.2.1) else ((Fintype.equivFin (ctx.CellMember v' x')).symm ma₁.1.1).1.2, ma₁.1.2.2.2), ma₁.2.1, by cases h : ma₁.1.2.2.1 <;> (have := ma₁.2.2.2; dsimp only [edgeWidthAt, cellInList] at this; rw [h] at this; exact this)⟩ ma₁.1.2.2.1 = false
        · rw [dif_pos hb] at hw; cases hw
        · rw [dif_neg hb] at hw; cases hw
      | inr ap₂ => exact False.elim (ctx.memAct_aux_disjoint v' x' ma₁ ap₂ ao h1 h2)
  | inr r₁ =>
    cases r₁ with
    | inl mt₁ =>
      cases att₂ with
      | inl ma₂ =>
        exfalso; unfold attOuterTarget at h1 h2; dsimp only at h1 h2
        have hw := (Option.some.inj h2).trans (Option.some.inj h1).symm
        unfold memActTarget memTethTarget at hw; dsimp only at hw
        by_cases hb : ctx.uIsBad ⟨(ma₂.1.2.1, if ma₂.1.2.2.1 then xorVec ((Fintype.equivFin (ctx.CellMember v' x')).symm ma₂.1.1).1.2 (ctx.shift ma₂.1.2.1) else ((Fintype.equivFin (ctx.CellMember v' x')).symm ma₂.1.1).1.2, ma₂.1.2.2.2), ma₂.2.1, by cases h : ma₂.1.2.2.1 <;> (have := ma₂.2.2.2; dsimp only [edgeWidthAt, cellInList] at this; rw [h] at this; exact this)⟩ ma₂.1.2.2.1 = false
        · rw [dif_pos hb] at hw; cases hw
        · rw [dif_neg hb] at hw; cases hw
      | inr r₂ =>
        cases r₂ with
        | inl mt₂ =>
          unfold attOuterTarget at h1 h2; dsimp only at h1 h2
          exact congrArg (fun z => Sum.inr (Sum.inl z))
            (ctx.memTethTarget_inj v' x' ((Option.some.inj h1).trans (Option.some.inj h2).symm))
        | inr ap₂ =>
          exfalso; rcases ap₂ with ⟨a₂, sl₂⟩
          unfold attOuterTarget at h1 h2; dsimp only at h1 h2
          cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a₂) sl₂ with
          | inl _ => rw [ht] at h2; cases h2
          | inr tgt =>
            rw [ht] at h2
            exact ctx.auxSlotTarget_ne_tethW v' x' _ sl₂ _ tgt ht ((Option.some.inj h2).trans (Option.some.inj h1).symm)
    | inr ap₁ =>
      cases att₂ with
      | inl ma₂ => exact False.elim (ctx.memAct_aux_disjoint v' x' ma₂ ap₁ ao h2 h1)
      | inr r₂ =>
        cases r₂ with
        | inl mt₂ =>
          exfalso; rcases ap₁ with ⟨a₁, sl₁⟩
          unfold attOuterTarget at h1 h2; dsimp only at h1 h2
          cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a₁) sl₁ with
          | inl _ => rw [ht] at h1; cases h1
          | inr tgt =>
            rw [ht] at h1
            exact ctx.auxSlotTarget_ne_tethW v' x' _ sl₁ _ tgt ht ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        | inr ap₂ =>
          rcases ap₁ with ⟨a₁, sl₁⟩; rcases ap₂ with ⟨a₂, sl₂⟩
          unfold attOuterTarget at h1 h2; dsimp only at h1 h2
          cases ht₁ : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a₁) sl₁ with
          | inl _ => rw [ht₁] at h1; cases h1
          | inr tgt₁ =>
            cases ht₂ : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a₂) sl₂ with
            | inl _ => rw [ht₂] at h2; cases h2
            | inr tgt₂ =>
              rw [ht₁] at h1; rw [ht₂] at h2
              have hao_eq : tgt₁.1 = tgt₂.1 := (Option.some.inj h1).trans (Option.some.inj h2).symm
              unfold auxSlotTarget at ht₁ ht₂; dsimp only at ht₁ ht₂
              split at ht₁
              · cases ht₁
              · rename_i ao1 hw1 hend1 ha₁
                split at ht₂
                · cases ht₂
                · rename_i ao2 hw2 hend2 ha₂
                  injection ht₁ with hs1; injection ht₂ with hs2
                  have ht_eq : ao1 = ao2 := (congrArg Subtype.val hs1).trans (hao_eq.trans (congrArg Subtype.val hs2).symm)
                  have hsig := ctx.auxSlotTargetAt_outer_inj (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ha₁ ha₂ ht_eq
                  have ha_eq : a₁ = a₂ := (Fintype.equivFin (ctx.CellAux v' x')).symm.injective (congrArg Sigma.fst hsig)
                  have hsl_eq : sl₁.1 = sl₂.1 :=
                    congrArg (fun z : Σ ax : ctx.CellAux v' x', Fin (ctx.auxPortCount (ctx.cellAuxTypeOf v' x' ax)) => z.2.1) hsig
                  subst ha_eq
                  exact congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a₁ z))) (Fin.ext hsl_eq)

private lemma outer_atom_fanout_le_two (ao : Fin ctx.numAtomOuter) :
    (Finset.univ.filter fun c : Σ (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool),
        Fin (ctx.cellNumAtt v' x') =>
      ctx.cellAtt c.1 c.2.1 c.2.2 5 = 1 ∧ ctx.cellAtt c.1 c.2.1 c.2.2 6 = ao.1).card ≤ 2 := by
  set a := ctx.atomEquiv.symm ao
  set S := Finset.univ.filter fun c : Σ (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool),
      Fin (ctx.cellNumAtt v' x') =>
    ctx.cellAtt c.1 c.2.1 c.2.2 5 = 1 ∧ ctx.cellAtt c.1 c.2.1 c.2.2 6 = ao.1
  have hinj : Set.InjOn (fun c : Σ (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool),
      Fin (ctx.cellNumAtt v' x') => decide ((c.1, c.2.1) = ctx.atomWSrc a)) S := by
    intro c₁ hc₁ c₂ hc₂ hdec
    dsimp only at hdec
    have ht₁ := (ctx.attOuterTarget_iff c₁.1 c₁.2.1 c₁.2.2 ao).mp (Finset.mem_filter.mp hc₁).2
    have ht₂ := (ctx.attOuterTarget_iff c₂.1 c₂.2.1 c₂.2.2 ao).mp (Finset.mem_filter.mp hc₂).2
    have he₁ := ctx.attOuterTarget_endpoints c₁.1 c₁.2.1 _ a ht₁
    have he₂ := ctx.attOuterTarget_endpoints c₂.1 c₂.2.1 _ a ht₂
    have hvx : (c₁.1, c₁.2.1) = (c₂.1, c₂.2.1) := by
      by_cases h1 : (c₁.1, c₁.2.1) = ctx.atomWSrc a
      · rw [decide_eq_true h1] at hdec
        exact h1.trans (of_decide_eq_true hdec.symm).symm
      · rw [decide_eq_false h1] at hdec
        have h2 : (c₂.1, c₂.2.1) ≠ ctx.atomWSrc a := of_decide_eq_false hdec.symm
        have hd1 : ctx.atomWDst a = (c₁.1, c₁.2.1) := he₁.resolve_left (Ne.symm h1)
        have hd2 : ctx.atomWDst a = (c₂.1, c₂.2.1) := he₂.resolve_left (Ne.symm h2)
        exact hd1.symm.trans hd2
    rcases c₁ with ⟨v₁, x₁, j₁⟩; rcases c₂ with ⟨v₂, x₂, j₂⟩
    dsimp only at hvx ht₁ ht₂
    have hv : v₁ = v₂ := congrArg Prod.fst hvx; have hx : x₁ = x₂ := congrArg Prod.snd hvx
    subst hv; subst hx
    have hj : j₁ = j₂ := (Fintype.equivFin (ctx.CellAtt v₁ x₁)).symm.injective (ctx.attOuterTarget_inj v₁ x₁ ht₁ ht₂)
    subst hj; rfl
  calc S.card = (S.image (fun c => decide ((c.1, c.2.1) = ctx.atomWSrc a))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by decide

private lemma auxSlotTargetAt_mk_att (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool)
    (ax : ctx.CellAuxAt v ls x')
    (sl : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)))
    {ao : ctx.AtomWire}
    (h : ∃ tgt, ctx.auxSlotTargetAt v ls x' ax sl = Sum.inr tgt ∧ tgt.1 = ao) :
    ∃ att : ctx.CellAtt (ctx.encPos v ls) x', ctx.attOuterTarget (ctx.encPos v ls) x' att = some ao := by
  set vp := ctx.encPos v ls
  have hps : ctx.posEquiv.symm vp = (v, ls) := ctx.posEquiv.symm_apply_apply (v, ls)
  have hgen2 : ∀ (q : Fin ctx.H × ctx.LSlot), q = (v, ls) →
      ∃ (ax'' : ctx.CellAuxAt q.1 q.2 x')
        (sl'' : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt q.1 q.2 x' ax'')))
        (tgt'' : { a0 : ctx.AtomWire // ctx.atomWWidth a0 = ctx.u ∧ (ctx.atomWSrc a0 = (ctx.encPos q.1 q.2, x') ∨ ctx.atomWDst a0 = (ctx.encPos q.1 q.2, x')) }),
        ctx.auxSlotTargetAt q.1 q.2 x' ax'' sl'' = Sum.inr tgt'' ∧ tgt''.1 = ao := by
    rintro _ rfl; rcases h with ⟨tgt, hAt, hao⟩; exact ⟨ax, sl, tgt, hAt, hao⟩
  rcases hgen2 (ctx.posEquiv.symm vp) hps with ⟨ax'', sl'', tgt'', hAt'', hao''⟩
  let a : Fin (ctx.cellNumAux vp x') := Fintype.equivFin (ctx.CellAux vp x') ax''
  have hax_eq : (Fintype.equivFin (ctx.CellAux vp x')).symm a = ax'' := Equiv.symm_apply_apply _ _
  let slF : Fin (ctx.auxPortCount (ctx.cellAuxType vp x' a)) :=
    ⟨sl''.1, by dsimp only [cellAuxType]; rw [hax_eq]; exact sl''.2⟩
  refine ⟨Sum.inr (Sum.inr ⟨a, slF⟩), ?_⟩
  have hst : ∃ tgt, ctx.auxSlotTarget vp x' ((Fintype.equivFin (ctx.CellAux vp x')).symm a) slF = Sum.inr tgt ∧ tgt.1 = ao := by
    have hstep : ∀ (ax0 : ctx.CellAux vp x') (hax0 : ax0 = ax'')
        (sl0 : Fin (ctx.auxPortCount (ctx.cellAuxTypeOf vp x' ax0))) (hsl0 : sl0.1 = sl''.1),
        ∃ tgt, ctx.auxSlotTarget vp x' ax0 sl0 = Sum.inr tgt ∧ tgt.1 = ao := by
      rintro _ rfl sl0 hsl0
      have : sl0 = sl'' := Fin.ext hsl0; subst this
      rcases tgt'' with ⟨ao0, hw0, hend0⟩
      unfold auxSlotTarget; dsimp only; rw [hAt'']; exact ⟨_, rfl, hao''⟩
    exact hstep ((Fintype.equivFin (ctx.CellAux vp x')).symm a) hax_eq slF rfl
  rcases hst with ⟨tgt, hst, ht_eq⟩
  unfold attOuterTarget; dsimp only; rw [hst]; exact congrArg some ht_eq

private lemma memAct_mk_att (U : ctx.ActUnit) (isDst : Bool) :
    let v' := (ctx.cellOfIn (ctx.uPos U isDst) (ctx.uBlk U isDst)).1
    let x' := (ctx.cellOfIn (ctx.uPos U isDst) (ctx.uBlk U isDst)).2
    ∃ (ma : ctx.MemActAtt v' x'),
      (∀ (hb : ctx.uIsBad U isDst = false),
        let gb := ctx.uGoodBase U isDst hb
        let a := ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst)
        let j := ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1
        let sl := ctx.slotOfEndpt gb a j (ctx.uGoodEndpt U isDst hb)
        ctx.attOuterTarget v' x' (Sum.inl ma) = some (.inRowRootW gb a sl.1.1 sl.1.2)) ∧
      (∀ (_hbt : ctx.uIsBad U isDst = true) (hval : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.badRoot isDst : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true),
        ctx.attOuterTarget v' x' (Sum.inl ma) = some (.unitW ⟨(U, .badRoot isDst), hval⟩)) := by
  intro v' x'
  let mem : ctx.CellMember v' x' := ⟨(ctx.uPos U isDst, ctx.uBlk U isDst), ctx.uPos_not_frozen U isDst, rfl⟩
  let q : Fin (ctx.cellNumIn v' x') := Fintype.equivFin (ctx.CellMember v' x') mem
  have hmem : (Fintype.equivFin (ctx.CellMember v' x')).symm q = mem := Equiv.symm_apply_apply _ _
  have hq : ctx.cellInList v' x' q = (ctx.uPos U isDst, ctx.uBlk U isDst) := by dsimp only [cellInList]; rw [hmem]
  have hch : U.1.2.2.1 < ctx.edgeWidthAt U.1.1 isDst (ctx.cellInList v' x' q).2 / ctx.u := by
    rw [hq]; cases isDst
    · exact U.2.2
    · simp only [edgeWidthAt, uBlk, ↓reduceIte, xorVec_invol]; exact U.2.2
  have hend : if isDst then ctx.dst U.1.1 = (ctx.cellInList v' x' q).1 else ctx.src U.1.1 = (ctx.cellInList v' x' q).1 := by
    rw [hq]; cases isDst <;> rfl
  let ma : ctx.MemActAtt v' x' := ⟨(q, U.1.1, isDst, U.1.2.2), U.2.1, hend, hch⟩
  let U' : ctx.ActUnit := ⟨(U.1.1, if isDst then xorVec ((Fintype.equivFin (ctx.CellMember v' x')).symm q).1.2 (ctx.shift U.1.1)
      else ((Fintype.equivFin (ctx.CellMember v' x')).symm q).1.2, U.1.2.2), U.2.1,
      by cases isDst <;> exact hch⟩
  have hUeq : U' = U := by
    apply Subtype.ext; refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (if isDst then xorVec (ctx.cellInList v' x' q).2 (ctx.shift U.1.1) else (ctx.cellInList v' x' q).2) = U.1.2.1
    rw [hq]; dsimp only [uBlk]; cases isDst
    · rfl
    · exact xorVec_invol _ _
  refine ⟨ma, ?_, ?_⟩
  · intro hb
    unfold attOuterTarget memActTarget; dsimp only [ma]
    have hstep : ∀ (U0 : ctx.ActUnit) (hU : U0 = U),
        (if hb' : ctx.uIsBad U0 isDst = false then
          some (AtomWireRaw.inRowRootW (ctx.uGoodBase U0 isDst hb')
            (ctx.termOf (ctx.uPos U0 isDst) (ctx.uBlk U0 isDst))
            (ctx.slotOfEndpt _ _ _ (ctx.uGoodEndpt U0 isDst hb')).1.1
            (ctx.slotOfEndpt _ _ _ (ctx.uGoodEndpt U0 isDst hb')).1.2 : ctx.AtomWire)
         else some (AtomWireRaw.unitW ⟨(U0, .badRoot isDst), by cases isDst <;> exact Bool.eq_true_of_not_eq_false hb'⟩)) =
        some (AtomWireRaw.inRowRootW (ctx.uGoodBase U isDst hb)
          (ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst))
          (ctx.slotOfEndpt _ _ _ (ctx.uGoodEndpt U isDst hb)).1.1
          (ctx.slotOfEndpt _ _ _ (ctx.uGoodEndpt U isDst hb)).1.2) := by
      rintro _ rfl; rw [dif_pos hb]
    have hsp := hstep U' hUeq
    have hUbad : ctx.uIsBad U' isDst = false := by rw [hUeq]; exact hb
    rw [dif_pos hUbad] at hsp ⊢; exact hsp
  · intro hbt hval
    unfold attOuterTarget memActTarget; dsimp only [ma]
    have hbF : ¬(ctx.uIsBad U' isDst = false) := by rw [hUeq, hbt]; decide
    rw [dif_neg hbF]; dsimp only
    exact congrArg (fun d : ctx.UnitWireData => some (AtomWireRaw.unitW d : ctx.AtomWire)) (Subtype.ext (Prod.ext hUeq rfl))

private lemma atom_unitW_endpoint_has_att (U : ctx.ActUnit)
    (st : UnitStep ctx.h_bad ctx.h_rc ctx.y)
    (hval : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true)
    (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool)
    (hend : ctx.atomWSrc (.unitW ⟨(U, st), hval⟩) = (v', x') ∨ ctx.atomWDst (.unitW ⟨(U, st), hval⟩) = (v', x')) :
    ∃ att : ctx.CellAtt v' x', ctx.attOuterTarget v' x' att = some (.unitW ⟨(U, st), hval⟩) := by
  have mk_bad : ∀ (isDst : Bool) (hbt : ctx.uIsBad U isDst = true) (m : Fin (treeNumNodes ctx.h_bad))
      (hm : treeNodeAt ctx.h_bad (ctx.uBadLeaf U isDst) (treeNodeLev ctx.h_bad m) = m)
      (slotVal : Fin 2)
      (htgt : ∃ t, ctx.auxTarget_badTree (ctx.uPos U isDst) (ctx.uColSlot U isDst) m (ctx.uXOut U isDst)
        ⟨(U, isDst), hbt, rfl, rfl, rfl, hm⟩ slotVal.1 = Sum.inr t ∧ t.1 = .unitW ⟨(U, st), hval⟩),
      ∃ att : ctx.CellAtt (ctx.encPos (ctx.uPos U isDst) (.badTree (ctx.uColSlot U isDst) m)) (ctx.uXOut U isDst),
        ctx.attOuterTarget _ _ att = some (.unitW ⟨(U, st), hval⟩) := by
    intro isDst hbt m hm slotVal htgt
    have hnf : ¬(ctx.isFrozen (ctx.uPos U isDst) = true) := by rw [ctx.uPos_not_frozen U isDst]; decide
    have hAuxEq : ctx.CellAuxAt (ctx.uPos U isDst) (.badTree (ctx.uColSlot U isDst) m) (ctx.uXOut U isDst) =
        ctx.BadTreeAux (ctx.uPos U isDst) (ctx.uColSlot U isDst) m (ctx.uXOut U isDst) := by
      unfold CellAuxAt; rw [if_neg hnf]
    let ax : ctx.CellAuxAt _ (.badTree (ctx.uColSlot U isDst) m) _ := cast hAuxEq.symm ⟨(U, isDst), hbt, rfl, rfl, rfl, hm⟩
    have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.badTree (ctx.uColSlot U isDst) m) _ ax) = 2 := by
      unfold cellAuxTypeAt; rw [dif_neg hnf]; unfold auxPortCount; simp
    refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨slotVal.1, by rw [hpc]; exact slotVal.2⟩ ?_
    unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only
    have hgen : ∀ (x : ctx.BadTreeAux (ctx.uPos U isDst) (ctx.uColSlot U isDst) m (ctx.uXOut U isDst)),
        x = ⟨(U, isDst), hbt, rfl, rfl, rfl, hm⟩ →
        ∃ t, ctx.auxTarget_badTree (ctx.uPos U isDst) (ctx.uColSlot U isDst) m (ctx.uXOut U isDst) x slotVal.1 = Sum.inr t ∧
          t.1 = .unitW ⟨(U, st), hval⟩ := by rintro _ rfl; exact htgt
    exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
  have mk_lo : ∀ (isDst : Bool) (hg : ctx.uIsBad U isDst = false) (hopp : ctx.uIsBad U (!isDst) = true)
      (m : Fin (treeNumNodes ctx.h_rc))
      (hm : treeNodeAt ctx.h_rc ⟨ctx.uRelCode U isDst, lt_of_lt_of_le (ctx.uRelCode_spec U isDst).1 ctx.Krc_le_pow_hRc⟩
        (treeNodeLev ctx.h_rc m) = m)
      (slotVal : Fin 2)
      (cIdx : Fin ctx.Y) (hc : cIdx.1 = ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst))
      (htgt : ∃ t, ctx.auxTarget_contLoT (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst)
        ⟨(U, isDst), hg, hopp, rfl, rfl, rfl, hc.symm, hm⟩ slotVal.1 = Sum.inr t ∧ t.1 = .unitW ⟨(U, st), hval⟩),
      ∃ att : ctx.CellAtt (ctx.encPos (ctx.uPos U isDst) (.contLoT (ctx.uPLo U isDst) cIdx m)) (ctx.uXOut U isDst),
        ctx.attOuterTarget _ _ att = some (.unitW ⟨(U, st), hval⟩) := by
    intro isDst hg hopp m hm slotVal cIdx hc htgt
    have hnf : ¬(ctx.isFrozen (ctx.uPos U isDst) = true) := by rw [ctx.uPos_not_frozen U isDst]; decide
    have hAuxEq : ctx.CellAuxAt (ctx.uPos U isDst) (.contLoT (ctx.uPLo U isDst) cIdx m) (ctx.uXOut U isDst) =
        ctx.ContLoAux (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) := by
      unfold CellAuxAt; rw [if_neg hnf]
    let ax : ctx.CellAuxAt _ (.contLoT (ctx.uPLo U isDst) cIdx m) _ :=
      cast hAuxEq.symm ⟨(U, isDst), hg, hopp, rfl, rfl, rfl, hc.symm, hm⟩
    have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.contLoT (ctx.uPLo U isDst) cIdx m) _ ax) = 2 := by
      unfold cellAuxTypeAt; rw [dif_neg hnf]; unfold auxPortCount; simp
    refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨slotVal.1, by rw [hpc]; exact slotVal.2⟩ ?_
    unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only
    have hgen : ∀ (x : ctx.ContLoAux (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst)),
        x = ⟨(U, isDst), hg, hopp, rfl, rfl, rfl, hc.symm, hm⟩ →
        ∃ t, ctx.auxTarget_contLoT (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) x slotVal.1 = Sum.inr t ∧
          t.1 = .unitW ⟨(U, st), hval⟩ := by rintro _ rfl; exact htgt
    exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
  have mk_up : ∀ (isDst : Bool) (hg : ctx.uIsBad U isDst = false) (hopp : ctx.uIsBad U (!isDst) = true)
      (m : Fin (treeNumNodes ctx.y))
      (hm : treeNodeAt ctx.y ⟨ctx.uOutSlotOff U, lt_trans (ctx.uOutTerm_good_spec U isDst hg).1 (ctx.qOfEdge_lt_Y U.1.1 U.2.1)⟩
        (treeNodeLev ctx.y m) = m)
      (slotVal : Fin 2)
      (cIdx : Fin ctx.Y) (hc : cIdx.1 = ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst))
      (htgt : ∃ t, ctx.auxTarget_contUpT (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst)
        ⟨(U, isDst), ⟨hg, hopp, rfl, rfl, rfl, hc.symm, hm⟩⟩ slotVal.1 = Sum.inr t ∧ t.1 = .unitW ⟨(U, st), hval⟩),
      ∃ att : ctx.CellAtt (ctx.encPos (ctx.uPos U isDst) (.contUpT (ctx.uPLo U isDst) cIdx m)) (ctx.uXOut U isDst),
        ctx.attOuterTarget _ _ att = some (.unitW ⟨(U, st), hval⟩) := by
    intro isDst hg hopp m hm slotVal cIdx hc htgt
    have hnf : ¬(ctx.isFrozen (ctx.uPos U isDst) = true) := by rw [ctx.uPos_not_frozen U isDst]; decide
    have hAuxEq : ctx.CellAuxAt (ctx.uPos U isDst) (.contUpT (ctx.uPLo U isDst) cIdx m) (ctx.uXOut U isDst) =
        ctx.ContUpAux (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) := by
      unfold CellAuxAt; rw [if_neg hnf]
    let ax : ctx.CellAuxAt _ (.contUpT (ctx.uPLo U isDst) cIdx m) _ :=
      cast hAuxEq.symm ⟨(U, isDst), ⟨hg, hopp, rfl, rfl, rfl, hc.symm, hm⟩⟩
    have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.contUpT (ctx.uPLo U isDst) cIdx m) _ ax) = 2 := by
      unfold cellAuxTypeAt; rw [dif_neg hnf]; unfold auxPortCount; simp
    refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨slotVal.1, by rw [hpc]; exact slotVal.2⟩ ?_
    unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only
    have hgen : ∀ (x : ctx.ContUpAux (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst)),
        x = ⟨(U, isDst), ⟨hg, hopp, rfl, rfl, rfl, hc.symm, hm⟩⟩ →
        ∃ t, ctx.auxTarget_contUpT (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) x slotVal.1 = Sum.inr t ∧
          t.1 = .unitW ⟨(U, st), hval⟩ := by rintro _ rfl; exact htgt
    exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
  have mk_outTerm : ∀ (isDst : Bool) (hg : ctx.uIsBad U isDst = false)
      (hst : (ctx.uIsBad U (!isDst) = false ∧ st = .ggCross) ∨ (ctx.uIsBad U (!isDst) = true ∧ st = .contUpAtt isDst)),
      let j := ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1
      ∃ att : ctx.CellAtt (ctx.encPos (ctx.uPos U isDst) (.outTerm (ctx.uPLo U isDst) j)) (ctx.uXOut U isDst),
        ctx.attOuterTarget _ _ att = some (.unitW ⟨(U, st), hval⟩) := by
    intro isDst hg hst j
    have hnf : ¬(ctx.isFrozen (ctx.uPos U isDst) = true) := by rw [ctx.uPos_not_frozen U isDst]; decide
    have hgb2 : ctx.isGoodAt (ctx.uPos U isDst) (ctx.uPLo U isDst) (ctx.uXOut U isDst) := (ctx.uGoodBase U isDst hg).2
    let gb : ctx.GoodBase := ⟨(ctx.uPos U isDst, ctx.uPLo U isDst, ctx.uXOut U isDst), hgb2⟩
    let a := ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst)
    let sl := ctx.slotOfEndpt gb a j (ctx.uGoodEndpt U isDst hg)
    have hAuxEq : ctx.CellAuxAt (ctx.uPos U isDst) (.outTerm (ctx.uPLo U isDst) j) (ctx.uXOut U isDst) =
        (Fin ctx.L_slices × Fin ctx.w₀) := by
      unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hgb2]
    rcases ctx.outSlotEndpt_of_uGoodEndpt U isDst hg with ⟨ep0, hep0, hui0⟩
    let ep : ctx.GoodEndpt gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j := ep0
    have hep' : ctx.outSlotEndpt gb j sl.1.1 sl.1.2 = some ep := hep0
    have hui' : ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep = (U, isDst) := hui0
    let ax : ctx.CellAuxAt _ (.outTerm (ctx.uPLo U isDst) j) _ := cast hAuxEq.symm sl.1
    have hcc : cast hAuxEq ax = sl.1 := cast_symm_cancel hAuxEq sl.1
    have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.outTerm (ctx.uPLo U isDst) j) _ ax) = 2 := by
      unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hgb2]
      have hgen : ∀ s : Fin ctx.L_slices × Fin ctx.w₀, s = sl.1 →
          ctx.auxPortCount (Option.elim (ctx.outSlotEndpt gb j s.1 s.2) ⟨0, by dsimp only [numAuxTypes]; omega⟩
            (fun _ => ⟨2, by dsimp only [numAuxTypes]; omega⟩)) = 2 := by
        rintro _ rfl; rw [hep']; simp only [Option.elim_some]
        unfold auxPortCount; rw [dif_pos (by dsimp only; omega)]; simp
      exact hgen _ hcc
    refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨1, by rw [hpc]; omega⟩ ?_
    unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hgb2, dif_neg (by dsimp only; omega)]
    have hstep : ∀ (s : Fin ctx.L_slices × Fin ctx.w₀) (hs : s = sl.1),
        ∃ t, (match ho0 : ctx.outSlotEndpt gb j s.1 s.2 with
              | none => False.elim (by
                  have htp : ctx.cellAuxTypeAt _ (.outTerm (ctx.uPLo U isDst) j) _ ax = ⟨0, by dsimp only [numAuxTypes]; omega⟩ := by
                    subst hs; rw [hep'] at ho0; cases ho0
                  have h1 : 1 < ctx.auxPortCount ⟨0, by dsimp only [numAuxTypes]; omega⟩ := by rw [← htp, hpc]; omega
                  unfold auxPortCount at h1; rw [dif_pos (by dsimp only; omega)] at h1; simp at h1)
              | some ep' => ctx.auxTarget_outTerm_used _ _ _ _ hgb2 s.1 ep') = Sum.inr t ∧
          t.1 = .unitW ⟨(U, st), hval⟩ := by
      rintro _ rfl
      split
      · rename_i ho0; rw [hep'] at ho0; cases ho0
      · rename_i ep1 ho0
        have hep1 : ep1 = ep := Option.some.inj (ho0.symm.trans hep')
        subst hep1
        unfold auxTarget_outTerm_used; dsimp only
        rcases hst with ⟨hopp, rfl⟩ | ⟨hopp, rfl⟩
        · have hcond : ctx.uIsBad (ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep).1
              (!(ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep).2) = false := by
            rw [hui']; exact hopp
          refine ⟨_, dif_pos hcond, ?_⟩
          have hpair : ((ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep).1,
              (UnitStep.ggCross : UnitStep ctx.h_bad ctx.h_rc ctx.y)) = (U, .ggCross) :=
            congrArg (fun p : ctx.ActUnit × Bool => (p.1, (UnitStep.ggCross : UnitStep ctx.h_bad ctx.h_rc ctx.y))) hui'
          exact congrArg (fun d : ctx.UnitWireData => (AtomWireRaw.unitW d : ctx.AtomWire)) (Subtype.ext hpair)
        · have hcond : ¬(ctx.uIsBad (ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep).1
              (!(ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep).2) = false) := by
            rw [hui', hopp]; decide
          refine ⟨_, dif_neg hcond, ?_⟩
          have hpair : ((ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep).1,
              (UnitStep.contUpAtt (ctx.endptToUnit gb ((ctx.bvnPermEquiv gb sl.1.1).symm j) j ep).2 : UnitStep ctx.h_bad ctx.h_rc ctx.y)) =
              (U, .contUpAtt isDst) :=
            congrArg (fun p : ctx.ActUnit × Bool => (p.1, (UnitStep.contUpAtt p.2 : UnitStep ctx.h_bad ctx.h_rc ctx.y))) hui'
          exact congrArg (fun d : ctx.UnitWireData => (AtomWireRaw.unitW d : ctx.AtomWire)) (Subtype.ext hpair)
    exact hstep _ hcc
  have mk_unit_eq : ∀ {st' : UnitStep ctx.h_bad ctx.h_rc ctx.y}
      (hval' : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st' = true),
      st' = st → (AtomWireRaw.unitW ⟨(U, st'), hval'⟩ : ctx.AtomWire) = AtomWireRaw.unitW ⟨(U, st), hval⟩ := by
    intro _ _ h; subst h; rfl
  cases st with
  | badRoot isDst =>
    have hbt : ctx.uIsBad U isDst = true := by cases isDst <;> exact hval
    rcases hend with hsrc | hdst
    · have hcell : ctx.cellOfIn (ctx.uPos U isDst) (ctx.uBlk U isDst) = (v', x') := by
        rw [← hsrc]; unfold cellOfIn; dsimp only
        rw [if_neg (by rw [ctx.uPos_not_frozen U isDst]; decide), if_neg (by rw [ctx.uIsZeroAct_false U isDst]; decide),
            if_neg (by dsimp only [uIsBad, uBaseP] at hbt; rw [hbt]; decide)]
        rfl
      rcases Prod.mk.inj hcell with ⟨rfl, rfl⟩
      rcases ctx.memAct_mk_att U isDst with ⟨ma, _, hbad⟩
      exact ⟨Sum.inl ma, hbad hbt hval⟩
    · have hdst_eq : (ctx.encPos (ctx.uPos U isDst) (.badTree (ctx.uColSlot U isDst) ⟨0, treeNumNodes_pos _⟩), ctx.uXOut U isDst) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      exact mk_bad isDst hbt ⟨0, treeNumNodes_pos _⟩ (by rw [treeNodeLev_zero]; exact treeNodeAt_zero _ _) ⟨0, by omega⟩
        (by unfold auxTarget_badTree; dsimp only; simp only [↓reduceIte, treeNodeLev_zero, ↓reduceDIte]; exact ⟨_, rfl, rfl⟩)
  | badTree isDst lev =>
    have hbt : ctx.uIsBad U isDst = true := by cases isDst <;> exact hval
    rcases hend with hsrc | hdst
    · have hm := (treeStepEdge_src_dst ctx.h_bad (ctx.uBadLeaf U isDst) lev).1
      have hlev : treeNodeLev ctx.h_bad (treeEdgeSrc ctx.h_bad (treeStepEdge ctx.h_bad (ctx.uBadLeaf U isDst) lev)) = ⟨lev.1, Nat.lt_succ_of_lt lev.2⟩ := by
        rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hsrc_eq : (ctx.encPos (ctx.uPos U isDst) (.badTree (ctx.uColSlot U isDst) (treeEdgeSrc ctx.h_bad (treeStepEdge ctx.h_bad (ctx.uBadLeaf U isDst) lev))), ctx.uXOut U isDst) = (v', x') := hsrc
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      exact mk_bad isDst hbt _ (by rw [hlev, ← hm]) ⟨1, by omega⟩
        (by unfold auxTarget_badTree; dsimp only; rw [if_neg (by omega), dif_pos (by rw [hlev]; exact lev.2)]
            exact ⟨_, rfl, mk_unit_eq _ (congrArg (UnitStep.badTree isDst) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev])))⟩)
    · have hm := (treeStepEdge_src_dst ctx.h_bad (ctx.uBadLeaf U isDst) lev).2
      have hlev : treeNodeLev ctx.h_bad (treeEdgeDst ctx.h_bad (treeStepEdge ctx.h_bad (ctx.uBadLeaf U isDst) lev)) = ⟨lev.1 + 1, Nat.succ_lt_succ lev.2⟩ := by
        rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hdst_eq : (ctx.encPos (ctx.uPos U isDst) (.badTree (ctx.uColSlot U isDst) (treeEdgeDst ctx.h_bad (treeStepEdge ctx.h_bad (ctx.uBadLeaf U isDst) lev))), ctx.uXOut U isDst) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      exact mk_bad isDst hbt _ (by rw [hlev, ← hm]) ⟨0, by omega⟩
        (by unfold auxTarget_badTree; dsimp only; rw [if_pos rfl, dif_neg (by rw [hlev]; dsimp only; omega)]
            exact ⟨_, rfl, mk_unit_eq _ (congrArg (UnitStep.badTree isDst) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev]; dsimp only; omega)))⟩)
  | bbCross =>
    have hb : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = true := by simpa [unitStepValid] using hval
    rcases hend with hsrc | hdst
    · have hsrc_eq : (ctx.encPos (ctx.uPos U false) (.badTree (ctx.uColSlot U false) (treeLeafNode ctx.h_bad (ctx.uBadLeaf U false))), ctx.uXOut U false) = (v', x') := hsrc
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      have hlev : treeNodeLev ctx.h_bad (treeLeafNode ctx.h_bad (ctx.uBadLeaf U false)) = ⟨ctx.h_bad, Nat.lt_succ_self _⟩ := by
        rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      exact mk_bad false hb.1 _ (by rw [hlev, treeNodeAt_last]) ⟨1, by omega⟩
        (by unfold auxTarget_badTree; dsimp only; rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega)]; simp only [Bool.not_false]; rw [dif_pos hb.2]; exact ⟨_, rfl, rfl⟩)
    · rw [ctx.bbCross_dst_eq U hval] at hdst
      have hdst_eq : (ctx.encPos (ctx.uPos U true) (.badTree (ctx.uColSlot U true) (treeLeafNode ctx.h_bad (ctx.uBadLeaf U true))), ctx.uXOut U true) = (v', x') := hdst
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      have hlev : treeNodeLev ctx.h_bad (treeLeafNode ctx.h_bad (ctx.uBadLeaf U true)) = ⟨ctx.h_bad, Nat.lt_succ_self _⟩ := by
        rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      exact mk_bad true hb.2 _ (by rw [hlev, treeNodeAt_last]) ⟨1, by omega⟩
        (by unfold auxTarget_badTree; dsimp only; rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega)]; simp only [Bool.not_true]; rw [dif_pos hb.1]; exact ⟨_, rfl, rfl⟩)
  | bgCross =>
    have hb : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = false := by
      simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
    rcases hend with hsrc | hdst
    · have hsrc_eq : (ctx.encPos (ctx.uPos U false) (.badTree (ctx.uColSlot U false) (treeLeafNode ctx.h_bad (ctx.uBadLeaf U false))), ctx.uXOut U false) = (v', x') := hsrc
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      have hlev : treeNodeLev ctx.h_bad (treeLeafNode ctx.h_bad (ctx.uBadLeaf U false)) = ⟨ctx.h_bad, Nat.lt_succ_self _⟩ := by
        rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      exact mk_bad false hb.1 _ (by rw [hlev, treeNodeAt_last]) ⟨1, by omega⟩
        (by unfold auxTarget_badTree; dsimp only
            rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega), dif_neg (by simp [hb.2]), dif_neg (by decide)]
            exact ⟨_, rfl, rfl⟩)
    · rw [ctx.bgCross_dst_eq U hval] at hdst; rcases Prod.mk.inj hdst with ⟨rfl, rfl⟩
      have hlev : treeNodeLev ctx.h_rc (treeLeafNode ctx.h_rc ⟨ctx.uRelCode U true, lt_of_lt_of_le (ctx.uRelCode_spec U true).1 ctx.Krc_le_pow_hRc⟩) = ⟨ctx.h_rc, Nat.lt_succ_self _⟩ := by
        rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      exact mk_lo true hb.2 hb.1 _ (by rw [hlev, treeNodeAt_last]) ⟨1, by omega⟩ _ rfl
        (by unfold auxTarget_contLoT; dsimp only; rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega), dif_pos rfl]; exact ⟨_, rfl, rfl⟩)
  | gbCross =>
    have hb : ctx.uIsBad U false = false ∧ ctx.uIsBad U true = true := by
      simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
    rcases hend with hsrc | hdst
    · rw [ctx.gbCross_src_eq U hval] at hsrc; rcases Prod.mk.inj hsrc with ⟨rfl, rfl⟩
      have hlev : treeNodeLev ctx.h_rc (treeLeafNode ctx.h_rc ⟨ctx.uRelCode U false, lt_of_lt_of_le (ctx.uRelCode_spec U false).1 ctx.Krc_le_pow_hRc⟩) = ⟨ctx.h_rc, Nat.lt_succ_self _⟩ := by
        rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      exact mk_lo false hb.1 hb.2 _ (by rw [hlev, treeNodeAt_last]) ⟨1, by omega⟩ _ rfl
        (by unfold auxTarget_contLoT; dsimp only; rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega), dif_neg (by decide)]; exact ⟨_, rfl, rfl⟩)
    · have hdst_eq : (ctx.encPos (ctx.uPos U true) (.badTree (ctx.uColSlot U true) (treeLeafNode ctx.h_bad (ctx.uBadLeaf U true))), ctx.uXOut U true) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (ctx.xOutOf_xor U.1.2.1 U.1.1)
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      have hlev : treeNodeLev ctx.h_bad (treeLeafNode ctx.h_bad (ctx.uBadLeaf U true)) = ⟨ctx.h_bad, Nat.lt_succ_self _⟩ := by
        rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      exact mk_bad true hb.2 _ (by rw [hlev, treeNodeAt_last]) ⟨1, by omega⟩
        (by unfold auxTarget_badTree; dsimp only
            rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega), dif_neg (by simp [hb.1]), dif_pos rfl]
            exact ⟨_, rfl, rfl⟩)
  | contLo isDst lev =>
    have hb : ctx.uIsBad U isDst = false ∧ ctx.uIsBad U (!isDst) = true := by
      cases isDst
      · simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
      · have h := (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = false)
        exact ⟨h.2, h.1⟩
    let rcLeaf : Fin (2 ^ ctx.h_rc) := ⟨ctx.uRelCode U isDst, lt_of_lt_of_le (ctx.uRelCode_spec U isDst).1 ctx.Krc_le_pow_hRc⟩
    rcases hend with hsrc | hdst
    · have hm := (treeStepEdge_src_dst ctx.h_rc rcLeaf lev).1
      have hlev : treeNodeLev ctx.h_rc (treeEdgeSrc ctx.h_rc (treeStepEdge ctx.h_rc rcLeaf lev)) = ⟨lev.1, Nat.lt_succ_of_lt lev.2⟩ := by
        rw [hm]; exact treeNodeLev_nodeAt _ _ _
      rcases Prod.mk.inj hsrc with ⟨rfl, rfl⟩
      exact mk_lo isDst hb.1 hb.2 _ (by rw [hlev, ← hm]) ⟨1, by omega⟩ _ rfl
        (by unfold auxTarget_contLoT; dsimp only; rw [if_neg (by omega), dif_pos (by rw [hlev]; exact lev.2)]
            exact ⟨_, rfl, mk_unit_eq _ (congrArg (UnitStep.contLo isDst) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev])))⟩)
    · have hm := (treeStepEdge_src_dst ctx.h_rc rcLeaf lev).2
      have hlev : treeNodeLev ctx.h_rc (treeEdgeDst ctx.h_rc (treeStepEdge ctx.h_rc rcLeaf lev)) = ⟨lev.1 + 1, Nat.succ_lt_succ lev.2⟩ := by
        rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hdst_eq : (ctx.encPos (ctx.uPos U isDst) (.contLoT (ctx.uPLo U isDst)
          ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
            lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ctx.uOutTerm_good_spec U isDst hb.1).2.2) (Nat.div_le_self _ _)⟩
          (treeEdgeDst ctx.h_rc (treeStepEdge ctx.h_rc rcLeaf lev))), ctx.uXOut U isDst) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      exact mk_lo isDst hb.1 hb.2 _ (by rw [hlev, ← hm]) ⟨0, by omega⟩ _ rfl
        (by unfold auxTarget_contLoT; dsimp only; rw [if_pos rfl, dif_neg (by rw [hlev]; dsimp only; omega)]
            exact ⟨_, rfl, mk_unit_eq _ (congrArg (UnitStep.contLo isDst) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev]; dsimp only; omega)))⟩)
  | contBridge isDst =>
    have hb : ctx.uIsBad U isDst = false ∧ ctx.uIsBad U (!isDst) = true := by
      cases isDst
      · simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
      · have h := (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = false)
        exact ⟨h.2, h.1⟩
    rcases hend with hsrc | hdst
    · rcases Prod.mk.inj hsrc with ⟨rfl, rfl⟩
      exact mk_up isDst hb.1 hb.2 ⟨0, treeNumNodes_pos _⟩ (by rw [treeNodeLev_zero]; exact treeNodeAt_zero _ _) ⟨0, by omega⟩ _ rfl
        (by unfold auxTarget_contUpT; dsimp only; simp only [↓reduceIte, treeNodeLev_zero, ↓reduceDIte]; exact ⟨_, rfl, rfl⟩)
    · have hdst_eq : (ctx.encPos (ctx.uPos U isDst) (.contLoT (ctx.uPLo U isDst)
          ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
            lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ctx.uOutTerm_good_spec U isDst hb.1).2.2) (Nat.div_le_self _ _)⟩
          ⟨0, treeNumNodes_pos _⟩), ctx.uXOut U isDst) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      exact mk_lo isDst hb.1 hb.2 ⟨0, treeNumNodes_pos _⟩ (by rw [treeNodeLev_zero]; exact treeNodeAt_zero _ _) ⟨0, by omega⟩ _ rfl
        (by unfold auxTarget_contLoT; dsimp only; simp only [↓reduceIte, treeNodeLev_zero, ↓reduceDIte]; exact ⟨_, rfl, rfl⟩)
  | contUp isDst lev =>
    have hb : ctx.uIsBad U isDst = false ∧ ctx.uIsBad U (!isDst) = true := by
      cases isDst
      · simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
      · have h := (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = false)
        exact ⟨h.2, h.1⟩
    let tLeaf : Fin (2 ^ ctx.y) := ⟨ctx.uOutSlotOff U, lt_trans (ctx.uOutTerm_good_spec U isDst hb.1).1 (ctx.qOfEdge_lt_Y U.1.1 U.2.1)⟩
    rcases hend with hsrc | hdst
    · have hm := (treeStepEdge_src_dst ctx.y tLeaf lev).1
      have hlev : treeNodeLev ctx.y (treeEdgeSrc ctx.y (treeStepEdge ctx.y tLeaf lev)) = ⟨lev.1, Nat.lt_succ_of_lt lev.2⟩ := by
        rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hsrc_eq : (ctx.encPos (ctx.uPos U isDst) (.contUpT (ctx.uPLo U isDst)
          ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
            lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ctx.uOutTerm_good_spec U isDst hb.1).2.2) (Nat.div_le_self _ _)⟩
          (treeEdgeSrc ctx.y (treeStepEdge ctx.y tLeaf lev))), ctx.uXOut U isDst) = (v', x') := hsrc
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      exact mk_up isDst hb.1 hb.2 _ (by rw [hlev, ← hm]) ⟨1, by omega⟩ _ rfl
        (by unfold auxTarget_contUpT; dsimp only; rw [if_neg (by omega), dif_pos (by rw [hlev]; exact lev.2)]
            exact ⟨_, rfl, mk_unit_eq _ (congrArg (UnitStep.contUp isDst) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev])))⟩)
    · have hm := (treeStepEdge_src_dst ctx.y tLeaf lev).2
      have hlev : treeNodeLev ctx.y (treeEdgeDst ctx.y (treeStepEdge ctx.y tLeaf lev)) = ⟨lev.1 + 1, Nat.succ_lt_succ lev.2⟩ := by
        rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hdst_eq : (ctx.encPos (ctx.uPos U isDst) (.contUpT (ctx.uPLo U isDst)
          ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
            lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ctx.uOutTerm_good_spec U isDst hb.1).2.2) (Nat.div_le_self _ _)⟩
          (treeEdgeDst ctx.y (treeStepEdge ctx.y tLeaf lev))), ctx.uXOut U isDst) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      exact mk_up isDst hb.1 hb.2 _ (by rw [hlev, ← hm]) ⟨0, by omega⟩ _ rfl
        (by unfold auxTarget_contUpT; dsimp only; rw [if_pos rfl, dif_neg (by rw [hlev]; dsimp only; omega)]
            exact ⟨_, rfl, mk_unit_eq _ (congrArg (UnitStep.contUp isDst) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev]; dsimp only; omega)))⟩)
  | contUpAtt isDst =>
    have hb : ctx.uIsBad U isDst = false ∧ ctx.uIsBad U (!isDst) = true := by
      cases isDst
      · simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
      · have h := (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = false)
        exact ⟨h.2, h.1⟩
    rcases hend with hsrc | hdst
    · have hsrc_eq : (ctx.encPos (ctx.uPos U isDst) (.outTerm (ctx.uPLo U isDst)
          (ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1)), ctx.uXOut U isDst) = (v', x') := by
        rw [← hsrc]; refine Prod.ext (ctx.encPos_eq rfl (by congr 1; apply Fin.ext; exact (ctx.uOutTerm_good_spec U isDst hb.1).2.1)) rfl
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      exact mk_outTerm isDst hb.1 (Or.inr ⟨hb.2, rfl⟩)
    · let tLeaf : Fin (2 ^ ctx.y) := ⟨ctx.uOutSlotOff U, lt_trans (ctx.uOutTerm_good_spec U isDst hb.1).1 (ctx.qOfEdge_lt_Y U.1.1 U.2.1)⟩
      have hdst_eq : (ctx.encPos (ctx.uPos U isDst) (.contUpT (ctx.uPLo U isDst)
          ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
            lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ctx.uOutTerm_good_spec U isDst hb.1).2.2) (Nat.div_le_self _ _)⟩
          (treeLeafNode ctx.y tLeaf)), ctx.uXOut U isDst) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      have hlev : treeNodeLev ctx.y (treeLeafNode ctx.y tLeaf) = ⟨ctx.y, Nat.lt_succ_self _⟩ := by
        rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      exact mk_up isDst hb.1 hb.2 _ (by rw [hlev, treeNodeAt_last]) ⟨1, by omega⟩ _ rfl
        (by unfold auxTarget_contUpT; dsimp only; rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega)]; exact ⟨_, rfl, rfl⟩)
  | ggCross =>
    have hb : ctx.uIsBad U false = false ∧ ctx.uIsBad U true = false := by
      simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
    rcases hend with hsrc | hdst
    · have hsrc_eq : (ctx.encPos (ctx.uPos U false) (.outTerm (ctx.uPLo U false)
          (ctx.unitOutTerm (ctx.uPos U false) (ctx.uBlk U false) (ctx.uActIdx U false) U.1.2.2.1)), ctx.uXOut U false) = (v', x') := by
        rw [← hsrc]; refine Prod.ext (ctx.encPos_eq rfl (by congr 1; apply Fin.ext; exact (ctx.uOutTerm_good_spec U false hb.1).2.1)) rfl
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      exact mk_outTerm false hb.1 (Or.inl ⟨hb.2, rfl⟩)
    · rw [ctx.ggCross_dst_eq U hval] at hdst
      rcases Prod.mk.inj hdst with ⟨rfl, rfl⟩
      exact mk_outTerm true hb.2 (Or.inl ⟨hb.1, rfl⟩)

private lemma atom_active_endpoint_has_att (ao : ctx.AtomWire)
    (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool)
    (hact : ctx.isFrozen_out v' = false)
    (hend : ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x')) :
    ∃ att : ctx.CellAtt v' x', ctx.attOuterTarget v' x' att = some ao := by
  have mk_rot : ∀ (gb : ctx.GoodBase) (rv : Fin ctx.ℛ.numVerts) (l : Fin ctx.L_slices) (p : Fin (ctx.ℛ.deg rv)),
      (∃ t, ctx.auxTarget_rotVert gb.1.1 gb.1.2.1 rv gb.1.2.2 gb.2 l p = Sum.inr t ∧ t.1 = ao) →
      ∃ att : ctx.CellAtt (ctx.encPos gb.1.1 (.rotVert gb.1.2.1 rv)) gb.1.2.2,
        ctx.attOuterTarget _ _ att = some ao := by
    intro gb rv l p ht
    have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
    have hAuxEq : ctx.CellAuxAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 = ctx.RotVertAux rv := by
      unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
    let ax : ctx.CellAuxAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 := cast hAuxEq.symm (Sum.inl l)
    have hcc : cast hAuxEq ax = Sum.inl l := cast_symm_cancel hAuxEq (Sum.inl l)
    have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 ax) = ctx.ℛ.deg rv := by
      unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2, hcc]; exact ctx.auxPortCount_rotVert rv
    refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨p.1, by rw [hpc]; exact p.2⟩ ?_
    unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
    split
    · rename_i lp h0; rw [hcc] at h0; cases h0
    · rename_i l' h0; have hl' : l' = l := Sum.inl.inj (h0.symm.trans hcc); subst hl'; exact ht
  cases ao with
  | tethW T =>
    have ht_ends := ctx.tethW_ends_eq T
    cases hsf : ctx.isFrozen (ctx.src T.1.1) with
    | true =>
      have hsr := (ht_ends.1 hsf).1; have hds := (ht_ends.1 hsf).2
      have hnotSrc : ctx.atomWSrc (.tethW T) ≠ (v', x') := by
        intro heq; have h1 := congrArg (fun p => ctx.isFrozen_out p.1) (hsr.symm.trans heq)
        dsimp only [frozenPos_out] at h1; rw [ctx.isFrozen_out_encPos, hsf, hact] at h1; cases h1
      have hdst : (v', x') = ctx.cellOfIn (ctx.dst T.1.1) (xorVec T.1.2 (ctx.shift T.1.1)) :=
        (hend.resolve_left hnotSrc).symm.trans hds
      have hdf : ctx.isFrozen (ctx.dst T.1.1) = false := by
        rcases ctx.isTether_ends T.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · rw [hsf] at h1; cases h1
      let mem : ctx.CellMember v' x' := ⟨(ctx.dst T.1.1, xorVec T.1.2 (ctx.shift T.1.1)), hdf, hdst.symm⟩
      let q : Fin (ctx.cellNumIn v' x') := Fintype.equivFin (ctx.CellMember v' x') mem
      have hq : ctx.cellInList v' x' q = (ctx.dst T.1.1, xorVec T.1.2 (ctx.shift T.1.1)) := by
        dsimp only [cellInList, q]; rw [Equiv.symm_apply_apply]
      let mt : ctx.MemTethAtt v' x' := ⟨(q, T.1.1, true), T.2.1, by simp [hq],
        by simp only [hq, edgeWidthAt, ↓reduceIte, xorVec_invol]; exact T.2.2⟩
      refine ⟨Sum.inr (Sum.inl mt), ?_⟩
      unfold attOuterTarget memTethTarget; dsimp only [mt]
      exact congrArg (fun d : ctx.TethInst => some (AtomWireRaw.tethW d : ctx.AtomWire))
        (Subtype.ext (Prod.ext rfl (by change xorVec (ctx.cellInList v' x' q).2 (ctx.shift T.1.1) = T.1.2; rw [hq, xorVec_invol])))
    | false =>
      have hsr := (ht_ends.2 hsf).1; have hds := (ht_ends.2 hsf).2
      have hnotDst : ctx.atomWDst (.tethW T) ≠ (v', x') := by
        intro heq; have h1 := congrArg (fun p => ctx.isFrozen_out p.1) (hds.symm.trans heq)
        dsimp only [frozenPos_out] at h1; rw [ctx.isFrozen_out_encPos, hact] at h1
        have hdf : ctx.isFrozen (ctx.dst T.1.1) = true := by
          rcases ctx.isTether_ends T.2.1 with ⟨h1', _⟩ | ⟨_, h2'⟩
          · rw [hsf] at h1'; cases h1'
          · exact h2'
        rw [hdf] at h1; cases h1
      have hsrc : (v', x') = ctx.cellOfIn (ctx.src T.1.1) T.1.2 := (hend.resolve_right hnotDst).symm.trans hsr
      let mem : ctx.CellMember v' x' := ⟨(ctx.src T.1.1, T.1.2), hsf, hsrc.symm⟩
      let q : Fin (ctx.cellNumIn v' x') := Fintype.equivFin (ctx.CellMember v' x') mem
      have hq : ctx.cellInList v' x' q = (ctx.src T.1.1, T.1.2) := by
        dsimp only [cellInList, q]; rw [Equiv.symm_apply_apply]
      let mt : ctx.MemTethAtt v' x' := ⟨(q, T.1.1, false), T.2.1, by simp [hq], by simp only [hq, edgeWidthAt]; exact T.2.2⟩
      refine ⟨Sum.inr (Sum.inl mt), ?_⟩
      unfold attOuterTarget memTethTarget; dsimp only [mt]
      exact congrArg (fun d : ctx.TethInst => some (AtomWireRaw.tethW d : ctx.AtomWire))
        (Subtype.ext (Prod.ext rfl (by change (ctx.cellInList v' x' q).2 = T.1.2; rw [hq])))
  | inRowRootW gb a l lane =>
    rcases hend with hsrc | hdst
    · rcases Prod.mk.inj hsrc with ⟨rfl, rfl⟩
      cases hin : ctx.inSlotEndpt gb a l lane with
      | none =>
        have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
        have hgb_eq : (⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ : ctx.GoodBase) = gb := Subtype.ext rfl
        have hAuxEq : ctx.CellAuxAt gb.1.1 (.inTerm gb.1.2.1 a) gb.1.2.2 = ctx.InTermAux gb a := by
          unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [dif_pos gb.2, hgb_eq]
        let ax : ctx.CellAuxAt gb.1.1 (.inTerm gb.1.2.1 a) gb.1.2.2 := cast hAuxEq.symm ⟨(l, lane), hin⟩
        have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.inTerm gb.1.2.1 a) _ ax) = 1 := by
          unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
        refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨0, by rw [hpc]; omega⟩ ?_
        unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
        have hcc : ∀ (h1 : ctx.CellAuxAt gb.1.1 (.inTerm gb.1.2.1 a) gb.1.2.2 =
            ctx.InTermAux ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ a),
            (cast h1 ax).1 = (l, lane) := by
          intro h1
          have hgen : ∀ (gb' : ctx.GoodBase) (he : gb' = gb)
              (h1' : ctx.CellAuxAt gb.1.1 (.inTerm gb.1.2.1 a) gb.1.2.2 = ctx.InTermAux gb' a),
              (cast h1' (cast hAuxEq.symm ⟨(l, lane), hin⟩)).1 = (l, lane) := by
            rintro _ rfl h1'; exact congrArg Subtype.val (cast_cast_eq h1' hAuxEq.symm _)
          exact hgen _ hgb_eq h1
        refine ⟨_, rfl, ?_⟩
        exact congrArg₂ (fun g (pr : Fin ctx.L_slices × Fin ctx.w₀) => (AtomWireRaw.inRowRootW g a pr.1 pr.2 : ctx.AtomWire))
          hgb_eq (hcc _)
      | some ep =>
        let j := ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) l a
        let ui := ctx.endptToUnit gb a j ep
        have hp := ctx.endptToUnit_good_props gb a j ep
        have hcell : ctx.cellOfIn (ctx.uPos ui.1 ui.2) (ctx.uBlk ui.1 ui.2) =
            (ctx.encPos gb.1.1 (.inTerm gb.1.2.1 a), gb.1.2.2) := by
          unfold cellOfIn; dsimp only
          rw [if_neg (by rw [ctx.uPos_not_frozen]; decide), if_neg (by rw [ctx.uIsZeroAct_false]; decide),
              if_pos hp.2.2.2.1]
          have hplo : ctx.uPLo ui.1 ui.2 = gb.1.2.1 := congrArg (fun g => g.1.2.1) hp.2.2.2.2.1
          have hxout : ctx.uXOut ui.1 ui.2 = gb.1.2.2 := congrArg (fun g => g.1.2.2) hp.2.2.2.2.1
          exact Prod.ext (ctx.encPos_eq hp.1 (congrArg₂ LocalSlot.inTerm hplo hp.2.2.2.2.2.1)) hxout
        rcases ctx.memAct_mk_att ui.1 ui.2 with ⟨ma, hgood, _⟩
        have hm := hgood hp.2.2.2.1
        unfold inSlotEndpt at hin
        have hslot_eq : ctx.slotOfEndpt gb a j ep = ⟨(l, lane), rfl⟩ :=
          ctx.slotOfEndpt_of_endptOfSlot gb a j ⟨(l, lane), rfl⟩ ep hin
        have hval_ep : (ctx.uGoodEndpt ui.1 ui.2 hp.2.2.2.1).1 = ep.1 :=
          Prod.ext hp.2.1 (Prod.ext hp.2.2.1 rfl)
        have hwire_eq := ctx.inRowRootW_slotOfEndpt_eq hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 hval_ep
        have hwire2 : (AtomWireRaw.inRowRootW gb a (ctx.slotOfEndpt gb a j ep).1.1 (ctx.slotOfEndpt gb a j ep).1.2 : ctx.AtomWire) =
            AtomWireRaw.inRowRootW gb a l lane := by
          rw [congrArg (fun z : ctx.GoodSlot gb a j => z.1.1) hslot_eq,
              congrArg (fun z : ctx.GoodSlot gb a j => z.1.2) hslot_eq]
        have hm2 : ctx.attOuterTarget (ctx.cellOfIn (ctx.uPos ui.1 ui.2) (ctx.uBlk ui.1 ui.2)).1
            (ctx.cellOfIn (ctx.uPos ui.1 ui.2) (ctx.uBlk ui.1 ui.2)).2 (Sum.inl ma) =
            some (.inRowRootW gb a l lane) := hm.trans (congrArg some (hwire_eq.trans hwire2))
        have hgen : ∀ (p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool)),
            p = (ctx.encPos gb.1.1 (.inTerm gb.1.2.1 a), gb.1.2.2) →
            (∃ att : ctx.CellAtt p.1 p.2, ctx.attOuterTarget p.1 p.2 att = some (.inRowRootW gb a l lane)) →
            ∃ att : ctx.CellAtt (ctx.encPos gb.1.1 (.inTerm gb.1.2.1 a)) gb.1.2.2,
              ctx.attOuterTarget _ _ att = some (.inRowRootW gb a l lane) := by
          rintro _ rfl h; exact h
        exact hgen _ hcell ⟨Sum.inl ma, hm2⟩
    · have hdst_eq : (ctx.encPos gb.1.1 (.inRowT gb.1.2.1 a ⟨0, treeNumNodes_pos _⟩), gb.1.2.2) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.inRowT gb.1.2.1 a ⟨0, treeNumNodes_pos _⟩) gb.1.2.2 =
          ctx.RowTreeAux ⟨0, treeNumNodes_pos _⟩ := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.inRowT gb.1.2.1 a ⟨0, treeNumNodes_pos _⟩) _ :=
        cast hAuxEq.symm ⟨(l, lane), by rw [treeNodeLev_zero]; exact treeNodeAt_zero _ _⟩
      have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.inRowT gb.1.2.1 a ⟨0, treeNumNodes_pos _⟩) _ ax) = 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨0, by rw [hpc]; omega⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
      have hgen : ∀ x : ctx.RowTreeAux ⟨0, treeNumNodes_pos _⟩,
          x = ⟨(l, lane), by rw [treeNodeLev_zero]; exact treeNodeAt_zero _ _⟩ →
          ∃ t, ctx.auxTarget_inRowT gb.1.1 gb.1.2.1 a ⟨0, treeNumNodes_pos _⟩ gb.1.2.2 gb.2 x 0 = Sum.inr t ∧
            t.1 = .inRowRootW gb a l lane := by
        rintro _ rfl; unfold auxTarget_inRowT; dsimp only; simp only [↓reduceIte, treeNodeLev_zero, ↓reduceDIte]; exact ⟨_, rfl, rfl⟩
      exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
  | inRowTreeW gb a l lane lev =>
    let leaf : Fin (2 ^ ctx.h_row) := ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩
    have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
    rcases hend with hsrc | hdst
    · set m := treeEdgeSrc ctx.h_row (treeStepEdge ctx.h_row leaf lev)
      have hsrc_eq : (ctx.encPos gb.1.1 (.inRowT gb.1.2.1 a m), gb.1.2.2) = (v', x') := hsrc
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      have hm := (treeStepEdge_src_dst ctx.h_row leaf lev).1
      have hlev : treeNodeLev ctx.h_row m = ⟨lev.1, Nat.lt_succ_of_lt lev.2⟩ := by dsimp only [m]; rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.inRowT gb.1.2.1 a m) gb.1.2.2 = ctx.RowTreeAux m := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.inRowT gb.1.2.1 a m) _ := cast hAuxEq.symm ⟨(l, lane), by rw [hlev, ← hm]⟩
      have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.inRowT gb.1.2.1 a m) _ ax) = 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨1, by rw [hpc]; omega⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
      have hgen : ∀ x : ctx.RowTreeAux m, x = ⟨(l, lane), by rw [hlev, ← hm]⟩ →
          ∃ t, ctx.auxTarget_inRowT gb.1.1 gb.1.2.1 a m gb.1.2.2 gb.2 x 1 = Sum.inr t ∧
            t.1 = .inRowTreeW gb a l lane lev := by
        rintro _ rfl; unfold auxTarget_inRowT; dsimp only; rw [if_neg (by omega), dif_pos (by rw [hlev]; exact lev.2)]
        exact ⟨_, rfl, congrArg (AtomWireRaw.inRowTreeW gb a l lane) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev]))⟩
      exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
    · set m := treeEdgeDst ctx.h_row (treeStepEdge ctx.h_row leaf lev)
      have hdst_eq : (ctx.encPos gb.1.1 (.inRowT gb.1.2.1 a m), gb.1.2.2) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      have hm := (treeStepEdge_src_dst ctx.h_row leaf lev).2
      have hlev : treeNodeLev ctx.h_row m = ⟨lev.1 + 1, Nat.succ_lt_succ lev.2⟩ := by dsimp only [m]; rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.inRowT gb.1.2.1 a m) gb.1.2.2 = ctx.RowTreeAux m := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.inRowT gb.1.2.1 a m) _ := cast hAuxEq.symm ⟨(l, lane), by rw [hlev, ← hm]⟩
      have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.inRowT gb.1.2.1 a m) _ ax) = 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨0, by rw [hpc]; omega⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
      have hgen : ∀ x : ctx.RowTreeAux m, x = ⟨(l, lane), by rw [hlev, ← hm]⟩ →
          ∃ t, ctx.auxTarget_inRowT gb.1.1 gb.1.2.1 a m gb.1.2.2 gb.2 x 0 = Sum.inr t ∧
            t.1 = .inRowTreeW gb a l lane lev := by
        rintro _ rfl; unfold auxTarget_inRowT; dsimp only; rw [if_pos rfl, dif_neg (by rw [hlev]; dsimp only; omega)]
        exact ⟨_, rfl, congrArg (AtomWireRaw.inRowTreeW gb a l lane) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev]; dsimp only; omega))⟩
      exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
  | inRowAttW gb a l lane =>
    let leaf : Fin (2 ^ ctx.h_row) := ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩
    rcases hend with hsrc | hdst
    · set m := treeLeafNode ctx.h_row leaf
      have hsrc_eq : (ctx.encPos gb.1.1 (.inRowT gb.1.2.1 a m), gb.1.2.2) = (v', x') := hsrc
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
      have hlev : treeNodeLev ctx.h_row m = ⟨ctx.h_row, Nat.lt_succ_self _⟩ := by dsimp only [m]; rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.inRowT gb.1.2.1 a m) gb.1.2.2 = ctx.RowTreeAux m := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.inRowT gb.1.2.1 a m) _ := cast hAuxEq.symm ⟨(l, lane), by rw [hlev, treeNodeAt_last]⟩
      have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.inRowT gb.1.2.1 a m) _ ax) = 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨1, by rw [hpc]; omega⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
      have hgen : ∀ x : ctx.RowTreeAux m, x = ⟨(l, lane), by rw [hlev, treeNodeAt_last]⟩ →
          ∃ t, ctx.auxTarget_inRowT gb.1.1 gb.1.2.1 a m gb.1.2.2 gb.2 x 1 = Sum.inr t ∧
            t.1 = .inRowAttW gb a l lane := by
        rintro _ rfl; unfold auxTarget_inRowT; dsimp only; rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega)]; exact ⟨_, rfl, rfl⟩
      exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
    · have huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.1
      set vp := inPayPort ctx.ℛ huniq a lane
      have hdst_eq : (ctx.encPos gb.1.1 (.rotVert gb.1.2.1 vp.1), gb.1.2.2) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      refine mk_rot gb vp.1 l vp.2 ?_
      have hw : ctx.ℛ.wire vp.1 vp.2 = Sum.inr (finProdFinEquiv (a, ⟨ctx.y + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩)) :=
        (huniq a lane).choose_spec.1
      unfold auxTarget_rotVert; dsimp only
      split
      · rename_i _ hw'; rw [hw] at hw'; cases hw'
      · rename_i extBit hw'
        have hext : extBit = finProdFinEquiv (a, ⟨ctx.y + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩) :=
          Sum.inr.inj (hw'.symm.trans hw)
        subst hext
        have hsy : finProdFinEquiv.symm (finProdFinEquiv (a, (⟨ctx.y + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩ : Fin (ctx.y + 2 * ctx.w₀)))) =
            (a, ⟨ctx.y + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩) := Equiv.symm_apply_apply _ _
        have h1 : ¬((finProdFinEquiv.symm (finProdFinEquiv (a, (⟨ctx.y + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩ : Fin (ctx.y + 2 * ctx.w₀))))).2.1 < ctx.y) := by
          rw [hsy]; dsimp only; omega
        have h2 : (finProdFinEquiv.symm (finProdFinEquiv (a, (⟨ctx.y + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩ : Fin (ctx.y + 2 * ctx.w₀))))).2.1 < ctx.y + ctx.w₀ := by
          rw [hsy]; dsimp only; have := lane.2; omega
        refine ⟨_, (dif_neg h1).trans (dif_pos h2), ?_⟩
        exact congrArg₂ (fun a' lane' => (AtomWireRaw.inRowAttW gb a' l lane' : ctx.AtomWire))
          (congrArg Prod.fst hsy) (Fin.ext (by dsimp only; rw [congrArg (fun p => p.2.1) hsy]; dsimp only; omega))
  | rotIntW gb l ie =>
    have hout := rotInt_outer_endpoints ctx.ℛ ctx.hℛ_touch ie.1 ie.2
    rcases hend with hsrc | hdst
    · rcases Prod.mk.inj hsrc with ⟨rfl, rfl⟩
      refine mk_rot gb (rotIntV1 ctx.ℛ ctx.hℛ_touch ie.1) l hout.2.1.choose ?_
      have hw := hout.2.1.choose_spec.1
      unfold auxTarget_rotVert; dsimp only
      split
      · rename_i ie' hw'
        have hie : ie' = ie.1 := Sum.inl.inj (hw'.symm.trans hw)
        subst hie; rw [dif_neg (by rw [ie.2]; decide)]; exact ⟨_, rfl, rfl⟩
      · rename_i _ hw'; rw [hw] at hw'; cases hw'
    · have hdst_eq : (ctx.encPos gb.1.1 (.rotVert gb.1.2.1 (rotIntV2 ctx.ℛ ctx.hℛ_touch ie.1)), gb.1.2.2) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      refine mk_rot gb (rotIntV2 ctx.ℛ ctx.hℛ_touch ie.1) l hout.2.2.1.choose ?_
      have hw := hout.2.2.1.choose_spec.1
      unfold auxTarget_rotVert; dsimp only
      split
      · rename_i ie' hw'
        have hie : ie' = ie.1 := Sum.inl.inj (hw'.symm.trans hw)
        subst hie; rw [dif_neg (by rw [ie.2]; decide)]; exact ⟨_, rfl, rfl⟩
      · rename_i _ hw'; rw [hw] at hw'; cases hw'
  | outRowAttW gb j l lane =>
    let leaf : Fin (2 ^ ctx.h_row) := ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩
    rcases hend with hsrc | hdst
    · have huniq := (rotor_numVerts_pos_and_payload_unique ctx.hw01 ctx.ℛ ctx.hℛ_eval).2.2
      set vp := outPayPort ctx.ℛ huniq j lane
      rcases Prod.mk.inj hsrc with ⟨rfl, rfl⟩
      refine mk_rot gb vp.1 l vp.2 ?_
      have hw : ctx.ℛ.wire vp.1 vp.2 = Sum.inr (finProdFinEquiv (j, ⟨ctx.y + ctx.w₀ + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩)) :=
        (huniq j lane).choose_spec.1
      unfold auxTarget_rotVert; dsimp only
      split
      · rename_i _ hw'; rw [hw] at hw'; cases hw'
      · rename_i extBit hw'
        have hext : extBit = finProdFinEquiv (j, ⟨ctx.y + ctx.w₀ + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩) :=
          Sum.inr.inj (hw'.symm.trans hw)
        subst hext
        have hsy : finProdFinEquiv.symm (finProdFinEquiv (j, (⟨ctx.y + ctx.w₀ + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩ : Fin (ctx.y + 2 * ctx.w₀)))) =
            (j, ⟨ctx.y + ctx.w₀ + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩) := Equiv.symm_apply_apply _ _
        have h1 : ¬((finProdFinEquiv.symm (finProdFinEquiv (j, (⟨ctx.y + ctx.w₀ + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩ : Fin (ctx.y + 2 * ctx.w₀))))).2.1 < ctx.y) := by
          rw [hsy]; dsimp only; omega
        have h2 : ¬((finProdFinEquiv.symm (finProdFinEquiv (j, (⟨ctx.y + ctx.w₀ + lane.1, by have := lane.2; dsimp only [y, w₀] at *; omega⟩ : Fin (ctx.y + 2 * ctx.w₀))))).2.1 < ctx.y + ctx.w₀) := by
          rw [hsy]; dsimp only; omega
        refine ⟨_, (dif_neg h1).trans (dif_neg h2), ?_⟩
        exact congrArg₂ (fun j' lane' => (AtomWireRaw.outRowAttW gb j' l lane' : ctx.AtomWire))
          (congrArg Prod.fst hsy) (Fin.ext (by dsimp only; rw [congrArg (fun p => p.2.1) hsy]; dsimp only; omega))
    · set m := treeLeafNode ctx.h_row leaf
      have hdst_eq : (ctx.encPos gb.1.1 (.outRowT gb.1.2.1 j m), gb.1.2.2) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
      have hlev : treeNodeLev ctx.h_row m = ⟨ctx.h_row, Nat.lt_succ_self _⟩ := by dsimp only [m]; rw [← treeNodeAt_last]; exact treeNodeLev_nodeAt _ _ _
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.outRowT gb.1.2.1 j m) gb.1.2.2 = ctx.RowTreeAux m := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.outRowT gb.1.2.1 j m) _ := cast hAuxEq.symm ⟨(l, lane), by rw [hlev, treeNodeAt_last]⟩
      have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.outRowT gb.1.2.1 j m) _ ax) = 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨1, by rw [hpc]; omega⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
      have hgen : ∀ x : ctx.RowTreeAux m, x = ⟨(l, lane), by rw [hlev, treeNodeAt_last]⟩ →
          ∃ t, ctx.auxTarget_outRowT gb.1.1 gb.1.2.1 j m gb.1.2.2 gb.2 x 1 = Sum.inr t ∧
            t.1 = .outRowAttW gb j l lane := by
        rintro _ rfl; unfold auxTarget_outRowT; dsimp only; rw [if_neg (by omega), dif_neg (by rw [hlev]; dsimp only; omega)]; exact ⟨_, rfl, rfl⟩
      exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
  | outRowTreeW gb j l lane lev =>
    let leaf : Fin (2 ^ ctx.h_row) := ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩
    have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
    rcases hend with hsrc | hdst
    · set m := treeEdgeSrc ctx.h_row (treeStepEdge ctx.h_row leaf lev)
      have hsrc_eq : (ctx.encPos gb.1.1 (.outRowT gb.1.2.1 j m), gb.1.2.2) = (v', x') := hsrc
      rcases Prod.mk.inj hsrc_eq with ⟨rfl, rfl⟩
      have hm := (treeStepEdge_src_dst ctx.h_row leaf lev).1
      have hlev : treeNodeLev ctx.h_row m = ⟨lev.1, Nat.lt_succ_of_lt lev.2⟩ := by dsimp only [m]; rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.outRowT gb.1.2.1 j m) gb.1.2.2 = ctx.RowTreeAux m := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.outRowT gb.1.2.1 j m) _ := cast hAuxEq.symm ⟨(l, lane), by rw [hlev, ← hm]⟩
      have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.outRowT gb.1.2.1 j m) _ ax) = 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨1, by rw [hpc]; omega⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
      have hgen : ∀ x : ctx.RowTreeAux m, x = ⟨(l, lane), by rw [hlev, ← hm]⟩ →
          ∃ t, ctx.auxTarget_outRowT gb.1.1 gb.1.2.1 j m gb.1.2.2 gb.2 x 1 = Sum.inr t ∧
            t.1 = .outRowTreeW gb j l lane lev := by
        rintro _ rfl; unfold auxTarget_outRowT; dsimp only; rw [if_neg (by omega), dif_pos (by rw [hlev]; exact lev.2)]
        exact ⟨_, rfl, congrArg (AtomWireRaw.outRowTreeW gb j l lane) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev]))⟩
      exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
    · set m := treeEdgeDst ctx.h_row (treeStepEdge ctx.h_row leaf lev)
      have hdst_eq : (ctx.encPos gb.1.1 (.outRowT gb.1.2.1 j m), gb.1.2.2) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      have hm := (treeStepEdge_src_dst ctx.h_row leaf lev).2
      have hlev : treeNodeLev ctx.h_row m = ⟨lev.1 + 1, Nat.succ_lt_succ lev.2⟩ := by dsimp only [m]; rw [hm]; exact treeNodeLev_nodeAt _ _ _
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.outRowT gb.1.2.1 j m) gb.1.2.2 = ctx.RowTreeAux m := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.outRowT gb.1.2.1 j m) _ := cast hAuxEq.symm ⟨(l, lane), by rw [hlev, ← hm]⟩
      have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.outRowT gb.1.2.1 j m) _ ax) = 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨0, by rw [hpc]; omega⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
      have hgen : ∀ x : ctx.RowTreeAux m, x = ⟨(l, lane), by rw [hlev, ← hm]⟩ →
          ∃ t, ctx.auxTarget_outRowT gb.1.1 gb.1.2.1 j m gb.1.2.2 gb.2 x 0 = Sum.inr t ∧
            t.1 = .outRowTreeW gb j l lane lev := by
        rintro _ rfl; unfold auxTarget_outRowT; dsimp only; rw [if_pos rfl, dif_neg (by rw [hlev]; dsimp only; omega)]
        exact ⟨_, rfl, congrArg (AtomWireRaw.outRowTreeW gb j l lane) (Fin.ext (by dsimp only; rw [congrArg Fin.val hlev]; dsimp only; omega))⟩
      exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
  | outRowRootW gb j l lane =>
    have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
    rcases hend with hsrc | hdst
    · rcases Prod.mk.inj hsrc with ⟨rfl, rfl⟩
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.outRowT gb.1.2.1 j ⟨0, treeNumNodes_pos _⟩) gb.1.2.2 =
          ctx.RowTreeAux ⟨0, treeNumNodes_pos _⟩ := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.outRowT gb.1.2.1 j ⟨0, treeNumNodes_pos _⟩) _ :=
        cast hAuxEq.symm ⟨(l, lane), by rw [treeNodeLev_zero]; exact treeNodeAt_zero _ _⟩
      have hpc : ctx.auxPortCount (ctx.cellAuxTypeAt _ (.outRowT gb.1.2.1 j ⟨0, treeNumNodes_pos _⟩) _ ax) = 2 := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]; unfold auxPortCount; simp
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨0, by rw [hpc]; omega⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
      have hgen : ∀ x : ctx.RowTreeAux ⟨0, treeNumNodes_pos _⟩,
          x = ⟨(l, lane), by rw [treeNodeLev_zero]; exact treeNodeAt_zero _ _⟩ →
          ∃ t, ctx.auxTarget_outRowT gb.1.1 gb.1.2.1 j ⟨0, treeNumNodes_pos _⟩ gb.1.2.2 gb.2 x 0 = Sum.inr t ∧
            t.1 = .outRowRootW gb j l lane := by
        rintro _ rfl; unfold auxTarget_outRowT; dsimp only; simp only [↓reduceIte, treeNodeLev_zero, ↓reduceDIte]; exact ⟨_, rfl, rfl⟩
      exact hgen _ (cast_cast_eq _ hAuxEq.symm _)
    · have hdst_eq : (ctx.encPos gb.1.1 (.outTerm gb.1.2.1 j), gb.1.2.2) = (v', x') := by
        rw [← hdst]; exact Prod.ext rfl (xorVec_zero_right _).symm
      rcases Prod.mk.inj hdst_eq with ⟨rfl, rfl⟩
      have hAuxEq : ctx.CellAuxAt gb.1.1 (.outTerm gb.1.2.1 j) gb.1.2.2 = (Fin ctx.L_slices × Fin ctx.w₀) := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos gb.2]
      let ax : ctx.CellAuxAt _ (.outTerm gb.1.2.1 j) _ := cast hAuxEq.symm (l, lane)
      have hpos : 0 < ctx.auxPortCount (ctx.cellAuxTypeAt _ (.outTerm gb.1.2.1 j) _ ax) := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2]
        cases ctx.outSlotEndpt ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ j (cast hAuxEq ax).1 (cast hAuxEq ax).2 with
        | none => simp only [Option.elim_none]; unfold auxPortCount; rw [dif_pos (by dsimp only; omega)]; simp only [Nat.reduceEqDiff, ↓reduceIte]; omega
        | some _ => simp only [Option.elim_some]; unfold auxPortCount; rw [dif_pos (by dsimp only; omega)]; simp only [↓reduceIte]; omega
      refine ctx.auxSlotTargetAt_mk_att _ _ _ ax ⟨0, hpos⟩ ?_
      unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos gb.2, dif_pos rfl]
      dsimp only [ax]; rw [cast_cast_eq]; exact ⟨_, rfl, rfl⟩
  | unitW u => exact ctx.atom_unitW_endpoint_has_att u.1.1 u.1.2 u.2 v' x' hend

private lemma active_width_le (v' : Fin (ctx.c_H_res * ctx.r * ctx.H))
    (x' : Fin ctx.μ_out → Bool) (hact : ctx.isFrozen_out v' = false) :
    ctx.outWidth_out v' x' + ctx.inWidth_out v' x' ≤ ctx.c_B_res * ctx.B := by
  rw [ctx.outWidth_out_eq_sum_atom v' x', ctx.inWidth_out_eq_sum_atom v' x']
  set S_src := Finset.univ.filter (fun ao : ctx.AtomWire => ctx.atomWSrc ao = (v', x'))
  set S_dst := Finset.univ.filter (fun ao : ctx.AtomWire => ctx.atomWDst ao = (v', x'))
  have hdisj : Disjoint S_src S_dst := by
    rw [Finset.disjoint_left]; intro ao h1 h2
    exact ctx.hostSrc_ne_dst (ctx.atomWHost ao) (congrArg Prod.fst ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
  rw [← Finset.sum_union hdisj]
  have hex : ∀ ao ∈ S_src ∪ S_dst, ∃ att : ctx.CellAtt v' x', ctx.attOuterTarget v' x' att = some ao := by
    intro ao hao
    have hend : ctx.atomWSrc ao = (v', x') ∨ ctx.atomWDst ao = (v', x') := by
      rcases Finset.mem_union.mp hao with h | h
      · exact Or.inl (Finset.mem_filter.mp h).2
      · exact Or.inr (Finset.mem_filter.mp h).2
    exact ctx.atom_active_endpoint_has_att ao v' x' hact hend
  have hle_sum : (∑ ao ∈ S_src ∪ S_dst, ctx.atomWWidth ao) ≤
      ∑ att : ctx.CellAtt v' x', Option.elim (ctx.attOuterTarget v' x' att) 0 ctx.atomWWidth := by
    rw [← Finset.sum_attach (S_src ∪ S_dst)]
    have hmap : (∑ p ∈ (S_src ∪ S_dst).attach, ctx.atomWWidth p.1) =
        ∑ att ∈ (S_src ∪ S_dst).attach.image (fun p => (hex p.1 p.2).choose),
          Option.elim (ctx.attOuterTarget v' x' att) 0 ctx.atomWWidth := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [(hex p.1 p.2).choose_spec]; rfl
      · intro p₁ _ p₂ _ h
        dsimp only at h
        have h1 := (hex p₁.1 p₁.2).choose_spec; have h2 := (hex p₂.1 p₂.2).choose_spec
        rw [h] at h1; exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hsplit : (∑ att : ctx.CellAtt v' x', Option.elim (ctx.attOuterTarget v' x' att) 0 ctx.atomWWidth) ≤
      3 * ctx.F * ctx.B + 3 * ctx.F * ctx.B + 66 * ctx.F * ctx.B := by
    dsimp only [CellAtt]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ ma : ctx.MemActAtt v' x', Option.elim (ctx.attOuterTarget v' x' (Sum.inl ma)) 0 ctx.atomWWidth) ≤ 3 * ctx.F * ctx.B := by
      have heq : (∑ ma : ctx.MemActAtt v' x', Option.elim (ctx.attOuterTarget v' x' (Sum.inl ma)) 0 ctx.atomWWidth) =
          Fintype.card (ctx.MemActAtt v' x') * ctx.u := by
        calc _ = ∑ ma : ctx.MemActAtt v' x', ctx.u := Finset.sum_congr rfl fun ma _ =>
              (ctx.memActTarget v' x' _ ma.1.2.1 ma.1.2.2.1 ma.2.1 ma.2.2.1 ma.1.2.2.2 ma.2.2.2).2.1
          _ = _ := by simp
      rw [heq]; exact ctx.memActAtt_card_mul_u_le v' x'
    have h2 : (∑ mt : ctx.MemTethAtt v' x', Option.elim (ctx.attOuterTarget v' x' (Sum.inr (Sum.inl mt))) 0 ctx.atomWWidth) ≤ 3 * ctx.F * ctx.B := by
      have heq : (∑ mt : ctx.MemTethAtt v' x', Option.elim (ctx.attOuterTarget v' x' (Sum.inr (Sum.inl mt))) 0 ctx.atomWWidth) =
          ∑ mt : ctx.MemTethAtt v' x', ctx.edgeWidthAt mt.1.2.1 mt.1.2.2 (ctx.cellInList v' x' mt.1.1).2 :=
        Finset.sum_congr rfl fun mt _ =>
          (ctx.memTethTarget v' x' _ mt.1.2.1 mt.1.2.2 mt.2.1 mt.2.2.1 mt.2.2.2).2.1
      rw [heq]; exact ctx.memTethAtt_width_sum_le v' x'
    have h3 : (∑ ap : ctx.AuxPortAtt v' x', Option.elim (ctx.attOuterTarget v' x' (Sum.inr (Sum.inr ap))) 0 ctx.atomWWidth) ≤ 66 * ctx.F * ctx.B := by
      have hle : (∑ ap : ctx.AuxPortAtt v' x', Option.elim (ctx.attOuterTarget v' x' (Sum.inr (Sum.inr ap))) 0 ctx.atomWWidth) ≤
          ∑ _ap : ctx.AuxPortAtt v' x', ctx.u := by
        refine Finset.sum_le_sum fun ⟨a, slot⟩ _ => ?_
        dsimp only [attOuterTarget]
        cases ht : ctx.auxSlotTarget v' x' ((Fintype.equivFin (ctx.CellAux v' x')).symm a) slot with
        | inl _ => simp
        | inr tgt => simp [tgt.2.1]
      have hcard : (∑ _ap : ctx.AuxPortAtt v' x', ctx.u) = ∑ a : Fin (ctx.cellNumAux v' x'), ctx.auxArity (ctx.cellAuxType v' x' a) := by
        dsimp only [AuxPortAtt]; rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [ctx.auxArity_eq_mul]
      exact le_trans hle (hcard ▸ (ctx.active_cell_aux_int_bounds v' x').2.1)
    omega
  have hcb : 72 * ctx.F * ctx.B ≤ ctx.c_B_res * ctx.B :=
    Nat.mul_le_mul_right _ (by dsimp only [c_B_res]; nlinarith)
  exact le_trans hle_sum (le_trans hsplit (by nlinarith))

private lemma numAtomOuter_le (h0u : ∀ e x, ctx.width e x = 0 ∨ ctx.u ≤ ctx.width e x) :
    ctx.numAtomOuter ≤ ctx.c_B_res * ctx.c_H_res * (ctx.B / ctx.u) * ctx.H * 2 ^ ctx.μ := by
  have hpick : ∀ ao : ctx.AtomWire, ∃ c : Σ (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool),
      ctx.CellAtt v' x', ctx.attOuterTarget c.1 c.2.1 c.2.2 = some ao := by
    intro ao
    have hnoff := ctx.host_no_ff (ctx.hostEquiv (ctx.atomWHost ao))
    have hs : ctx.src_out (ctx.hostEquiv (ctx.atomWHost ao)) = (ctx.atomWSrc ao).1 := by
      dsimp only [src_out, atomWSrc]; rw [Equiv.symm_apply_apply]
    have hd : ctx.dst_out (ctx.hostEquiv (ctx.atomWHost ao)) = (ctx.atomWDst ao).1 := by
      dsimp only [dst_out, atomWDst]; rw [Equiv.symm_apply_apply]
    rw [hs, hd] at hnoff
    by_cases h1 : ctx.isFrozen_out (ctx.atomWSrc ao).1 = false
    · rcases ctx.atom_active_endpoint_has_att ao (ctx.atomWSrc ao).1 (ctx.atomWSrc ao).2 h1 (Or.inl rfl) with ⟨att, hatt⟩
      exact ⟨⟨(ctx.atomWSrc ao).1, (ctx.atomWSrc ao).2, att⟩, hatt⟩
    · have h1t : ctx.isFrozen_out (ctx.atomWSrc ao).1 = true := Bool.eq_true_of_not_eq_false h1
      have h2f : ctx.isFrozen_out (ctx.atomWDst ao).1 = false := by
        cases h2 : ctx.isFrozen_out (ctx.atomWDst ao).1
        · rfl
        · exfalso; exact hnoff ⟨h1t, h2⟩
      rcases ctx.atom_active_endpoint_has_att ao (ctx.atomWDst ao).1 (ctx.atomWDst ao).2 h2f (Or.inr rfl) with ⟨att, hatt⟩
      exact ⟨⟨(ctx.atomWDst ao).1, (ctx.atomWDst ao).2, att⟩, hatt⟩
  have hle : Fintype.card ctx.AtomWire ≤
      Fintype.card (Σ (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool), ctx.CellAtt v' x') := by
    refine Fintype.card_le_of_injective (fun ao => (hpick ao).choose) fun a₁ a₂ h => ?_
    dsimp only at h
    have h1 := (hpick a₁).choose_spec; have h2 := (hpick a₂).choose_spec
    rw [h] at h1; exact Option.some.inj (h1.symm.trans h2)
  have hcard_rhs : Fintype.card (Σ (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool), ctx.CellAtt v' x') ≤
      (ctx.c_H_res * ctx.r * ctx.H) * 2 ^ ctx.μ_out * (ctx.c_B_res * (ctx.B / ctx.u)) := by
    rw [Fintype.card_sigma]
    calc (∑ v' : Fin (ctx.c_H_res * ctx.r * ctx.H), Fintype.card (Σ x' : Fin ctx.μ_out → Bool, ctx.CellAtt v' x'))
        = ∑ v' : Fin (ctx.c_H_res * ctx.r * ctx.H), ∑ x' : Fin ctx.μ_out → Bool, ctx.cellNumAtt v' x' := by
          refine Finset.sum_congr rfl fun v' _ => ?_; rw [Fintype.card_sigma]; rfl
      _ ≤ ∑ _v' : Fin (ctx.c_H_res * ctx.r * ctx.H), ∑ _x' : Fin ctx.μ_out → Bool, ctx.c_B_res * (ctx.B / ctx.u) :=
          Finset.sum_le_sum fun v' _ => Finset.sum_le_sum fun x' _ => ctx.cellNumAtt_le_of_0u h0u v' x'
      _ = (ctx.c_H_res * ctx.r * ctx.H) * 2 ^ ctx.μ_out * (ctx.c_B_res * (ctx.B / ctx.u)) := by
          simp [Fintype.card_bool, mul_assoc]
  have hpow : ctx.r * 2 ^ ctx.μ_out = 2 ^ ctx.μ := by
    dsimp only [r, μ_out]; rw [← pow_add, Nat.add_sub_of_le ctx.hϱμ]
  calc ctx.numAtomOuter = Fintype.card ctx.AtomWire := rfl
    _ ≤ (ctx.c_H_res * ctx.r * ctx.H) * 2 ^ ctx.μ_out * (ctx.c_B_res * (ctx.B / ctx.u)) := le_trans hle hcard_rhs
    _ = ctx.c_B_res * ctx.c_H_res * (ctx.B / ctx.u) * ctx.H * (ctx.r * 2 ^ ctx.μ_out) := by ring
    _ = ctx.c_B_res * ctx.c_H_res * (ctx.B / ctx.u) * ctx.H * 2 ^ ctx.μ := by rw [hpow]

/-! ## Section 5: Deterministic Wire-Width Bound on `ResetCtx` -/

private noncomputable def isActEdge_out (e' : Fin ctx.E_out) : Bool :=
  !ctx.isFrozen_out (ctx.src_out e') && !ctx.isFrozen_out (ctx.dst_out e')

private noncomputable def X_out : ℕ :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin ctx.E_out => ctx.isActEdge_out e' = true),
    ∑ x' : Fin ctx.μ_out → Bool, ctx.width_out e' x'

private lemma atom_isActEdge_out_iff (ao : ctx.AtomWire) :
    ctx.isActEdge_out (ctx.hostEquiv (ctx.atomWHost ao)) = true ↔ ∀ T, ao ≠ .tethW T := by
  have hsrc : ctx.src_out (ctx.hostEquiv (ctx.atomWHost ao)) = ctx.hostSrc (ctx.atomWHost ao) := by
    dsimp only [src_out]; rw [Equiv.symm_apply_apply]
  have hdst : ctx.dst_out (ctx.hostEquiv (ctx.atomWHost ao)) = ctx.hostDst (ctx.atomWHost ao) := by
    dsimp only [dst_out]; rw [Equiv.symm_apply_apply]
  rw [isActEdge_out, hsrc, hdst, ctx.isActEdge_out_iff]
  constructor
  · intro hnt T hT; subst hT; exact hnt _ rfl
  · exact ctx.atomWHost_ne_tethEdge_of_nonTeth ao

private lemma goodBase_card_le :
    (Fintype.card ctx.GoodBase : ℝ) ≤
      (4 * ((∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool, (ctx.loadNat v x : ℝ)) / (ctx.S_scale : ℝ) + ctx.σ)) /
        ((ctx.F : ℝ) * (ctx.B : ℝ)) := by
  have hnat : Fintype.card ctx.GoodBase ≤ ∑ v : Fin ctx.H, 2 ^ (ctx.μ - ctx.eV v) := by
    let f : ctx.GoodBase → Σ v : Fin ctx.H, Fin (2 ^ ctx.jV v) × (Fin ctx.μ_out → Bool) :=
      fun gb => ⟨gb.1.1, ⟨gb.1.2.1.1, gb.2.2.1⟩, gb.1.2.2⟩
    have hf : Function.Injective f := by
      rintro ⟨⟨v₁, p₁, x₁⟩, h₁⟩ ⟨⟨v₂, p₂, x₂⟩, h₂⟩ h
      dsimp only [f] at h
      have hv : v₁ = v₂ := congrArg Sigma.fst h
      subst hv
      have hpr := eq_of_heq (Sigma.mk.inj h).2
      have hp1 : p₁ = p₂ := Fin.ext (congrArg (fun z => z.1.1) hpr)
      have hx1 : x₁ = x₂ := congrArg Prod.snd hpr
      subst hp1; subst hx1; rfl
    calc Fintype.card ctx.GoodBase
        ≤ Fintype.card (Σ v : Fin ctx.H, Fin (2 ^ ctx.jV v) × (Fin ctx.μ_out → Bool)) := Fintype.card_le_of_injective f hf
      _ = ∑ v : Fin ctx.H, 2 ^ ctx.jV v * 2 ^ ctx.μ_out := by
          rw [Fintype.card_sigma]; refine Finset.sum_congr rfl fun v _ => ?_
          simp [Fintype.card_prod, Fintype.card_bool]
      _ = ∑ v : Fin ctx.H, 2 ^ (ctx.μ - ctx.eV v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← pow_add]; congr 1
          have hle := (ctx.heV_bounds v).2; have hμ := ctx.hϱμ; dsimp only [jV, μ_out]; omega
  have hsum_eq : ((∑ v : Fin ctx.H, 2 ^ (ctx.μ - ctx.eV v) : ℕ) : ℝ) =
      ∑ v : Fin ctx.H, (2 ^ ctx.μ : ℝ) / ((2 ^ ctx.eV v : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    have he : ctx.eV v ≤ ctx.μ := le_trans (ctx.heV_bounds v).2 ctx.hϱμ
    have hpos : (0 : ℝ) < ((2 ^ ctx.eV v : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    rw [eq_div_iff (ne_of_gt hpos)]
    have hpow : 2 ^ (ctx.μ - ctx.eV v) * 2 ^ ctx.eV v = 2 ^ ctx.μ := by
      rw [← pow_add, Nat.sub_add_cancel he]
    exact_mod_cast hpow
  have hσ0 : 0 ≤ ctx.σ := le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ctx.hσ
  have hFB0 : (0 : ℝ) < (ctx.F : ℝ) * (ctx.B : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) (Nat.cast_pos.mpr (lt_of_lt_of_le ctx.hu1 ctx.huB))
  have hcard_le : (Fintype.card ctx.GoodBase : ℝ) ≤ ∑ v : Fin ctx.H, (2 ^ ctx.μ : ℝ) / ((2 ^ ctx.eV v : ℕ) : ℝ) := by
    rw [← hsum_eq]; exact_mod_cast hnat
  refine le_trans hcard_le (le_trans ctx.hBaseCount ?_)
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hFB0)

private lemma actUnit_card_mul_u_le :
    (Fintype.card ctx.ActUnit * ctx.u : ℝ) ≤
      (∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool, (ctx.loadNat v x : ℝ)) / (ctx.S_scale : ℝ) := by
  have hsum_act : Fintype.card ctx.ActUnit * ctx.u =
      ∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
        ∑ x : Fin ctx.μ → Bool, ctx.width e x := by
    have h1 : Fintype.card ctx.ActUnit =
        ∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
          ∑ x : Fin ctx.μ → Bool, ctx.width e x / ctx.u := by
      let equiv : ctx.ActUnit ≃ Σ e : { e : Fin ctx.E // ctx.isActEdge e = true },
          Σ x : Fin ctx.μ → Bool, Fin (ctx.width e.1 x / ctx.u) :=
        { toFun := fun U => ⟨⟨U.1.1, U.2.1⟩, U.1.2.1, ⟨U.1.2.2.1, U.2.2⟩⟩
          invFun := fun s => ⟨(s.1.1, s.2.1, ⟨s.2.2.1, lt_of_lt_of_le s.2.2.2 (by
            have hle : ctx.width s.1.1 s.2.1 ≤ ctx.B := by
              have hact := ctx.hActLoad (ctx.src s.1.1) s.2.1 (by have := s.1.2; dsimp only [isActEdge] at this; simpa using (Bool.and_eq_true _ _ |>.mp this).1)
              have hwle : ctx.width s.1.1 s.2.1 ≤ ∑ e ∈ Finset.univ.filter (fun e => ctx.src e = ctx.src s.1.1), ctx.width e s.2.1 :=
                Finset.single_le_sum (f := fun e => ctx.width e s.2.1) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
              have hcap := ctx.hLoadCap (ctx.src s.1.1) s.2.1
              have h1 : ctx.S_scale * ctx.width s.1.1 s.2.1 ≤ ctx.S_scale * ctx.B :=
                le_trans (Nat.mul_le_mul_left _ (le_trans hwle (Nat.le_add_right _ _))) (le_trans hact hcap)
              exact Nat.le_of_mul_le_mul_left h1 ctx.hS1
            exact le_trans (Nat.div_le_self _ _) hle)⟩), s.1.2, s.2.2.2⟩
          left_inv := fun U => by apply Subtype.ext; rfl
          right_inv := fun s => by rcases s with ⟨⟨e, he⟩, x, ⟨ch, hch⟩⟩; rfl }
      rw [Fintype.card_congr equiv, Fintype.card_sigma]
      have hstep : (∑ e : { e : Fin ctx.E // ctx.isActEdge e = true },
            Fintype.card (Σ x : Fin ctx.μ → Bool, Fin (ctx.width e.1 x / ctx.u))) =
          ∑ e : { e : Fin ctx.E // ctx.isActEdge e = true }, ∑ x : Fin ctx.μ → Bool, ctx.width e.1 x / ctx.u := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.card_sigma]; refine Finset.sum_congr rfl fun x _ => Fintype.card_fin _
      rw [hstep]
      exact (Finset.sum_subtype (Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true))
        (fun _ => by simp) (fun e => ∑ x : Fin ctx.μ → Bool, ctx.width e x / ctx.u)).symm
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Nat.div_mul_cancel (ctx.hDiv e x (Finset.mem_filter.mp he).2)
  have hnat : ctx.S_scale * (Fintype.card ctx.ActUnit * ctx.u) ≤
      ∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool, ctx.loadNat v x := by
    rw [hsum_act]
    have hre : (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
          ∑ x : Fin ctx.μ → Bool, ctx.width e x) ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          ∑ x : Fin ctx.μ → Bool,
            ((∑ e ∈ Finset.univ.filter (fun e => ctx.src e = v), ctx.width e x) +
             (∑ e ∈ Finset.univ.filter (fun e => ctx.dst e = v), ctx.width e (xorVec x (ctx.shift e)))) := by
      have hpart : (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
            ∑ x : Fin ctx.μ → Bool, ctx.width e x) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
            ∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true ∧ ctx.src e = v),
              ∑ x : Fin ctx.μ → Bool, ctx.width e x := by
        have hfb : ∀ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
            ctx.src e ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false) := by
          intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          dsimp only [isActEdge] at he; simpa using (Bool.and_eq_true _ _ |>.mp he).1
        symm
        calc (∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
              ∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true ∧ ctx.src e = v),
                ∑ x : Fin ctx.μ → Bool, ctx.width e x)
            = ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
                ∑ e ∈ (Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true)).filter (fun e => ctx.src e = v),
                  ∑ x : Fin ctx.μ → Bool, ctx.width e x := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ fun _ _ => rfl
              ext e; simp
          _ = ∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
                ∑ x : Fin ctx.μ → Bool, ctx.width e x :=
              Finset.sum_fiberwise_of_maps_to hfb _
      rw [hpart]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => le_trans (Finset.sum_le_sum_of_subset ?_) (Nat.le_add_right _ _)
      intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.2
    calc ctx.S_scale * (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
            ∑ x : Fin ctx.μ → Bool, ctx.width e x)
        ≤ ctx.S_scale * ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
            ∑ x : Fin ctx.μ → Bool,
              ((∑ e ∈ Finset.univ.filter (fun e => ctx.src e = v), ctx.width e x) +
               (∑ e ∈ Finset.univ.filter (fun e => ctx.dst e = v), ctx.width e (xorVec x (ctx.shift e)))) :=
          Nat.mul_le_mul_left _ hre
      _ = ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
            ∑ x : Fin ctx.μ → Bool,
              ctx.S_scale * ((∑ e ∈ Finset.univ.filter (fun e => ctx.src e = v), ctx.width e x) +
                (∑ e ∈ Finset.univ.filter (fun e => ctx.dst e = v), ctx.width e (xorVec x (ctx.shift e)))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
            ∑ x : Fin ctx.μ → Bool, ctx.loadNat v x :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun x _ => ctx.hActLoad v x (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool, ctx.loadNat v x :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hSpos : (0 : ℝ) < (ctx.S_scale : ℝ) := by exact_mod_cast ctx.hS1
  rw [le_div_iff₀ hSpos]
  have hnatR : (ctx.S_scale : ℝ) * (Fintype.card ctx.ActUnit * ctx.u : ℝ) ≤
      ∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool, (ctx.loadNat v x : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma unitStep_nonGG_card_le (bSrc bDst : Bool) :
    (Finset.univ.filter (fun st : UnitStep ctx.h_bad ctx.h_rc ctx.y =>
      st ≠ .ggCross ∧ unitStepValid bSrc bDst st = true)).card ≤
      ctx.W_det * ((if bSrc then 1 else 0) + (if bDst then 1 else 0)) := by
  have hcount : ∀ f : UnitStep ctx.h_bad ctx.h_rc ctx.y → ℕ,
      (∑ st : UnitStep ctx.h_bad ctx.h_rc ctx.y, f st) =
        f .ggCross + (f (.badRoot false) + f (.badRoot true)) +
        ((∑ l : Fin ctx.h_bad, f (.badTree false l)) + (∑ l : Fin ctx.h_bad, f (.badTree true l))) +
        f .bgCross + f .gbCross + f .bbCross +
        ((∑ l : Fin ctx.h_rc, f (.contLo false l)) + (∑ l : Fin ctx.h_rc, f (.contLo true l))) +
        (f (.contBridge false) + f (.contBridge true)) +
        ((∑ l : Fin ctx.y, f (.contUp false l)) + (∑ l : Fin ctx.y, f (.contUp true l))) +
        (f (.contUpAtt false) + f (.contUpAtt true)) := by
    intro f
    rw [Fintype.sum_equiv (unitStepSumEquiv ctx.h_bad ctx.h_rc ctx.y) f
        (fun s => f ((unitStepSumEquiv ctx.h_bad ctx.h_rc ctx.y).symm s))
        (fun st => by simp [Equiv.symm_apply_apply])]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, Fintype.sum_prod_type,
      unitStepSumEquiv, Equiv.coe_fn_symm_mk]
    ring
  rw [Finset.card_filter, hcount]
  cases bSrc <;> cases bDst <;>
    simp only [unitStepValid, ne_eq, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
      and_true, and_false, not_false_eq_true,
      reduceCtorEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero] <;>
    (dsimp only [W_det, WDetOf, h_bad, h_rc, y]; omega)

private lemma badUnit_sum_le_badLoad :
    ctx.S_scale * (∑ U : ctx.ActUnit,
      ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u) ≤
      ctx.badLoadNat := by
  have hsplit : (∑ U : ctx.ActUnit,
        ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
        ∑ x : Fin ctx.μ → Bool, if ctx.isBad (ctx.src e) (ctx.bxOf x >>> ctx.eV (ctx.src e)) then ctx.width e x else 0) +
      (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
        ∑ x : Fin ctx.μ → Bool, if ctx.isBad (ctx.dst e) (ctx.bxOf (xorVec x (ctx.shift e)) >>> ctx.eV (ctx.dst e)) then ctx.width e x else 0) := by
    have hU : ∀ (p : Fin ctx.E → (Fin ctx.μ → Bool) → Bool),
        (∑ U : ctx.ActUnit, (if p U.1.1 U.1.2.1 then 1 else 0) * ctx.u) =
          ∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
            ∑ x : Fin ctx.μ → Bool, if p e x then ctx.width e x else 0 := by
      intro p
      let equiv : ctx.ActUnit ≃ Σ e : { e : Fin ctx.E // ctx.isActEdge e = true },
          Σ x : Fin ctx.μ → Bool, Fin (ctx.width e.1 x / ctx.u) :=
        { toFun := fun U => ⟨⟨U.1.1, U.2.1⟩, U.1.2.1, ⟨U.1.2.2.1, U.2.2⟩⟩
          invFun := fun s => ⟨(s.1.1, s.2.1, ⟨s.2.2.1, lt_of_lt_of_le s.2.2.2 (by
            have hle : ctx.width s.1.1 s.2.1 ≤ ctx.B := by
              have hact := ctx.hActLoad (ctx.src s.1.1) s.2.1 (by have := s.1.2; dsimp only [isActEdge] at this; simpa using (Bool.and_eq_true _ _ |>.mp this).1)
              have hwle : ctx.width s.1.1 s.2.1 ≤ ∑ e ∈ Finset.univ.filter (fun e => ctx.src e = ctx.src s.1.1), ctx.width e s.2.1 :=
                Finset.single_le_sum (f := fun e => ctx.width e s.2.1) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
              have hcap := ctx.hLoadCap (ctx.src s.1.1) s.2.1
              have h1 : ctx.S_scale * ctx.width s.1.1 s.2.1 ≤ ctx.S_scale * ctx.B :=
                le_trans (Nat.mul_le_mul_left _ (le_trans hwle (Nat.le_add_right _ _))) (le_trans hact hcap)
              exact Nat.le_of_mul_le_mul_left h1 ctx.hS1
            exact le_trans (Nat.div_le_self _ _) hle)⟩), s.1.2, s.2.2.2⟩
          left_inv := fun U => by apply Subtype.ext; rfl
          right_inv := fun s => by rcases s with ⟨⟨e, he⟩, x, ⟨ch, hch⟩⟩; rfl }
      refine (Fintype.sum_equiv equiv _
        (fun s => (if p s.1.1 s.2.1 then 1 else 0) * ctx.u) (fun _ => rfl)).trans ?_
      rw [Fintype.sum_sigma]
      have hsub : (∑ e : { e : Fin ctx.E // ctx.isActEdge e = true },
            ∑ s : (Σ x : Fin ctx.μ → Bool, Fin (ctx.width e.1 x / ctx.u)),
              (if p e.1 s.1 then 1 else 0) * ctx.u) =
          ∑ e : { e : Fin ctx.E // ctx.isActEdge e = true },
            ∑ x : Fin ctx.μ → Bool, if p e.1 x then ctx.width e.1 x else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        rw [Finset.sum_const ((if p e.1 x = true then 1 else 0) * ctx.u), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        by_cases hp : p e.1 x = true
        · rw [if_pos hp, if_pos hp, one_mul, Nat.div_mul_cancel (ctx.hDiv e.1 x e.2)]
        · rw [if_neg hp, if_neg hp]; simp
      exact hsub.trans (Finset.sum_subtype (Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true))
        (fun _ => by simp) (fun e => ∑ x : Fin ctx.μ → Bool, if p e x then ctx.width e x else 0)).symm
    have hadd : (∑ U : ctx.ActUnit, ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u) =
        (∑ U : ctx.ActUnit, (if ctx.uIsBad U false then 1 else 0) * ctx.u) +
        (∑ U : ctx.ActUnit, (if ctx.uIsBad U true then 1 else 0) * ctx.u) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun U _ => Nat.add_mul _ _ _
    rw [hadd]
    exact congrArg₂ (· + ·)
      (hU (fun e x => ctx.isBad (ctx.src e) (ctx.bxOf x >>> ctx.eV (ctx.src e))))
      (hU (fun e x => ctx.isBad (ctx.dst e) (ctx.bxOf (xorVec x (ctx.shift e)) >>> ctx.eV (ctx.dst e))))
  have hdst_shift : (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
        ∑ x : Fin ctx.μ → Bool, if ctx.isBad (ctx.dst e) (ctx.bxOf (xorVec x (ctx.shift e)) >>> ctx.eV (ctx.dst e)) then ctx.width e x else 0) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
        ∑ x : Fin ctx.μ → Bool, if ctx.isBad (ctx.dst e) (ctx.bxOf x >>> ctx.eV (ctx.dst e)) then ctx.width e (xorVec x (ctx.shift e)) else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    let xorEqv : (Fin ctx.μ → Bool) ≃ (Fin ctx.μ → Bool) :=
      { toFun := fun x => xorVec x (ctx.shift e)
        invFun := fun x => xorVec x (ctx.shift e)
        left_inv := fun x => xorVec_invol x (ctx.shift e)
        right_inv := fun x => xorVec_invol x (ctx.shift e) }
    refine Fintype.sum_equiv xorEqv _ _ fun x => ?_
    change (if ctx.isBad (ctx.dst e) (ctx.bxOf (xorVec x (ctx.shift e)) >>> ctx.eV (ctx.dst e)) then ctx.width e x else 0) =
      (if ctx.isBad (ctx.dst e) (ctx.bxOf (xorVec x (ctx.shift e)) >>> ctx.eV (ctx.dst e)) then ctx.width e (xorVec (xorVec x (ctx.shift e)) (ctx.shift e)) else 0)
    rw [xorVec_invol]
  have hgroup : ∀ (endpt : Fin ctx.E → Fin ctx.H) (w : Fin ctx.E → (Fin ctx.μ → Bool) → ℕ)
      (hend_nf : ∀ e, ctx.isActEdge e = true → ctx.isFrozen (endpt e) = false),
      (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
        ∑ x : Fin ctx.μ → Bool, if ctx.isBad (endpt e) (ctx.bxOf x >>> ctx.eV (endpt e)) then w e x else 0) ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
        ∑ x : Fin ctx.μ → Bool,
          if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) then
            ∑ e ∈ Finset.univ.filter (fun e => endpt e = v), w e x
          else 0 := by
    intro endpt w hend_nf
    have hpart : (∑ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
          ∑ x : Fin ctx.μ → Bool, if ctx.isBad (endpt e) (ctx.bxOf x >>> ctx.eV (endpt e)) then w e x else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          ∑ e ∈ (Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true)).filter (fun e => endpt e = v),
            ∑ x : Fin ctx.μ → Bool, if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) then w e x else 0 := by
      have hmaps : ∀ e ∈ Finset.univ.filter (fun e : Fin ctx.E => ctx.isActEdge e = true),
          endpt e ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false) := by
        intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hend_nf e (Finset.mem_filter.mp he).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hpart]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hb : ctx.isBad v (ctx.bxOf x >>> ctx.eV v) = true
    · simp only [if_pos hb]
      refine Finset.sum_le_sum_of_subset ?_
      intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.2
    · simp [if_neg hb]
  have h1 := hgroup ctx.src (fun e x => ctx.width e x) (fun e he => by
    dsimp only [isActEdge] at he; simpa using (Bool.and_eq_true _ _ |>.mp he).1)
  have h2 := hgroup ctx.dst (fun e x => ctx.width e (xorVec x (ctx.shift e))) (fun e he => by
    dsimp only [isActEdge] at he; simpa using (Bool.and_eq_true _ _ |>.mp he).2)
  have hsum_le : (∑ U : ctx.ActUnit,
        ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u) ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
        ∑ x : Fin ctx.μ → Bool,
          if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) then
            ((∑ e ∈ Finset.univ.filter (fun e => ctx.src e = v), ctx.width e x) +
             (∑ e ∈ Finset.univ.filter (fun e => ctx.dst e = v), ctx.width e (xorVec x (ctx.shift e))))
          else 0 := by
    rw [hsplit, hdst_shift]
    refine le_trans (Nat.add_le_add h1 h2) ?_
    rw [← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hb : ctx.isBad v (ctx.bxOf x >>> ctx.eV v) = true <;> simp [hb]
  have hbad_eq : ctx.badLoadNat =
      ∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool,
        if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) then ctx.loadNat v x else 0 := by
    rw [ctx.hBadLoad_def]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [bitsToNat_equiv_sum]
    have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin (2 ^ ctx.μ))),
        (⟨ctx.θ x.1 >>> ctx.eV v, by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ctx.hθ_lt x) (by
            rw [← pow_add, Nat.add_sub_of_le (le_trans (ctx.heV_bounds v).2 ctx.hϱμ)]))⟩ : Fin (2 ^ (ctx.μ - ctx.eV v))) ∈ Finset.univ :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hb : ctx.isBad v p.1 = true
    · rw [if_pos hb]
      have hfil : Finset.univ.filter (fun x : Fin (2 ^ ctx.μ) =>
            (⟨ctx.θ x.1 >>> ctx.eV v, by
              rw [Nat.shiftRight_eq_div_pow]
              exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ctx.hθ_lt x) (by
                rw [← pow_add, Nat.add_sub_of_le (le_trans (ctx.heV_bounds v).2 ctx.hϱμ)]))⟩ : Fin (2 ^ (ctx.μ - ctx.eV v))) = p) =
          Finset.univ.filter (fun x : Fin (2 ^ ctx.μ) => ctx.θ x.1 >>> ctx.eV v = p.1) := by
        ext x; simp [Fin.ext_iff]
      rw [hfil]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hbx : ctx.bxOf (natToBits x.1) = ctx.θ x.1 := by dsimp only [bxOf]; rw [bitsToNat_natToBits x.2]
      rw [hbx, (Finset.mem_filter.mp hx).2, if_pos hb]
    · rw [if_neg hb]; symm
      refine Finset.sum_eq_zero fun x hx => ?_
      have hbx : ctx.bxOf (natToBits x.1) = ctx.θ x.1 := by dsimp only [bxOf]; rw [bitsToNat_natToBits x.2]
      have hp : ctx.θ x.1 >>> ctx.eV v = p.1 := congrArg Fin.val (Finset.mem_filter.mp hx).2
      rw [hbx, hp, if_neg hb]
  rw [hbad_eq]
  calc ctx.S_scale * (∑ U : ctx.ActUnit,
          ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u)
      ≤ ctx.S_scale * ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          ∑ x : Fin ctx.μ → Bool,
            if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) then
              ((∑ e ∈ Finset.univ.filter (fun e => ctx.src e = v), ctx.width e x) +
               (∑ e ∈ Finset.univ.filter (fun e => ctx.dst e = v), ctx.width e (xorVec x (ctx.shift e))))
            else 0 := Nat.mul_le_mul_left _ hsum_le
    _ = ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          ∑ x : Fin ctx.μ → Bool,
            if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) then
              ctx.S_scale * ((∑ e ∈ Finset.univ.filter (fun e => ctx.src e = v), ctx.width e x) +
               (∑ e ∈ Finset.univ.filter (fun e => ctx.dst e = v), ctx.width e (xorVec x (ctx.shift e))))
            else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          ∑ x : Fin ctx.μ → Bool,
            if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) then ctx.loadNat v x else 0 := by
        refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact ctx.hActLoad v x (Finset.mem_filter.mp hv).2
        · exact le_rfl
    _ ≤ ∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool,
          if ctx.isBad v (ctx.bxOf x >>> ctx.eV v) then ctx.loadNat v x else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private def nonTethWeight {G O U T : Type} {Y L w₀ h_row : ℕ} (u : ℕ) :
    AtomWireRaw G O U T Y L w₀ h_row → ℕ
  | .tethW _ => 0
  | _ => u

private lemma atomWireRaw_sum_nonTeth {G O U T : Type} [Fintype G] [Fintype O] [Fintype U] [Fintype T]
    (Y L w₀ h_row u : ℕ) :
    (∑ ao : AtomWireRaw G O U T Y L w₀ h_row, nonTethWeight u ao) =
      Fintype.card G * (2 * (h_row + 2)) * (L * Y * w₀ * u) +
      Fintype.card G * L * Fintype.card O * u +
      Fintype.card U * u := by
  rw [Fintype.sum_equiv (atomWireRawSumEquiv G O U T Y L w₀ h_row) (nonTethWeight u)
      (fun s => nonTethWeight u ((atomWireRawSumEquiv G O U T Y L w₀ h_row).symm s))
      (fun ao => by simp [Equiv.symm_apply_apply])]
  simp only [Fintype.sum_sum_type, atomWireRawSumEquiv, Equiv.coe_fn_symm_mk, nonTethWeight,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private lemma X_out_le_det :
    (ctx.X_out : ℝ) ≤
      (44 * ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ + 88 * ((ctx.h_row + 2 : ℕ) : ℝ) + 1) *
        (((∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool, (ctx.loadNat v x : ℝ)) / (ctx.S_scale : ℝ)) + ctx.σ) +
      (ctx.W_det : ℝ) * ((ctx.badLoadNat : ℝ) / (ctx.S_scale : ℝ)) := by
  let M_real : ℝ := (∑ v : Fin ctx.H, ∑ x : Fin ctx.μ → Bool, (ctx.loadNat v x : ℝ)) / (ctx.S_scale : ℝ)
  have hX_sum : ctx.X_out = ∑ ao : ctx.AtomWire,
      if ctx.isActEdge_out (ctx.hostEquiv (ctx.atomWHost ao)) = true then ctx.atomWWidth ao else 0 := by
    unfold X_out
    have hrew : (∑ e' ∈ Finset.univ.filter (fun e' : Fin ctx.E_out => ctx.isActEdge_out e' = true),
          ∑ x' : Fin ctx.μ_out → Bool, ctx.width_out e' x') =
        ∑ p : Fin ctx.E_out × (Fin ctx.μ_out → Bool),
          ∑ ao ∈ Finset.univ.filter (fun ao : ctx.AtomWire =>
              (ctx.hostEquiv (ctx.atomWHost ao), (ctx.atomWSrc ao).2) = p),
            if ctx.isActEdge_out (ctx.hostEquiv (ctx.atomWHost ao)) = true then ctx.atomWWidth ao else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e' _ => ?_
      by_cases ha : ctx.isActEdge_out e' = true
      · rw [if_pos ha]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [ctx.width_out_eq_sum_atom e' x', Finset.sum_filter, Finset.sum_filter]
        refine Fintype.sum_equiv ctx.atomEquiv.symm _ _ fun ao => ?_
        have hmem : (ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) = e' ∧ (ctx.atomWSrc (ctx.atomEquiv.symm ao)).2 = x') ↔
            (ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)), (ctx.atomWSrc (ctx.atomEquiv.symm ao)).2) = (e', x') := by
          simp [Prod.ext_iff]
        by_cases hm : ctx.hostEquiv (ctx.atomWHost (ctx.atomEquiv.symm ao)) = e' ∧ (ctx.atomWSrc (ctx.atomEquiv.symm ao)).2 = x'
        · rw [if_pos hm, if_pos (hmem.mp hm), if_pos (hm.1.symm ▸ ha)]
        · rw [if_neg hm, if_neg (fun h => hm (hmem.mpr h))]
      · rw [if_neg ha]; symm
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun ao hao => ?_
        have heq : ctx.hostEquiv (ctx.atomWHost ao) = e' := congrArg Prod.fst (Finset.mem_filter.mp hao).2
        rw [heq, if_neg ha]
    rw [hrew]
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun ao : ctx.AtomWire => (ctx.hostEquiv (ctx.atomWHost ao), (ctx.atomWSrc ao).2))
      (fun _ _ => Finset.mem_univ _) _
  have hX_split : ctx.X_out =
      Fintype.card ctx.GoodBase * (2 * (ctx.h_row + 2)) * (ctx.L_slices * ctx.Y * ctx.w₀ * ctx.u) +
      Fintype.card ctx.GoodBase * ctx.L_slices * Fintype.card ctx.OuterRotInt * ctx.u +
      Fintype.card ctx.UnitWireData * ctx.u := by
    rw [hX_sum]
    have hwt : ∀ ao : ctx.AtomWire,
        (if ctx.isActEdge_out (ctx.hostEquiv (ctx.atomWHost ao)) = true then ctx.atomWWidth ao else 0) =
          nonTethWeight ctx.u ao := by
      intro ao
      by_cases hT : ∃ T, ao = .tethW T
      · rcases hT with ⟨T, rfl⟩
        have hf : ¬(ctx.isActEdge_out (ctx.hostEquiv (ctx.atomWHost (.tethW T))) = true) := by
          rw [ctx.atom_isActEdge_out_iff]; intro h; exact h T rfl
        rw [if_neg hf]; rfl
      · have hnt : ∀ T, ao ≠ .tethW T := fun T h => hT ⟨T, h⟩
        have ht : ctx.isActEdge_out (ctx.hostEquiv (ctx.atomWHost ao)) = true :=
          (ctx.atom_isActEdge_out_iff ao).mpr hnt
        rw [if_pos ht]; cases ao with | tethW T => exact absurd rfl (hnt T) | _ => rfl
    simp_rw [hwt]
    exact atomWireRaw_sum_nonTeth (G := ctx.GoodBase) (O := ctx.OuterRotInt)
      (U := ctx.UnitWireData) (T := ctx.TethInst) ctx.Y ctx.L_slices ctx.w₀ ctx.h_row ctx.u
  have hUnit_le : Fintype.card ctx.UnitWireData * ctx.u ≤
      Fintype.card ctx.ActUnit * ctx.u +
      ctx.W_det * (∑ U : ctx.ActUnit,
        ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u) := by
    have hcard : Fintype.card ctx.UnitWireData =
        ∑ U : ctx.ActUnit,
          (Finset.univ.filter (fun st : UnitStep ctx.h_bad ctx.h_rc ctx.y =>
            unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true)).card := by
      let eqv : ctx.UnitWireData ≃ Σ U : ctx.ActUnit,
          { st : UnitStep ctx.h_bad ctx.h_rc ctx.y // unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true } :=
        { toFun := fun d => ⟨d.1.1, ⟨d.1.2, d.2⟩⟩
          invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
          left_inv := fun d => by apply Subtype.ext; rfl
          right_inv := fun s => by rfl }
      rw [Fintype.card_congr eqv, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun U _ => Fintype.card_subtype _
    have hstep_le : ∀ U : ctx.ActUnit,
        (Finset.univ.filter (fun st : UnitStep ctx.h_bad ctx.h_rc ctx.y =>
          unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true)).card ≤
        1 + ctx.W_det * ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) := by
      intro U
      have hsub : Finset.univ.filter (fun st : UnitStep ctx.h_bad ctx.h_rc ctx.y =>
            unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true) ⊆
          insert .ggCross (Finset.univ.filter (fun st : UnitStep ctx.h_bad ctx.h_rc ctx.y =>
            st ≠ .ggCross ∧ unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true)) := by
        intro st hst; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hst ⊢
        by_cases hg : st = .ggCross
        · exact Or.inl hg
        · exact Or.inr ⟨hg, hst⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by
        have := ctx.unitStep_nonGG_card_le (ctx.uIsBad U false) (ctx.uIsBad U true); omega))
    calc Fintype.card ctx.UnitWireData * ctx.u
        = (∑ U : ctx.ActUnit,
            (Finset.univ.filter (fun st : UnitStep ctx.h_bad ctx.h_rc ctx.y =>
              unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true)).card) * ctx.u := by rw [hcard]
      _ ≤ (∑ U : ctx.ActUnit,
            (1 + ctx.W_det * ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)))) * ctx.u :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum fun U _ => hstep_le U)
      _ = Fintype.card ctx.ActUnit * ctx.u +
          ctx.W_det * (∑ U : ctx.ActUnit,
            ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
              ← Finset.mul_sum, Nat.add_mul, Nat.mul_assoc, Finset.sum_mul]
  have hFB_pos : (0 : ℝ) < (ctx.F : ℝ) * (ctx.B : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) (Nat.cast_pos.mpr (lt_of_lt_of_le ctx.hu1 ctx.huB))
  have hσ0 : 0 ≤ ctx.σ := le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ctx.hσ
  have hM0 : 0 ≤ M_real := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hMσ0 : 0 ≤ M_real + ctx.σ := add_nonneg hM0 hσ0
  have hGB := ctx.goodBase_card_le
  have hL : (ctx.L_slices : ℝ) * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.u : ℝ) ≤ 11 * (ctx.F : ℝ) * (ctx.B : ℝ) := by
    have h := ctx.hL_bound
    exact_mod_cast h
  have hLYwu0 : 0 ≤ (ctx.L_slices : ℝ) * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.u : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hTerm1 : ((Fintype.card ctx.GoodBase * (2 * (ctx.h_row + 2)) * (ctx.L_slices * ctx.Y * ctx.w₀ * ctx.u) : ℕ) : ℝ) ≤
      88 * ((ctx.h_row + 2 : ℕ) : ℝ) * (M_real + ctx.σ) := by
    have hcast : ((Fintype.card ctx.GoodBase * (2 * (ctx.h_row + 2)) * (ctx.L_slices * ctx.Y * ctx.w₀ * ctx.u) : ℕ) : ℝ) =
        (Fintype.card ctx.GoodBase : ℝ) * (2 * ((ctx.h_row + 2 : ℕ) : ℝ)) *
          ((ctx.L_slices : ℝ) * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.u : ℝ)) := by push_cast; ring
    rw [hcast]
    have hnonneg : 0 ≤ (2 * ((ctx.h_row + 2 : ℕ) : ℝ)) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hdiv0 : 0 ≤ (4 * (M_real + ctx.σ)) / ((ctx.F : ℝ) * (ctx.B : ℝ)) :=
      div_nonneg (mul_nonneg (by norm_num) hMσ0) (le_of_lt hFB_pos)
    have h1 : (Fintype.card ctx.GoodBase : ℝ) * (2 * ((ctx.h_row + 2 : ℕ) : ℝ)) *
        ((ctx.L_slices : ℝ) * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.u : ℝ)) ≤
        ((4 * (M_real + ctx.σ)) / ((ctx.F : ℝ) * (ctx.B : ℝ))) * (2 * ((ctx.h_row + 2 : ℕ) : ℝ)) *
          (11 * (ctx.F : ℝ) * (ctx.B : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGB hnonneg) hLYwu0)
        (mul_le_mul_of_nonneg_left hL (mul_nonneg hdiv0 hnonneg))
    have h2 : ((4 * (M_real + ctx.σ)) / ((ctx.F : ℝ) * (ctx.B : ℝ))) * (2 * ((ctx.h_row + 2 : ℕ) : ℝ)) *
        (11 * (ctx.F : ℝ) * (ctx.B : ℝ)) = 88 * ((ctx.h_row + 2 : ℕ) : ℝ) * (M_real + ctx.σ) := by
      have hne : (ctx.F : ℝ) * (ctx.B : ℝ) ≠ 0 := ne_of_gt hFB_pos
      calc _ = ((4 * (M_real + ctx.σ)) / ((ctx.F : ℝ) * (ctx.B : ℝ)) * ((ctx.F : ℝ) * (ctx.B : ℝ))) *
          (22 * ((ctx.h_row + 2 : ℕ) : ℝ)) := by ring
        _ = (4 * (M_real + ctx.σ)) * (22 * ((ctx.h_row + 2 : ℕ) : ℝ)) := by rw [div_mul_cancel₀ _ hne]
        _ = _ := by ring
    linarith
  have hRot_le : (Fintype.card ctx.OuterRotInt : ℝ) ≤ ctx.C_rot * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.y : ℝ) ^ ctx.ζ := by
    have h1 : Fintype.card ctx.OuterRotInt ≤ ctx.ℛ.size := by
      calc Fintype.card ctx.OuterRotInt ≤ Fintype.card (Fin ctx.ℛ.numIntEdges) := Fintype.card_subtype_le _
        _ = ctx.ℛ.numIntEdges := Fintype.card_fin _
        _ ≤ ctx.ℛ.size := by unfold TensorNet.size; omega
    exact le_trans (by exact_mod_cast h1) ctx.hℛ_size
  have hTerm2 : ((Fintype.card ctx.GoodBase * ctx.L_slices * Fintype.card ctx.OuterRotInt * ctx.u : ℕ) : ℝ) ≤
      44 * ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ * (M_real + ctx.σ) := by
    have hcast : ((Fintype.card ctx.GoodBase * ctx.L_slices * Fintype.card ctx.OuterRotInt * ctx.u : ℕ) : ℝ) =
        (Fintype.card ctx.GoodBase : ℝ) * (ctx.L_slices : ℝ) * (Fintype.card ctx.OuterRotInt : ℝ) * (ctx.u : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hy0 : (0 : ℝ) ≤ (ctx.y : ℝ) ^ ctx.ζ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hCy0 : 0 ≤ ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ := mul_nonneg (le_of_lt ctx.hC_rot) hy0
    have hdiv0 : 0 ≤ (4 * (M_real + ctx.σ)) / ((ctx.F : ℝ) * (ctx.B : ℝ)) :=
      div_nonneg (mul_nonneg (by norm_num) hMσ0) (le_of_lt hFB_pos)
    have hstep1 : (Fintype.card ctx.GoodBase : ℝ) * (ctx.L_slices : ℝ) * (Fintype.card ctx.OuterRotInt : ℝ) * (ctx.u : ℝ) ≤
        (Fintype.card ctx.GoodBase : ℝ) * (ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ) *
          ((ctx.L_slices : ℝ) * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.u : ℝ)) := by
      have hrw : (Fintype.card ctx.GoodBase : ℝ) * (ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ) *
          ((ctx.L_slices : ℝ) * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.u : ℝ)) =
          (Fintype.card ctx.GoodBase : ℝ) * (ctx.L_slices : ℝ) *
            (ctx.C_rot * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.y : ℝ) ^ ctx.ζ) * (ctx.u : ℝ) := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRot_le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (Nat.cast_nonneg _)
    have hstep2 : (Fintype.card ctx.GoodBase : ℝ) * (ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ) *
        ((ctx.L_slices : ℝ) * (ctx.Y : ℝ) * (ctx.w₀ : ℝ) * (ctx.u : ℝ)) ≤
        ((4 * (M_real + ctx.σ)) / ((ctx.F : ℝ) * (ctx.B : ℝ))) * (ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ) *
          (11 * (ctx.F : ℝ) * (ctx.B : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGB hCy0) hLYwu0)
        (mul_le_mul_of_nonneg_left hL (mul_nonneg hdiv0 hCy0))
    have hstep3 : ((4 * (M_real + ctx.σ)) / ((ctx.F : ℝ) * (ctx.B : ℝ))) * (ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ) *
        (11 * (ctx.F : ℝ) * (ctx.B : ℝ)) = 44 * ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ * (M_real + ctx.σ) := by
      have hne : (ctx.F : ℝ) * (ctx.B : ℝ) ≠ 0 := ne_of_gt hFB_pos
      calc _ = ((4 * (M_real + ctx.σ)) / ((ctx.F : ℝ) * (ctx.B : ℝ)) * ((ctx.F : ℝ) * (ctx.B : ℝ))) *
          (11 * (ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ)) := by ring
        _ = (4 * (M_real + ctx.σ)) * (11 * (ctx.C_rot * (ctx.y : ℝ) ^ ctx.ζ)) := by rw [div_mul_cancel₀ _ hne]
        _ = _ := by ring
    linarith
  have hTerm3 : (Fintype.card ctx.ActUnit * ctx.u : ℝ) ≤ M_real + ctx.σ := by
    linarith [ctx.actUnit_card_mul_u_le]
  have hTerm4 : ((∑ U : ctx.ActUnit,
      ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u : ℕ) : ℝ) ≤
      (ctx.badLoadNat : ℝ) / (ctx.S_scale : ℝ) := by
    have hSpos : (0 : ℝ) < (ctx.S_scale : ℝ) := by exact_mod_cast ctx.hS1
    rw [le_div_iff₀ hSpos]
    have hnatR : (ctx.S_scale : ℝ) * ((∑ U : ctx.ActUnit,
        ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u : ℕ) : ℝ) ≤
        (ctx.badLoadNat : ℝ) := by exact_mod_cast ctx.badUnit_sum_le_badLoad
    linarith
  have hUnitR : ((Fintype.card ctx.UnitWireData * ctx.u : ℕ) : ℝ) ≤
      (M_real + ctx.σ) + (ctx.W_det : ℝ) * ((ctx.badLoadNat : ℝ) / (ctx.S_scale : ℝ)) := by
    have hU' : ((Fintype.card ctx.UnitWireData * ctx.u : ℕ) : ℝ) ≤
        (Fintype.card ctx.ActUnit * ctx.u : ℝ) +
        (ctx.W_det : ℝ) * ((∑ U : ctx.ActUnit,
          ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u : ℕ) : ℝ) := by
      exact_mod_cast hUnit_le
    have hW4 : (ctx.W_det : ℝ) * ((∑ U : ctx.ActUnit,
        ((if ctx.uIsBad U false then 1 else 0) + (if ctx.uIsBad U true then 1 else 0)) * ctx.u : ℕ) : ℝ) ≤
        (ctx.W_det : ℝ) * ((ctx.badLoadNat : ℝ) / (ctx.S_scale : ℝ)) :=
      mul_le_mul_of_nonneg_left hTerm4 (Nat.cast_nonneg _)
    linarith
  have hX_cast : (ctx.X_out : ℝ) =
      ((Fintype.card ctx.GoodBase * (2 * (ctx.h_row + 2)) * (ctx.L_slices * ctx.Y * ctx.w₀ * ctx.u) : ℕ) : ℝ) +
      ((Fintype.card ctx.GoodBase * ctx.L_slices * Fintype.card ctx.OuterRotInt * ctx.u : ℕ) : ℝ) +
      ((Fintype.card ctx.UnitWireData * ctx.u : ℕ) : ℝ) := by
    rw [hX_split]; push_cast; ring
  linarith

/-! ## Section 6a: Exact Auxiliary-Table Evaluation and Rotor Collapse (`hℛ_perm`) -/

private noncomputable def auxTab (t : Fin ctx.numAuxTypes) : (Fin (ctx.auxArity t) → Bool) → k :=
  if h3 : t.1 < 3 then
    if h2 : t.1 = 2 then
      fun x => idWireTab k ctx.u (fun p => x (p.cast
        (((dif_pos h3 : ctx.auxArity t = (if t.1 = 2 then 2 * ctx.u else ctx.u)).trans (if_pos h2)).symm)))
    else if t.1 = 1 then
      fun x => const1Tab k ctx.u (fun p => x (p.cast
        (((dif_pos h3 : ctx.auxArity t = (if t.1 = 2 then 2 * ctx.u else ctx.u)).trans (if_neg h2)).symm)))
    else
      fun x => const0Tab k ctx.u (fun p => x (p.cast
        (((dif_pos h3 : ctx.auxArity t = (if t.1 = 2 then 2 * ctx.u else ctx.u)).trans (if_neg h2)).symm)))
  else
    fun x =>
      let rv : Fin ctx.ℛ.numVerts := ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩
      ∏ q : Fin ctx.u, ctx.ℛ.table rv (fun p : Fin (ctx.ℛ.deg rv) =>
        x (Fin.cast (dif_neg h3 : ctx.auxArity t = ctx.ℛ.deg rv * ctx.u).symm
          ⟨p.1 * ctx.u + q.1,
            Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * ctx.u)) (Nat.succ_mul p.1 ctx.u).symm)
              (Nat.mul_le_mul_right ctx.u p.2)⟩))

private lemma prod_ite_one_zero {ι : Type*} [Fintype ι] {K : Type*} [CommRing K]
    (P : ι → Prop) [DecidablePred P] :
    (∏ i : ι, if P i then (1 : K) else 0) = if ∀ i : ι, P i then 1 else 0 := by
  by_cases h : ∀ i, P i
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (h i)
  · rw [if_neg h]; push Not at h; rcases h with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma map_ite_one_zero {K : Type} [Field K] (ι : k →+* K) (P : Prop) [Decidable P] :
    ι (if P then (1 : k) else 0) = if P then (1 : K) else 0 := by
  by_cases h : P <;> simp [h]

private lemma auxTab_eval_zero {K : Type} [Field K] (ι : k →+* K)
    (t : Fin ctx.numAuxTypes) (ht : t.1 = 0) (f : Fin (ctx.auxArity t) → Bool) :
    ι (ctx.auxTab t f) =
      if ∀ q : Fin ctx.u, f ⟨q.1, by rw [ctx.auxArity_eq_mul]; unfold auxPortCount; rw [dif_pos (by omega), if_neg (by omega)]; simp [q.2]⟩ = false
      then (1 : K) else 0 := by
  unfold auxTab
  rw [dif_pos (by omega : t.1 < 3), dif_neg (by omega : ¬(t.1 = 2)), if_neg (by omega : ¬(t.1 = 1))]
  dsimp only [const0Tab]; rw [map_ite_one_zero]
  exact if_congr (forall_congr' fun q => by rfl) rfl rfl

private lemma auxTab_eval_one {K : Type} [Field K] (ι : k →+* K)
    (t : Fin ctx.numAuxTypes) (ht : t.1 = 1) (f : Fin (ctx.auxArity t) → Bool) :
    ι (ctx.auxTab t f) =
      if ∀ q : Fin ctx.u, f ⟨q.1, by rw [ctx.auxArity_eq_mul]; unfold auxPortCount; rw [dif_pos (by omega), if_neg (by omega)]; simp [q.2]⟩ = true
      then (1 : K) else 0 := by
  unfold auxTab
  rw [dif_pos (by omega : t.1 < 3), dif_neg (by omega : ¬(t.1 = 2)), if_pos ht]
  dsimp only [const1Tab]; rw [map_ite_one_zero]
  exact if_congr (forall_congr' fun q => by rfl) rfl rfl

private lemma auxTab_eval_two {K : Type} [Field K] (ι : k →+* K)
    (t : Fin ctx.numAuxTypes) (ht : t.1 = 2) (f : Fin (ctx.auxArity t) → Bool) :
    ι (ctx.auxTab t f) =
      if ∀ q : Fin ctx.u,
        f ⟨q.1, by rw [ctx.auxArity_eq_mul]; unfold auxPortCount; rw [dif_pos (by omega), if_pos ht]; have := q.2; omega⟩ =
        f ⟨ctx.u + q.1, by rw [ctx.auxArity_eq_mul]; unfold auxPortCount; rw [dif_pos (by omega), if_pos ht]; have := q.2; omega⟩
      then (1 : K) else 0 := by
  unfold auxTab
  rw [dif_pos (by omega : t.1 < 3), dif_pos ht]
  dsimp only [idWireTab]; rw [map_ite_one_zero]
  exact if_congr (forall_congr' fun q => by rfl) rfl rfl

private lemma auxTab_eval_rot {K : Type} [Field K] (ι : k →+* K)
    (rv : Fin ctx.ℛ.numVerts) (t : Fin ctx.numAuxTypes) (ht : t.1 = 3 + rv.1)
    (f : Fin (ctx.auxArity t) → Bool) :
    ι (ctx.auxTab t f) =
      ι (∏ q : Fin ctx.u, ctx.ℛ.table rv fun p : Fin (ctx.ℛ.deg rv) =>
        f ⟨p.1 * ctx.u + q.1, by
          have h1 : p.1 * ctx.u + q.1 < ctx.ℛ.deg rv * ctx.u :=
            Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * ctx.u)) (Nat.succ_mul p.1 ctx.u).symm)
              (Nat.mul_le_mul_right ctx.u p.2)
          have h2 : ctx.auxArity t = ctx.ℛ.deg rv * ctx.u := by
            unfold auxArity; rw [dif_neg (by omega)]
            exact congrArg (· * ctx.u) (congrArg ctx.ℛ.deg (Fin.ext (by dsimp only; omega)))
          omega⟩) := by
  unfold auxTab; rw [dif_neg (by omega : ¬(t.1 < 3))]
  dsimp only
  have hrv : (⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (by omega)) t.2⟩ : Fin ctx.ℛ.numVerts) = rv :=
    Fin.ext (by dsimp only; omega)
  have hgen : ∀ (rv' : Fin ctx.ℛ.numVerts) (hr : rv' = rv)
      (hA : ctx.auxArity t = ctx.ℛ.deg rv' * ctx.u),
      ι (∏ q : Fin ctx.u, ctx.ℛ.table rv' fun p : Fin (ctx.ℛ.deg rv') =>
          f (Fin.cast hA.symm ⟨p.1 * ctx.u + q.1,
            Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * ctx.u)) (Nat.succ_mul p.1 ctx.u).symm)
              (Nat.mul_le_mul_right ctx.u p.2)⟩)) =
      ι (∏ q : Fin ctx.u, ctx.ℛ.table rv fun p : Fin (ctx.ℛ.deg rv) =>
          f ⟨p.1 * ctx.u + q.1, by
            have h1 : p.1 * ctx.u + q.1 < ctx.ℛ.deg rv * ctx.u :=
              Nat.lt_of_lt_of_le
                (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * ctx.u)) (Nat.succ_mul p.1 ctx.u).symm)
                (Nat.mul_le_mul_right ctx.u p.2)
            have hA' : ctx.ℛ.deg rv * ctx.u = ctx.auxArity t := by rw [← hr]; exact hA.symm
            exact Nat.lt_of_lt_of_eq h1 hA'⟩) := by
    rintro _ rfl hA; rfl
  exact hgen _ hrv (dif_neg (by omega))

private def evalSlot {v : Fin ctx.H} {ls : ctx.LSlot} {x' : Fin ctx.μ_out → Bool}
    (intA : ctx.CellIntAt v ls x' → Fin ctx.u → Bool)
    (atomA : (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool)
    (tgt : ctx.AuxTargetAt v ls x') (q : Fin ctx.u) : Bool :=
  match tgt with
  | Sum.inl ib => intA ib q
  | Sum.inr t => atomA t.1 ⟨q.1, by rw [t.2.1]; exact q.2⟩

private noncomputable def evalAuxCellAt (K : Type) [Field K] (ι : k →+* K)
    (atomA : (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool)
    (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool) : K :=
  ∑ intA : ctx.CellIntAt v ls x' → Fin ctx.u → Bool,
    ∏ ax : ctx.CellAuxAt v ls x',
      ι (ctx.auxTab (ctx.cellAuxTypeAt v ls x' ax) fun p =>
        let sl : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) :=
          ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
        ctx.evalSlot intA atomA (ctx.auxSlotTargetAt v ls x' ax sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩)

private lemma cell_aux_sum_eq_at (K : Type) [Field K] (ι : k →+* K)
    (atomA : (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool)
    (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool) :
    let v' := ctx.encPos v ls
    let assign' := concatAssignEquiv (fun a => ctx.hostEquiv (ctx.atomWHost a)) ctx.atomWSrcBlk ctx.atomWWidth atomA
    (∑ intA : (ib : Fin (ctx.cellNumIntBundles v' x')) → Fin (ctx.cellIntBundleWidth v' x' ib) → Bool,
      ∏ a : Fin (ctx.cellNumAux v' x'),
        ι (ctx.auxTab (ctx.cellAuxType v' x' a) fun p =>
          Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v' x' a p)
            (fun q => intA q.1 q.2)
            (fun op => Sum.casesOn (motive := fun _ => Bool) op
              (fun q => assign' q.1 x' q.2.2)
              (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2)))) =
      ctx.evalAuxCellAt K ι atomA v ls x' := by
  intro v' assign'
  have hps : ctx.posEquiv.symm v' = (v, ls) := ctx.posEquiv.symm_apply_apply (v, ls)
  have hgen : ∀ (vl : Fin ctx.H × ctx.LSlot) (hvl : vl = (v, ls))
      (hv' : ctx.encPos vl.1 vl.2 = v'),
      (∑ intA : (ib : Fin (Fintype.card (ctx.CellIntAt vl.1 vl.2 x'))) → Fin ctx.u → Bool,
        ∏ a : Fin (Fintype.card (ctx.CellAuxAt vl.1 vl.2 x')),
          let ax := (Fintype.equivFin (ctx.CellAuxAt vl.1 vl.2 x')).symm a
          ι (ctx.auxTab (ctx.cellAuxTypeAt vl.1 vl.2 x' ax) fun p =>
            let sl : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt vl.1 vl.2 x' ax)) :=
              ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
            Sum.casesOn (motive := fun _ => Bool) (ctx.auxSlotTargetAt vl.1 vl.2 x' ax sl)
              (fun ib => intA (Fintype.equivFin (ctx.CellIntAt vl.1 vl.2 x') ib) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩)
              (fun tgt =>
                let op := ctx.outPortOfAtom v' x' tgt.1 (by
                  rcases tgt.2.2 with hs | hd
                  · exact Or.inl (hs.trans (Prod.ext hv' rfl))
                  · exact Or.inr (hd.trans (Prod.ext hv' rfl))) ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩
                Sum.casesOn (motive := fun _ => Bool) op
                  (fun q => assign' q.1 x' q.2.2)
                  (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2)))) =
        ctx.evalAuxCellAt K ι atomA v ls x' := by
    rintro ⟨v0, ls0⟩ hvl hv'
    rcases Prod.mk.inj hvl with ⟨hv0, hls0⟩
    subst hv0; subst hls0
    let intEqv : ((ib : Fin (Fintype.card (ctx.CellIntAt v0 ls0 x'))) → Fin ctx.u → Bool) ≃
        (ctx.CellIntAt v0 ls0 x' → Fin ctx.u → Bool) :=
      { toFun := fun f ib q => f (Fintype.equivFin (ctx.CellIntAt v0 ls0 x') ib) q
        invFun := fun g ib q => g ((Fintype.equivFin (ctx.CellIntAt v0 ls0 x')).symm ib) q
        left_inv := fun f => by funext ib q; simp [Equiv.apply_symm_apply]
        right_inv := fun g => by funext ib q; simp [Equiv.symm_apply_apply] }
    unfold evalAuxCellAt
    refine Fintype.sum_equiv intEqv _ _ fun intA => ?_
    refine Fintype.prod_equiv (Fintype.equivFin (ctx.CellAuxAt v0 ls0 x')).symm _ _ fun a => ?_
    dsimp only
    congr 1; congr 1; funext p
    dsimp only [evalSlot]
    cases ctx.auxSlotTargetAt v0 ls0 x' ((Fintype.equivFin (ctx.CellAuxAt v0 ls0 x')).symm a) _ with
    | inl ib => rfl
    | inr tgt => exact ctx.eval_outPortOfAtom atomA v' x' tgt.1 _ _
  have hlhs : (∑ intA : (ib : Fin (ctx.cellNumIntBundles v' x')) → Fin (ctx.cellIntBundleWidth v' x' ib) → Bool,
      ∏ a : Fin (ctx.cellNumAux v' x'),
        ι (ctx.auxTab (ctx.cellAuxType v' x' a) fun p =>
          Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v' x' a p)
            (fun q => intA q.1 q.2)
            (fun op => Sum.casesOn (motive := fun _ => Bool) op
              (fun q => assign' q.1 x' q.2.2)
              (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2)))) =
      ∑ intA : (ib : Fin (Fintype.card (ctx.CellIntAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'))) → Fin ctx.u → Bool,
        ∏ a : Fin (Fintype.card (ctx.CellAuxAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x')),
          let ax := (Fintype.equivFin (ctx.CellAuxAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x')).symm a
          ι (ctx.auxTab (ctx.cellAuxTypeAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ax) fun p =>
            let sl : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ax)) :=
              ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
            Sum.casesOn (motive := fun _ => Bool) (ctx.auxSlotTargetAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' ax sl)
              (fun ib => intA (Fintype.equivFin (ctx.CellIntAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x') ib) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩)
              (fun tgt =>
                let op := ctx.outPortOfAtom v' x' tgt.1 (by
                  rcases tgt.2.2 with hs | hd
                  · exact Or.inl (hs.trans (Prod.ext (ctx.posEquiv.apply_symm_apply v') rfl))
                  · exact Or.inr (hd.trans (Prod.ext (ctx.posEquiv.apply_symm_apply v') rfl))) ⟨p.1 % ctx.u, by rw [tgt.2.1]; exact Nat.mod_lt _ ctx.hu1⟩
                Sum.casesOn (motive := fun _ => Bool) op
                  (fun q => assign' q.1 x' q.2.2)
                  (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2))) := by
    refine Finset.sum_congr rfl fun intA _ => Finset.prod_congr rfl fun a _ => ?_
    congr 1; congr 1; funext p
    unfold auxPortWire auxSlotTarget; dsimp only
    rcases ctx.auxSlotTargetAt (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'
        ((Fintype.equivFin (ctx.CellAux v' x')).symm a) _ with ib | ⟨ao, h1, h2⟩ <;> rfl
  exact hlhs.trans (hgen (ctx.posEquiv.symm v') hps (ctx.posEquiv.apply_symm_apply v'))

private lemma evalAuxCellAt_empty_aux (K : Type) [Field K] (ι : k →+* K)
    (atomA : (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool)
    (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool)
    (hInt : IsEmpty (ctx.CellIntAt v ls x')) (hAux : IsEmpty (ctx.CellAuxAt v ls x')) :
    ctx.evalAuxCellAt K ι atomA v ls x' = 1 := by
  unfold evalAuxCellAt
  rw [Finset.sum_eq_single (fun i => hInt.elim i)
    (fun f _ hne => absurd (funext fun i => hInt.elim i) hne)
    (fun h => absurd (Finset.mem_univ _) h)]
  exact Finset.prod_eq_one fun ax _ => hAux.elim ax

private lemma evalAuxCellAt_idWire (K : Type) [Field K] (ι : k →+* K)
    (atomA : (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool)
    (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool)
    (hInt : IsEmpty (ctx.CellIntAt v ls x'))
    (ht2 : ∀ ax : ctx.CellAuxAt v ls x', (ctx.cellAuxTypeAt v ls x' ax).1 = 2) :
    ctx.evalAuxCellAt K ι atomA v ls x' =
      if ∀ (ax : ctx.CellAuxAt v ls x') (q : Fin ctx.u),
        let sl0 : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) :=
          ⟨0, by unfold auxPortCount; rw [dif_pos (by have := ht2 ax; omega), if_pos (ht2 ax)]; omega⟩
        let sl1 : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) :=
          ⟨1, by unfold auxPortCount; rw [dif_pos (by have := ht2 ax; omega), if_pos (ht2 ax)]; omega⟩
        ctx.evalSlot (fun i => hInt.elim i) atomA (ctx.auxSlotTargetAt v ls x' ax sl0) q =
        ctx.evalSlot (fun i => hInt.elim i) atomA (ctx.auxSlotTargetAt v ls x' ax sl1) q
      then (1 : K) else 0 := by
  unfold evalAuxCellAt
  rw [Finset.sum_eq_single (fun i => hInt.elim i)
    (fun f _ hne => absurd (funext fun i => hInt.elim i) hne)
    (fun h => absurd (Finset.mem_univ _) h)]
  have hterm : ∀ ax : ctx.CellAuxAt v ls x',
      ι (ctx.auxTab (ctx.cellAuxTypeAt v ls x' ax) fun p =>
        let sl : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) :=
          ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
        ctx.evalSlot (fun i => hInt.elim i) atomA (ctx.auxSlotTargetAt v ls x' ax sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩) =
      if ∀ q : Fin ctx.u,
        let sl0 : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) :=
          ⟨0, by unfold auxPortCount; rw [dif_pos (by have := ht2 ax; omega), if_pos (ht2 ax)]; omega⟩
        let sl1 : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax)) :=
          ⟨1, by unfold auxPortCount; rw [dif_pos (by have := ht2 ax; omega), if_pos (ht2 ax)]; omega⟩
        ctx.evalSlot (fun i => hInt.elim i) atomA (ctx.auxSlotTargetAt v ls x' ax sl0) q =
        ctx.evalSlot (fun i => hInt.elim i) atomA (ctx.auxSlotTargetAt v ls x' ax sl1) q
      then (1 : K) else 0 := by
    intro ax
    rw [ctx.auxTab_eval_two ι (ctx.cellAuxTypeAt v ls x' ax) (ht2 ax)]
    refine if_congr (forall_congr' fun q => ?_) rfl rfl
    have hpc2 : ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax) = 2 := by
      unfold auxPortCount; rw [dif_pos (by have := ht2 ax; omega), if_pos (ht2 ax)]
    have h0_lt : 0 < ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax) := by omega
    have h1_lt : 1 < ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax) := by omega
    have h0 : (⟨q.1 / ctx.u, by rw [Nat.div_eq_of_lt q.2]; exact h0_lt⟩ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax))) =
        ⟨0, h0_lt⟩ := Fin.ext (Nat.div_eq_of_lt q.2)
    have h1 : (⟨(ctx.u + q.1) / ctx.u, by rw [Nat.add_div_left _ ctx.hu1, Nat.div_eq_of_lt q.2]; exact h1_lt⟩ : Fin (ctx.auxPortCount (ctx.cellAuxTypeAt v ls x' ax))) =
        ⟨1, h1_lt⟩ := Fin.ext (by dsimp only; rw [Nat.add_div_left _ ctx.hu1, Nat.div_eq_of_lt q.2])
    have hq0 : (⟨q.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩ : Fin ctx.u) = q := Fin.ext (Nat.mod_eq_of_lt q.2)
    have hq1 : (⟨(ctx.u + q.1) % ctx.u, Nat.mod_lt _ ctx.hu1⟩ : Fin ctx.u) = q := Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt q.2])
    exact Eq.to_iff (congrArg₂ (· = ·)
      (congrArg₂ (ctx.evalSlot (fun i => hInt.elim i) atomA) (congrArg (ctx.auxSlotTargetAt v ls x' ax) h0) hq0)
      (congrArg₂ (ctx.evalSlot (fun i => hInt.elim i) atomA) (congrArg (ctx.auxSlotTargetAt v ls x' ax) h1) hq1))
  exact (Finset.prod_congr rfl fun ax _ => hterm ax).trans (prod_ite_one_zero _)

private noncomputable def rotVertPortVal (gb : ctx.GoodBase) (rv : Fin ctx.ℛ.numVerts) (l : Fin ctx.L_slices)
    (locA : ctx.RotLocInt rv → Fin ctx.u → Bool)
    (outA : ctx.OuterRotInt → Fin ctx.u → Bool)
    (inRowA : Fin ctx.Y → Fin ctx.w₀ → Fin ctx.u → Bool)
    (outRowA : Fin ctx.Y → Fin ctx.w₀ → Fin ctx.u → Bool)
    (q : Fin ctx.u) (p : Fin (ctx.ℛ.deg rv)) : Bool :=
  match hw : ctx.ℛ.wire rv p with
  | Sum.inl ie =>
    if hloc : rotIntIsLocal ctx.ℛ ie = true then
      locA ⟨ie, hloc, (rotInt_local_owner ctx.ℛ ctx.hℛ_touch ie hloc rv p hw).symm⟩ q
    else outA ⟨ie, Bool.eq_false_iff.mpr hloc⟩ q
  | Sum.inr extBit =>
    let ep := finProdFinEquiv.symm extBit
    if h1 : ep.2.1 < ctx.y then Nat.testBit (ctx.bvnPermEquiv gb l ep.1).1 ep.2.1
    else if h2 : ep.2.1 < ctx.y + ctx.w₀ then
      inRowA ep.1 ⟨ep.2.1 - ctx.y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
    else
      outRowA ep.1 ⟨ep.2.1 - (ctx.y + ctx.w₀), by have := ep.2.2; dsimp only [y, w₀] at *; omega⟩ q

private lemma evalAuxCellAt_rotVert (K : Type) [Field K] (ι : k →+* K)
    (atomA : (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool)
    (gb : ctx.GoodBase) (rv : Fin ctx.ℛ.numVerts) :
    ctx.evalAuxCellAt K ι atomA gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 =
      ∑ locA : (Fin ctx.L_slices × ctx.RotLocInt rv) → Fin ctx.u → Bool,
        ∏ l : Fin ctx.L_slices,
          ι (∏ q : Fin ctx.u, ctx.ℛ.table rv
            (ctx.rotVertPortVal gb rv l (fun r => locA (l, r))
              (fun ie => atomA (.rotIntW gb l ie))
              (fun a lane => atomA (.inRowAttW gb a l lane))
              (fun j lane => atomA (.outRowAttW gb j l lane)) q)) := by
  have hnf : ¬(ctx.isFrozen gb.1.1 = true) := by rw [gb.2.1]; decide
  have hg : ctx.isGoodAt gb.1.1 gb.1.2.1 gb.1.2.2 := gb.2
  have hIntEq : ctx.CellIntAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 =
      ((Fin ctx.L_slices × ctx.RotTagPort rv) ⊕ (Fin ctx.L_slices × ctx.RotLocInt rv)) := by
    unfold CellIntAt; dsimp only; rw [if_pos hg]; rfl
  have hAuxEq : ctx.CellAuxAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 =
      (Fin ctx.L_slices ⊕ (Fin ctx.L_slices × ctx.RotTagPort rv)) := by
    unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]; rfl
  let tagBit : (Fin ctx.L_slices × ctx.RotTagPort rv) → Bool := fun lp =>
    match ctx.ℛ.wire rv lp.2.1 with
    | Sum.inl _ => false
    | Sum.inr extBit =>
      let ep := finProdFinEquiv.symm extBit
      Nat.testBit (ctx.bvnPermEquiv gb lp.1 ep.1).1 ep.2.1
  let intEqv : (ctx.CellIntAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 → Fin ctx.u → Bool) ≃
      (((Fin ctx.L_slices × ctx.RotTagPort rv) → Fin ctx.u → Bool) ×
       ((Fin ctx.L_slices × ctx.RotLocInt rv) → Fin ctx.u → Bool)) :=
    { toFun := fun f => (fun lp => f (cast hIntEq.symm (Sum.inl lp)), fun lr => f (cast hIntEq.symm (Sum.inr lr)))
      invFun := fun g ib => Sum.casesOn (cast hIntEq ib) g.1 g.2
      left_inv := fun f => by
        funext ib q
        have hstep : ∀ s : (Fin ctx.L_slices × ctx.RotTagPort rv) ⊕ (Fin ctx.L_slices × ctx.RotLocInt rv),
            s = cast hIntEq ib → Sum.casesOn s (fun lp => f (cast hIntEq.symm (Sum.inl lp)))
              (fun lr => f (cast hIntEq.symm (Sum.inr lr))) q = f ib q := by
          intro s hs; cases s with
          | inl lp => exact congrFun (congrArg f (by rw [hs]; exact cast_symm_cancel hIntEq.symm ib)) q
          | inr lr => exact congrFun (congrArg f (by rw [hs]; exact cast_symm_cancel hIntEq.symm ib)) q
        exact hstep _ rfl
      right_inv := fun ⟨g₁, g₂⟩ => by
        refine Prod.ext ?_ ?_
        · funext lp q
          have h1 : cast hIntEq (cast hIntEq.symm (Sum.inl lp)) = Sum.inl lp := cast_symm_cancel hIntEq _
          exact congrFun (congrArg (fun s => Sum.casesOn s g₁ g₂) h1) q
        · funext lr q
          have h1 : cast hIntEq (cast hIntEq.symm (Sum.inr lr)) = Sum.inr lr := cast_symm_cancel hIntEq _
          exact congrFun (congrArg (fun s => Sum.casesOn s g₁ g₂) h1) q }
  unfold evalAuxCellAt
  refine (Fintype.sum_equiv intEqv _ (fun g =>
    (∏ l : Fin ctx.L_slices,
      ι (ctx.auxTab (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inl l))) fun p =>
        let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
        ctx.evalSlot (intEqv.symm g) atomA (ctx.auxSlotTargetAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inl l)) sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩)) *
    (∏ lp : Fin ctx.L_slices × ctx.RotTagPort rv,
      ι (ctx.auxTab (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp))) fun p =>
        let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
        ctx.evalSlot (intEqv.symm g) atomA (ctx.auxSlotTargetAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp)) sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩))) (by
    intro f
    have hsplit := Fintype.prod_equiv (Equiv.cast hAuxEq)
      (fun ax => ι (ctx.auxTab (ctx.cellAuxTypeAt _ _ _ ax) fun p =>
        let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
        ctx.evalSlot f atomA (ctx.auxSlotTargetAt _ _ _ ax sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩))
      (fun s => ι (ctx.auxTab (ctx.cellAuxTypeAt _ _ _ (cast hAuxEq.symm s)) fun p =>
        let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
        ctx.evalSlot (intEqv.symm (intEqv f)) atomA (ctx.auxSlotTargetAt _ _ _ (cast hAuxEq.symm s) sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩))
      (fun ax => by
        have hstep : ∀ (f' : ctx.CellIntAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 → Fin ctx.u → Bool)
            (ax' : ctx.CellAuxAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2), f' = f → ax' = ax →
            ι (ctx.auxTab (ctx.cellAuxTypeAt _ _ _ ax) fun p =>
              let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
              ctx.evalSlot f atomA (ctx.auxSlotTargetAt _ _ _ ax sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩) =
            ι (ctx.auxTab (ctx.cellAuxTypeAt _ _ _ ax') fun p =>
              let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
              ctx.evalSlot f' atomA (ctx.auxSlotTargetAt _ _ _ ax' sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩) := by
          rintro _ _ rfl rfl; rfl
        exact hstep _ _ (intEqv.symm_apply_apply f) (cast_symm_cancel hAuxEq.symm ax))
    exact hsplit.trans (Fintype.prod_sum_type _))).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun locA _ => ?_
  have htag_prod : ∀ tagA : (Fin ctx.L_slices × ctx.RotTagPort rv) → Fin ctx.u → Bool,
      (∏ lp : Fin ctx.L_slices × ctx.RotTagPort rv,
        ι (ctx.auxTab (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp))) fun p =>
          let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
          ctx.evalSlot (intEqv.symm (tagA, locA)) atomA
            (ctx.auxSlotTargetAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp)) sl)
            ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩)) =
      if tagA = (fun lp _ => tagBit lp) then (1 : K) else 0 := by
    intro tagA
    have hlp : ∀ lp : Fin ctx.L_slices × ctx.RotTagPort rv,
        ι (ctx.auxTab (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp))) fun p =>
          let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
          ctx.evalSlot (intEqv.symm (tagA, locA)) atomA
            (ctx.auxSlotTargetAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp)) sl)
            ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩) =
        if ∀ q : Fin ctx.u, tagA lp q = tagBit lp then (1 : K) else 0 := by
      intro lp
      have hcc : ∀ h1 : ctx.CellAuxAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 = ctx.RotVertAux rv,
          cast h1 (cast hAuxEq.symm (Sum.inr lp)) = (Sum.inr lp : ctx.RotVertAux rv) :=
        fun h1 => cast_cast_eq h1 hAuxEq.symm (Sum.inr lp)
      have htp : ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp)) =
          if tagBit lp then ⟨1, by dsimp only [numAuxTypes]; omega⟩ else ⟨0, by dsimp only [numAuxTypes]; omega⟩ := by
        unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
        exact congrArg (ctx.rotVertAuxType gb.1.1 gb.1.2.1 rv gb.1.2.2) (hcc _)
      have hval_q : ∀ (q : Fin ctx.u) (hlt : q.1 < ctx.auxArity (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp)))),
          ctx.evalSlot (intEqv.symm (tagA, locA)) atomA
            (ctx.auxSlotTargetAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp))
              ⟨q.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩)
            ⟨q.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩ = tagA lp q := by
        intro q hlt
        unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
        split
        · rename_i lp' hax
          have hlp' : lp' = lp := Sum.inr.inj (hax.symm.trans (hcc _))
          subst hlp'
          dsimp only [evalSlot, intEqv, Equiv.coe_fn_symm_mk]
          have hc2 : ∀ h1 : ctx.RotIntBundle rv = ctx.CellIntAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2,
              cast hIntEq (cast h1 (Sum.inl lp' : ctx.RotIntBundle rv)) = Sum.inl lp' :=
            fun h1 => cast_cast_eq hIntEq h1 (Sum.inl lp')
          have hq_mod : (⟨q.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩ : Fin ctx.u) = q := Fin.ext (Nat.mod_eq_of_lt q.2)
          exact (congrFun (congrArg (fun s => Sum.casesOn s tagA locA) (hc2 _)) ⟨q.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩).trans
            (congrArg (tagA lp') hq_mod)
        · rename_i l hax
          have hbot : Sum.inl l = (Sum.inr lp : ctx.RotVertAux rv) := hax.symm.trans (hcc _)
          cases hbot
      cases hb : tagBit lp
      · have ht0 : (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp))).1 = 0 := by
          rw [htp, hb]; rfl
        rw [ctx.auxTab_eval_zero ι _ ht0]
        refine if_congr (forall_congr' fun q => ?_) rfl rfl
        have hlt : q.1 < ctx.auxArity (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp))) := by
          rw [ctx.auxArity_eq_mul]; unfold auxPortCount; rw [dif_pos (by omega), if_neg (by omega)]; simp [q.2]
        rw [hval_q q hlt]
      · have ht1 : (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp))).1 = 1 := by
          rw [htp, hb]; rfl
        rw [ctx.auxTab_eval_one ι _ ht1]
        refine if_congr (forall_congr' fun q => ?_) rfl rfl
        have hlt : q.1 < ctx.auxArity (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inr lp))) := by
          rw [ctx.auxArity_eq_mul]; unfold auxPortCount; rw [dif_pos (by omega), if_neg (by omega)]; simp [q.2]
        rw [hval_q q hlt]
    exact (Finset.prod_congr rfl fun lp _ => hlp lp).trans
      ((prod_ite_one_zero _).trans
        (if_congr ⟨fun h => funext fun lp => funext fun q => h lp q, fun h lp q => congrFun (congrFun h lp) q⟩ rfl rfl))
  simp_rw [htag_prod]
  rw [Finset.sum_eq_single (fun lp _ => tagBit lp)
    (fun tagA _ hne => by rw [if_neg hne, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hcc_l : ∀ h1 : ctx.CellAuxAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 = ctx.RotVertAux rv,
      cast h1 (cast hAuxEq.symm (Sum.inl l)) = (Sum.inl l : ctx.RotVertAux rv) :=
    fun h1 => cast_cast_eq h1 hAuxEq.symm (Sum.inl l)
  have htp_l : (ctx.cellAuxTypeAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2 (cast hAuxEq.symm (Sum.inl l))).1 = 3 + rv.1 := by
    unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
    exact congrArg Fin.val (congrArg (ctx.rotVertAuxType gb.1.1 gb.1.2.1 rv gb.1.2.2) (hcc_l _))
  rw [ctx.auxTab_eval_rot ι rv _ htp_l]
  congr 1; refine Finset.prod_congr rfl fun q _ => congrArg (ctx.ℛ.table rv) ?_
  funext p
  have hdiv : (p.1 * ctx.u + q.1) / ctx.u = p.1 := by
    rw [Nat.mul_comm p.1 ctx.u, Nat.mul_add_div ctx.hu1, Nat.div_eq_of_lt q.2, add_zero]
  have hmod : (p.1 * ctx.u + q.1) % ctx.u = q.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.2]
  have hq_eq : (⟨(p.1 * ctx.u + q.1) % ctx.u, Nat.mod_lt _ ctx.hu1⟩ : Fin ctx.u) = q := Fin.ext hmod
  unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
  split
  · rename_i lp hax
    have hbot : Sum.inr lp = (Sum.inl l : ctx.RotVertAux rv) := hax.symm.trans (hcc_l _)
    cases hbot
  · rename_i l' hax
    have hl' : l' = l := Sum.inl.inj (hax.symm.trans (hcc_l _))
    subst hl'
    have hp_eq : (⟨(p.1 * ctx.u + q.1) / ctx.u, by rw [hdiv]; exact p.2⟩ : Fin (ctx.ℛ.deg rv)) = p := Fin.ext hdiv
    rw [hp_eq, hq_eq]; unfold auxTarget_rotVert rotVertPortVal; dsimp only
    split
    · rename_i ie hw
      by_cases hloc : rotIntIsLocal ctx.ℛ ie = true
      · rw [dif_pos hloc, dif_pos hloc]; dsimp only [evalSlot, intEqv, Equiv.coe_fn_symm_mk]
        have hc2 : ∀ h1 : ctx.RotIntBundle rv = ctx.CellIntAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2,
            cast hIntEq (cast h1
              (Sum.inr (l', ⟨ie, hloc, (rotInt_local_owner ctx.ℛ ctx.hℛ_touch ie hloc rv p hw).symm⟩) : ctx.RotIntBundle rv)) =
            Sum.inr (l', ⟨ie, hloc, (rotInt_local_owner ctx.ℛ ctx.hℛ_touch ie hloc rv p hw).symm⟩) :=
          fun h1 => cast_cast_eq hIntEq h1 _
        exact congrFun (congrArg (fun s => Sum.casesOn s (fun lp _ => tagBit lp) locA) (hc2 _)) q
      · rw [dif_neg hloc, dif_neg hloc]; rfl
    · rename_i extBit hw
      by_cases h1 : (finProdFinEquiv.symm extBit).2.1 < ctx.y
      · rw [dif_pos h1, dif_pos h1]; dsimp only [evalSlot, intEqv, Equiv.coe_fn_symm_mk]
        have hc2 : ∀ h1' : ctx.RotIntBundle rv = ctx.CellIntAt gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2,
            cast hIntEq (cast h1'
              (Sum.inl (l', ⟨p, by unfold isRotTagPort; rw [hw]; exact decide_eq_true h1⟩) : ctx.RotIntBundle rv)) =
            Sum.inl (l', ⟨p, by unfold isRotTagPort; rw [hw]; exact decide_eq_true h1⟩) :=
          fun h1' => cast_cast_eq hIntEq h1' _
        refine (congrFun (congrArg (fun s => Sum.casesOn s (fun lp _ => tagBit lp) locA) (hc2 _)) q).trans ?_
        dsimp only [tagBit]; rw [hw]
      · rw [dif_neg h1, dif_neg h1]
        by_cases h2 : (finProdFinEquiv.symm extBit).2.1 < ctx.y + ctx.w₀
        · rw [dif_pos h2, dif_pos h2]; rfl
        · rw [dif_neg h2, dif_neg h2]; rfl

private def NonRotAtom :=
  { ao : ctx.AtomWire // ∀ (gb : ctx.GoodBase) (l : Fin ctx.L_slices) (ie : ctx.OuterRotInt), ao ≠ .rotIntW gb l ie }

private noncomputable instance : Fintype ctx.NonRotAtom := Subtype.fintype _

private def nrInRowAtt (gb : ctx.GoodBase) (a : Fin ctx.Y) (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) : ctx.NonRotAtom :=
  ⟨.inRowAttW gb a l lane, fun _ _ _ h => by cases h⟩

private def nrOutRowAtt (gb : ctx.GoodBase) (j : Fin ctx.Y) (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) : ctx.NonRotAtom :=
  ⟨.outRowAttW gb j l lane, fun _ _ _ h => by cases h⟩

private def atomWireSplitEquiv :
    ctx.AtomWire ≃ ctx.NonRotAtom ⊕ (ctx.GoodBase × Fin ctx.L_slices × ctx.OuterRotInt) where
  toFun
    | .rotIntW gb l ie => Sum.inr (gb, l, ie)
    | .inRowRootW gb a l ln => Sum.inl ⟨.inRowRootW gb a l ln, fun _ _ _ h => by cases h⟩
    | .inRowTreeW gb a l ln lv => Sum.inl ⟨.inRowTreeW gb a l ln lv, fun _ _ _ h => by cases h⟩
    | .inRowAttW gb a l ln => Sum.inl (ctx.nrInRowAtt gb a l ln)
    | .outRowAttW gb j l ln => Sum.inl (ctx.nrOutRowAtt gb j l ln)
    | .outRowTreeW gb j l ln lv => Sum.inl ⟨.outRowTreeW gb j l ln lv, fun _ _ _ h => by cases h⟩
    | .outRowRootW gb j l ln => Sum.inl ⟨.outRowRootW gb j l ln, fun _ _ _ h => by cases h⟩
    | .unitW d => Sum.inl ⟨.unitW d, fun _ _ _ h => by cases h⟩
    | .tethW T => Sum.inl ⟨.tethW T, fun _ _ _ h => by cases h⟩
  invFun
    | Sum.inl ao => ao.1
    | Sum.inr (gb, l, ie) => .rotIntW gb l ie
  left_inv ao := by cases ao <;> rfl
  right_inv s := by
    rcases s with ⟨ao, h⟩ | ⟨gb, l, ie⟩
    · cases ao with
      | rotIntW gb l ie => exact absurd rfl (h gb l ie)
      | _ => rfl
    · rfl

private def mergeAtomA
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (rotIntA : ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool) :
    (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool
  | .rotIntW gb l ie => rotIntA gb l ie
  | .inRowRootW gb a l ln => nonRotA ⟨.inRowRootW gb a l ln, fun _ _ _ h => by cases h⟩
  | .inRowTreeW gb a l ln lv => nonRotA ⟨.inRowTreeW gb a l ln lv, fun _ _ _ h => by cases h⟩
  | .inRowAttW gb a l ln => nonRotA (ctx.nrInRowAtt gb a l ln)
  | .outRowAttW gb j l ln => nonRotA (ctx.nrOutRowAtt gb j l ln)
  | .outRowTreeW gb j l ln lv => nonRotA ⟨.outRowTreeW gb j l ln lv, fun _ _ _ h => by cases h⟩
  | .outRowRootW gb j l ln => nonRotA ⟨.outRowRootW gb j l ln, fun _ _ _ h => by cases h⟩
  | .unitW d => nonRotA ⟨.unitW d, fun _ _ _ h => by cases h⟩
  | .tethW T => nonRotA ⟨.tethW T, fun _ _ _ h => by cases h⟩

private lemma rotVert_sum_collapse (K : Type) [Field K] (ι : k →+* K)
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool) :
    (∑ rotIntA : ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool,
      ∏ gb : ctx.GoodBase, ∏ rv : Fin ctx.ℛ.numVerts,
        ctx.evalAuxCellAt K ι (ctx.mergeAtomA nonRotA rotIntA) gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2) =
    if ∀ (gb : ctx.GoodBase) (l : Fin ctx.L_slices) (a : Fin ctx.Y) (lane : Fin ctx.w₀) (q : Fin ctx.u),
        nonRotA (ctx.nrOutRowAtt gb (ctx.bvnPermEquiv gb l a) l lane) q =
        nonRotA (ctx.nrInRowAtt gb a l lane) q
    then (1 : K) else 0 := by
  let inR (gb : ctx.GoodBase) (l : Fin ctx.L_slices) : Fin ctx.Y → Fin ctx.w₀ → Fin ctx.u → Bool :=
    fun a lane => nonRotA (ctx.nrInRowAtt gb a l lane)
  let outR (gb : ctx.GoodBase) (l : Fin ctx.L_slices) : Fin ctx.Y → Fin ctx.w₀ → Fin ctx.u → Bool :=
    fun j lane => nonRotA (ctx.nrOutRowAtt gb j l lane)
  have hsingle : ∀ (gb : ctx.GoodBase) (l : Fin ctx.L_slices),
      (∑ outA : ctx.OuterRotInt → Fin ctx.u → Bool,
        ∏ rv : Fin ctx.ℛ.numVerts,
          ∑ locA : ctx.RotLocInt rv → Fin ctx.u → Bool,
            ι (∏ q : Fin ctx.u, ctx.ℛ.table rv (ctx.rotVertPortVal gb rv l locA outA (inR gb l) (outR gb l) q))) =
      if ∀ (a : Fin ctx.Y) (lane : Fin ctx.w₀) (q : Fin ctx.u),
          outR gb l (ctx.bvnPermEquiv gb l a) lane q = inR gb l a lane q
      then (1 : K) else 0 := by
    intro gb l
    let ieEqv : Fin ctx.ℛ.numIntEdges ≃ (Σ rv : Fin ctx.ℛ.numVerts, ctx.RotLocInt rv) ⊕ ctx.OuterRotInt :=
      { toFun := fun ie =>
          if hloc : rotIntIsLocal ctx.ℛ ie = true then
            Sum.inl ⟨rotIntV1 ctx.ℛ ctx.hℛ_touch ie, ⟨ie, hloc, rfl⟩⟩
          else Sum.inr ⟨ie, Bool.eq_false_iff.mpr hloc⟩
        invFun := fun s => Sum.casesOn s (fun p => p.2.1) (fun o => o.1)
        left_inv := fun ie => by by_cases h : rotIntIsLocal ctx.ℛ ie = true <;> simp [h]
        right_inv := fun s => by
          rcases s with ⟨rv, ⟨ie, hloc, hrv⟩⟩ | ⟨ie, hloc⟩
          · dsimp only; rw [dif_pos hloc]; subst hrv; rfl
          · dsimp only; rw [dif_neg (by rw [hloc]; decide)] }
    let intEqv : ((ctx.OuterRotInt → Fin ctx.u → Bool) × ((rv : Fin ctx.ℛ.numVerts) → ctx.RotLocInt rv → Fin ctx.u → Bool)) ≃
        (Fin ctx.ℛ.numIntEdges → Fin ctx.u → Bool) :=
      { toFun := fun p ie => Sum.casesOn (ieEqv ie) (fun s => p.2 s.1 s.2) (fun o => p.1 o)
        invFun := fun f => (fun o => f o.1, fun _ s => f s.1)
        left_inv := fun ⟨p₁, p₂⟩ => by
          refine Prod.ext ?_ ?_
          · funext ⟨ie, hloc⟩ q
            have hne : ¬(rotIntIsLocal ctx.ℛ ie = true) := by rw [hloc]; decide
            have hie : ieEqv ie = Sum.inr ⟨ie, hloc⟩ := dif_neg hne
            exact congrFun (congrArg (fun s => Sum.casesOn s (fun t => p₂ t.1 t.2) p₁) hie) q
          · funext rv ⟨ie, hloc, hrv⟩ q
            have hie : ieEqv ie = Sum.inl ⟨rv, ⟨ie, hloc, hrv⟩⟩ := by
              have h0 : ieEqv ie = Sum.inl ⟨rotIntV1 ctx.ℛ ctx.hℛ_touch ie, ⟨ie, hloc, rfl⟩⟩ := dif_pos hloc
              subst hrv; exact h0
            exact congrFun (congrArg (fun s => Sum.casesOn s (fun t => p₂ t.1 t.2) p₁) hie) q
        right_inv := fun f => by
          funext ie q
          by_cases h : rotIntIsLocal ctx.ℛ ie = true
          · have hie : ieEqv ie = Sum.inl ⟨rotIntV1 ctx.ℛ ctx.hℛ_touch ie, ⟨ie, h, rfl⟩⟩ := dif_pos h
            exact congrFun (congrArg (fun s => Sum.casesOn s (fun t => f t.2.1) (fun o => f o.1)) hie) q
          · have hie : ieEqv ie = Sum.inr ⟨ie, Bool.eq_false_iff.mpr h⟩ := dif_neg h
            exact congrFun (congrArg (fun s => Sum.casesOn s (fun t => f t.2.1) (fun o => f o.1)) hie) q }
    have hpull : ∀ outA : ctx.OuterRotInt → Fin ctx.u → Bool,
        (∏ rv : Fin ctx.ℛ.numVerts,
          ∑ locA : ctx.RotLocInt rv → Fin ctx.u → Bool,
            ι (∏ q : Fin ctx.u, ctx.ℛ.table rv (ctx.rotVertPortVal gb rv l locA outA (inR gb l) (outR gb l) q))) =
        ∑ locAll : (rv : Fin ctx.ℛ.numVerts) → ctx.RotLocInt rv → Fin ctx.u → Bool,
          ∏ rv : Fin ctx.ℛ.numVerts,
            ι (∏ q : Fin ctx.u, ctx.ℛ.table rv fun p : Fin (ctx.ℛ.deg rv) =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.ℛ.wire rv p)
                (fun ie => intEqv (outA, locAll) ie q)
                (fun extBit =>
                  let ep := finProdFinEquiv.symm extBit
                  if h1 : ep.2.1 < ctx.y then Nat.testBit (ctx.bvnPermEquiv gb l ep.1).1 ep.2.1
                  else if h2 : ep.2.1 < ctx.y + ctx.w₀ then
                    inR gb l ep.1 ⟨ep.2.1 - ctx.y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
                  else
                    outR gb l ep.1 ⟨ep.2.1 - (ctx.y + ctx.w₀), by have := ep.2.2; dsimp only [y, w₀] at *; omega⟩ q)) := by
      intro outA
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun locAll _ => Finset.prod_congr rfl fun rv _ => ?_
      congr 1; refine Finset.prod_congr rfl fun q _ => congrArg (ctx.ℛ.table rv) ?_
      funext p
      unfold rotVertPortVal
      have hcase : ∀ (w : Fin ctx.ℛ.numIntEdges ⊕ Fin (ctx.Y * (ctx.y + 2 * ctx.w₀))) (hw : ctx.ℛ.wire rv p = w),
          (match hw' : ctx.ℛ.wire rv p with
            | Sum.inl ie =>
              if hloc : rotIntIsLocal ctx.ℛ ie = true then
                locAll rv ⟨ie, hloc, (rotInt_local_owner ctx.ℛ ctx.hℛ_touch ie hloc rv p hw').symm⟩ q
              else outA ⟨ie, Bool.eq_false_iff.mpr hloc⟩ q
            | Sum.inr extBit =>
              let ep := finProdFinEquiv.symm extBit
              if h1 : ep.2.1 < ctx.y then Nat.testBit (ctx.bvnPermEquiv gb l ep.1).1 ep.2.1
              else if h2 : ep.2.1 < ctx.y + ctx.w₀ then
                inR gb l ep.1 ⟨ep.2.1 - ctx.y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
              else
                outR gb l ep.1 ⟨ep.2.1 - (ctx.y + ctx.w₀), by have := ep.2.2; dsimp only [y, w₀] at *; omega⟩ q) =
          Sum.casesOn (motive := fun _ => Bool) w
            (fun ie => intEqv (outA, locAll) ie q)
            (fun extBit =>
              let ep := finProdFinEquiv.symm extBit
              if h1 : ep.2.1 < ctx.y then Nat.testBit (ctx.bvnPermEquiv gb l ep.1).1 ep.2.1
              else if h2 : ep.2.1 < ctx.y + ctx.w₀ then
                inR gb l ep.1 ⟨ep.2.1 - ctx.y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
              else
                outR gb l ep.1 ⟨ep.2.1 - (ctx.y + ctx.w₀), by have := ep.2.2; dsimp only [y, w₀] at *; omega⟩ q) := by
        intro w hw; cases w with
        | inl ie =>
          split
          · rename_i ie' hw'
            have hie : ie' = ie := Sum.inl.inj (hw'.symm.trans hw)
            subst hie
            by_cases hloc : rotIntIsLocal ctx.ℛ ie' = true
            · rw [dif_pos hloc]
              have hown : rotIntV1 ctx.ℛ ctx.hℛ_touch ie' = rv := (rotInt_local_owner ctx.ℛ ctx.hℛ_touch ie' hloc rv p hw').symm
              have hieq : ieEqv ie' = Sum.inl ⟨rv, ⟨ie', hloc, hown⟩⟩ := by
                have h0 : ieEqv ie' = Sum.inl ⟨rotIntV1 ctx.ℛ ctx.hℛ_touch ie', ⟨ie', hloc, rfl⟩⟩ := dif_pos hloc
                subst hown; exact h0
              exact (congrFun (congrArg (fun s => Sum.casesOn s (fun t => locAll t.1 t.2) outA) hieq) q).symm
            · rw [dif_neg hloc]
              have hieq : ieEqv ie' = Sum.inr ⟨ie', Bool.eq_false_iff.mpr hloc⟩ := dif_neg hloc
              exact (congrFun (congrArg (fun s => Sum.casesOn s (fun t => locAll t.1 t.2) outA) hieq) q).symm
          · rename_i _ hw'; rw [hw] at hw'; cases hw'
        | inr extBit =>
          split
          · rename_i _ hw'; rw [hw] at hw'; cases hw'
          · rename_i extBit' hw'
            have he : extBit' = extBit := Sum.inr.inj (hw'.symm.trans hw)
            subst he; rfl
      exact hcase (ctx.ℛ.wire rv p) rfl
    simp_rw [hpull]
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv intEqv _
      (fun intA => ∏ rv : Fin ctx.ℛ.numVerts,
        ι (∏ q : Fin ctx.u, ctx.ℛ.table rv fun p : Fin (ctx.ℛ.deg rv) =>
          Sum.casesOn (motive := fun _ => Bool) (ctx.ℛ.wire rv p)
            (fun ie => intA ie q)
            (fun extBit =>
              let ep := finProdFinEquiv.symm extBit
              if h1 : ep.2.1 < ctx.y then Nat.testBit (ctx.bvnPermEquiv gb l ep.1).1 ep.2.1
              else if h2 : ep.2.1 < ctx.y + ctx.w₀ then
                inR gb l ep.1 ⟨ep.2.1 - ctx.y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
              else
                outR gb l ep.1 ⟨ep.2.1 - (ctx.y + ctx.w₀), by have := ep.2.2; dsimp only [y, w₀] at *; omega⟩ q)))
      (fun _ => rfl)).trans ?_
    exact (ctx.hℛ_perm K ι ctx.u ctx.hu1 (ctx.bvnPermEquiv gb l) (inR gb l) (outR gb l)).trans (if_congr Iff.rfl rfl rfl)
  have hfact : ∀ (rotIntA : ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool) (gb : ctx.GoodBase),
      (∏ rv : Fin ctx.ℛ.numVerts,
        ctx.evalAuxCellAt K ι (ctx.mergeAtomA nonRotA rotIntA) gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2) =
      ∏ l : Fin ctx.L_slices, ∏ rv : Fin ctx.ℛ.numVerts,
        ∑ locA : ctx.RotLocInt rv → Fin ctx.u → Bool,
          ι (∏ q : Fin ctx.u, ctx.ℛ.table rv (ctx.rotVertPortVal gb rv l locA (rotIntA gb l) (inR gb l) (outR gb l) q)) := by
    intro rotIntA gb
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun rv _ => ?_
    rw [ctx.evalAuxCellAt_rotVert K ι (ctx.mergeAtomA nonRotA rotIntA) gb rv]
    let locEqv : ((Fin ctx.L_slices × ctx.RotLocInt rv) → Fin ctx.u → Bool) ≃
        ((l : Fin ctx.L_slices) → ctx.RotLocInt rv → Fin ctx.u → Bool) :=
      { toFun := fun f l r => f (l, r)
        invFun := fun g p => g p.1 p.2
        left_inv := fun f => by funext ⟨l, r⟩ q; rfl
        right_inv := fun g => by funext l r q; rfl }
    refine (Fintype.sum_equiv locEqv _
      (fun g => ∏ l : Fin ctx.L_slices,
        ι (∏ q : Fin ctx.u, ctx.ℛ.table rv (ctx.rotVertPortVal gb rv l (g l) (rotIntA gb l) (inR gb l) (outR gb l) q)))
      (fun _ => rfl)).trans ?_
    exact (Fintype.prod_sum (fun (l : Fin ctx.L_slices) (locA : ctx.RotLocInt rv → Fin ctx.u → Bool) =>
      ι (∏ q : Fin ctx.u, ctx.ℛ.table rv (ctx.rotVertPortVal gb rv l locA (rotIntA gb l) (inR gb l) (outR gb l) q)))).symm
  simp_rw [hfact]
  let rotEqv : (ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool) ≃
      ((p : ctx.GoodBase × Fin ctx.L_slices) → ctx.OuterRotInt → Fin ctx.u → Bool) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g gb l => g (gb, l)
      left_inv := fun f => by funext gb l ie q; rfl
      right_inv := fun g => by funext ⟨gb, l⟩ ie q; rfl }
  refine (Fintype.sum_equiv rotEqv _
    (fun f => ∏ p : ctx.GoodBase × Fin ctx.L_slices, ∏ rv : Fin ctx.ℛ.numVerts,
      ∑ locA : ctx.RotLocInt rv → Fin ctx.u → Bool,
        ι (∏ q : Fin ctx.u, ctx.ℛ.table rv (ctx.rotVertPortVal p.1 rv p.2 locA (f p) (inR p.1 p.2) (outR p.1 p.2) q)))
    (fun rotIntA => by rw [Fintype.prod_prod_type]; rfl)).trans ?_
  refine (Fintype.prod_sum (fun (p : ctx.GoodBase × Fin ctx.L_slices) (outA : ctx.OuterRotInt → Fin ctx.u → Bool) =>
      ∏ rv : Fin ctx.ℛ.numVerts, ∑ locA : ctx.RotLocInt rv → Fin ctx.u → Bool,
        ι (∏ q : Fin ctx.u, ctx.ℛ.table rv (ctx.rotVertPortVal p.1 rv p.2 locA outA (inR p.1 p.2) (outR p.1 p.2) q)))).symm.trans ?_
  exact (Finset.prod_congr rfl fun p _ => by convert hsingle p.1 p.2).trans
    ((prod_ite_one_zero _).trans (if_congr ⟨fun h gb l => h (gb, l), fun h p => h p.1 p.2⟩ rfl rfl))

/-! ## Section 6b: Non-Rotor Constraint Collapse and Exact Value Preservation -/

private def nrInRowRoot (gb : ctx.GoodBase) (a : Fin ctx.Y) (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) : ctx.NonRotAtom :=
  ⟨.inRowRootW gb a l lane, fun _ _ _ h => by cases h⟩
private def nrInRowTree (gb : ctx.GoodBase) (a : Fin ctx.Y) (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) (lev : Fin ctx.h_row) : ctx.NonRotAtom :=
  ⟨.inRowTreeW gb a l lane lev, fun _ _ _ h => by cases h⟩
private def nrOutRowTree (gb : ctx.GoodBase) (j : Fin ctx.Y) (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) (lev : Fin ctx.h_row) : ctx.NonRotAtom :=
  ⟨.outRowTreeW gb j l lane lev, fun _ _ _ h => by cases h⟩
private def nrOutRowRoot (gb : ctx.GoodBase) (j : Fin ctx.Y) (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) : ctx.NonRotAtom :=
  ⟨.outRowRootW gb j l lane, fun _ _ _ h => by cases h⟩
private def nrUnitW (d : ctx.UnitWireData) : ctx.NonRotAtom :=
  ⟨.unitW d, fun _ _ _ h => by cases h⟩
private def nrTethW (T : ctx.TethInst) : ctx.NonRotAtom :=
  ⟨.tethW T, fun _ _ _ h => by cases h⟩

private def isRotVertSlot : ctx.LSlot → Bool
  | .rotVert _ _ => true
  | _ => false

private def evalTargetNR {v : Fin ctx.H} {ls : ctx.LSlot} {x' : Fin ctx.μ_out → Bool}
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (tgt : ctx.AuxTargetAt v ls x') (q : Fin ctx.u) : Bool :=
  match tgt with
  | Sum.inl _ => false
  | Sum.inr t => ctx.mergeAtomA nonRotA (fun _ _ _ _ => false) t.1 ⟨q.1, by rw [t.2.1]; exact q.2⟩

private lemma evalSlot_eq_evalTargetNR {v : Fin ctx.H} {ls : ctx.LSlot} {x' : Fin ctx.μ_out → Bool}
    (hInt : IsEmpty (ctx.CellIntAt v ls x'))
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (rotIntA : ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool)
    (tgt : ctx.AuxTargetAt v ls x') (q : Fin ctx.u)
    (hnt : ∀ (t : { ao : ctx.AtomWire // ctx.atomWWidth ao = ctx.u ∧ (ctx.atomWSrc ao = (ctx.encPos v ls, x') ∨ ctx.atomWDst ao = (ctx.encPos v ls, x')) }),
      tgt = Sum.inr t → ∀ gb l ie, t.1 ≠ .rotIntW gb l ie) :
    ctx.evalSlot (fun i => hInt.elim i) (ctx.mergeAtomA nonRotA rotIntA) tgt q =
      ctx.evalTargetNR nonRotA tgt q := by
  cases tgt with
  | inl ib => exact hInt.elim ib
  | inr t =>
    have hn := hnt t rfl
    rcases t with ⟨ao, h1, h2⟩
    dsimp only [evalSlot, evalTargetNR]
    cases ao with
    | rotIntW gb l ie => exact absurd rfl (hn gb l ie)
    | _ => rfl

private def SlotOK (v : Fin ctx.H) (ls : ctx.LSlot) (x' : Fin ctx.μ_out → Bool)
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool) : Prop :=
  match ls with
  | .colSlot _ => True
  | .zeroAct _ => True
  | .rotVert _ _ => True
  | .inTerm p_lo a =>
    ∀ (hg : ctx.isGoodAt v p_lo x') (ax : ctx.InTermAux ⟨(v, p_lo, x'), hg⟩ a) (q : Fin ctx.u),
      nonRotA (ctx.nrInRowRoot ⟨(v, p_lo, x'), hg⟩ a ax.1.1 ax.1.2) q = false
  | .inRowT p_lo a m =>
    ∀ (hg : ctx.isGoodAt v p_lo x') (ax : ctx.RowTreeAux m) (q : Fin ctx.u),
      ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT v p_lo a m x' hg ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT v p_lo a m x' hg ax 1) q
  | .outRowT p_lo j m =>
    ∀ (hg : ctx.isGoodAt v p_lo x') (ax : ctx.RowTreeAux m) (q : Fin ctx.u),
      ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT v p_lo j m x' hg ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT v p_lo j m x' hg ax 1) q
  | .outTerm p_lo j =>
    ∀ (hg : ctx.isGoodAt v p_lo x') (s : Fin ctx.L_slices × Fin ctx.w₀),
      Option.elim (ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j s.1 s.2)
        (∀ q : Fin ctx.u, nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j s.1 s.2) q = false)
        (fun ep => ∀ q : Fin ctx.u,
          nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j s.1 s.2) q =
            ctx.evalTargetNR nonRotA (ctx.auxTarget_outTerm_used v p_lo j x' hg s.1 ep) q)
  | .contUpT p_lo cIdx m =>
    ∀ (ax : ctx.ContUpAux v p_lo cIdx m x') (q : Fin ctx.u),
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT v p_lo cIdx m x' ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT v p_lo cIdx m x' ax 1) q
  | .contLoT p_lo cIdx m =>
    ∀ (ax : ctx.ContLoAux v p_lo cIdx m x') (q : Fin ctx.u),
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT v p_lo cIdx m x' ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT v p_lo cIdx m x' ax 1) q
  | .badTree sl m =>
    ∀ (ax : ctx.BadTreeAux v sl m x') (q : Fin ctx.u),
      ctx.evalTargetNR nonRotA (ctx.auxTarget_badTree v sl m x' ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_badTree v sl m x' ax 1) q

private def RotOK (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool) : Prop :=
  ∀ (gb : ctx.GoodBase) (l : Fin ctx.L_slices) (a : Fin ctx.Y) (lane : Fin ctx.w₀) (q : Fin ctx.u),
    nonRotA (ctx.nrOutRowAtt gb (ctx.bvnPermEquiv gb l a) l lane) q =
    nonRotA (ctx.nrInRowAtt gb a l lane) q

private def AllConstraintsOK (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool) : Prop :=
  (∀ (v : Fin ctx.H), ctx.isFrozen v = false → ∀ (ls : ctx.LSlot), ctx.isRotVertSlot ls = false →
    ∀ (x' : Fin ctx.μ_out → Bool), ctx.SlotOK v ls x' nonRotA) ∧
  ctx.RotOK nonRotA

private lemma auxTarget_inRowT_ne_rotIntW (v : Fin ctx.H) (p_lo : Fin ctx.r) (a : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_row)) (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x')
    (ax : ctx.RowTreeAux m) (sv : ℕ) (t : { _ao : ctx.AtomWire // _ })
    (h : ctx.auxTarget_inRowT v p_lo a m x' hg ax sv = Sum.inr t) :
    ∀ gb l ie, t.1 ≠ .rotIntW gb l ie := by
  unfold auxTarget_inRowT at h; dsimp only at h
  split_ifs at h <;> (injection h with ht; rw [← congrArg Subtype.val ht]; intro _ _ _ hc; cases hc)

private lemma auxTarget_outRowT_ne_rotIntW (v : Fin ctx.H) (p_lo : Fin ctx.r) (j : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_row)) (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x')
    (ax : ctx.RowTreeAux m) (sv : ℕ) (t : { _ao : ctx.AtomWire // _ })
    (h : ctx.auxTarget_outRowT v p_lo j m x' hg ax sv = Sum.inr t) :
    ∀ gb l ie, t.1 ≠ .rotIntW gb l ie := by
  unfold auxTarget_outRowT at h; dsimp only at h
  split_ifs at h <;> (injection h with ht; rw [← congrArg Subtype.val ht]; intro _ _ _ hc; cases hc)

private lemma auxTarget_outTerm_used_ne_rotIntW (v : Fin ctx.H) (p_lo : Fin ctx.r) (j : Fin ctx.Y)
    (x' : Fin ctx.μ_out → Bool) (hg : ctx.isGoodAt v p_lo x') (l : Fin ctx.L_slices)
    (ep : ctx.GoodEndpt ⟨(v, p_lo, x'), hg⟩ ((ctx.bvnPermEquiv ⟨(v, p_lo, x'), hg⟩ l).symm j) j)
    (t : { _ao : ctx.AtomWire // _ }) (h : ctx.auxTarget_outTerm_used v p_lo j x' hg l ep = Sum.inr t) :
    ∀ gb l' ie, t.1 ≠ .rotIntW gb l' ie := by
  unfold auxTarget_outTerm_used at h; dsimp only at h
  split_ifs at h <;> (injection h with ht; rw [← congrArg Subtype.val ht]; intro _ _ _ hc; cases hc)

private lemma auxTarget_contUpT_ne_rotIntW (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.y)) (x' : Fin ctx.μ_out → Bool)
    (ax : ctx.ContUpAux v p_lo cIdx m x') (sv : ℕ) (t : { _ao : ctx.AtomWire // _ })
    (h : ctx.auxTarget_contUpT v p_lo cIdx m x' ax sv = Sum.inr t) :
    ∀ gb l ie, t.1 ≠ .rotIntW gb l ie := by
  unfold auxTarget_contUpT at h; dsimp only at h
  split_ifs at h <;> (injection h with ht; rw [← congrArg Subtype.val ht]; intro _ _ _ hc; cases hc)

private lemma auxTarget_contLoT_ne_rotIntW (v : Fin ctx.H) (p_lo : Fin ctx.r) (cIdx : Fin ctx.Y)
    (m : Fin (treeNumNodes ctx.h_rc)) (x' : Fin ctx.μ_out → Bool)
    (ax : ctx.ContLoAux v p_lo cIdx m x') (sv : ℕ) (t : { _ao : ctx.AtomWire // _ })
    (h : ctx.auxTarget_contLoT v p_lo cIdx m x' ax sv = Sum.inr t) :
    ∀ gb l ie, t.1 ≠ .rotIntW gb l ie := by
  unfold auxTarget_contLoT at h; dsimp only at h
  split_ifs at h <;> (injection h with ht; rw [← congrArg Subtype.val ht]; intro _ _ _ hc; cases hc)

private lemma auxTarget_badTree_ne_rotIntW (v : Fin ctx.H) (sl : Fin (2 * ctx.r))
    (m : Fin (treeNumNodes ctx.h_bad)) (x' : Fin ctx.μ_out → Bool)
    (ax : ctx.BadTreeAux v sl m x') (sv : ℕ) (t : { _ao : ctx.AtomWire // _ })
    (h : ctx.auxTarget_badTree v sl m x' ax sv = Sum.inr t) :
    ∀ gb l ie, t.1 ≠ .rotIntW gb l ie := by
  unfold auxTarget_badTree at h; dsimp only at h
  split_ifs at h <;> (injection h with ht; rw [← congrArg Subtype.val ht]; intro _ _ _ hc; cases hc)

private lemma evalAuxCellAt_nonRotVert (K : Type) [Field K] (ι : k →+* K)
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (rotIntA : ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool)
    (v : Fin ctx.H) (hf : ctx.isFrozen v = false) (ls : ctx.LSlot) (hnr : ctx.isRotVertSlot ls = false)
    (x' : Fin ctx.μ_out → Bool) :
    ctx.evalAuxCellAt K ι (ctx.mergeAtomA nonRotA rotIntA) v ls x' =
      if ctx.SlotOK v ls x' nonRotA then (1 : K) else 0 := by
  have hnf : ¬(ctx.isFrozen v = true) := by rw [hf]; decide
  cases ls with
  | colSlot sl =>
    rw [ctx.evalAuxCellAt_empty_aux K ι _ v (.colSlot sl) x'
      ⟨fun i => Fin.elim0 i⟩ ⟨fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hnf]) ax)⟩]
    simp [SlotOK]
  | zeroAct za =>
    rw [ctx.evalAuxCellAt_empty_aux K ι _ v (.zeroAct za) x'
      ⟨fun i => Fin.elim0 i⟩ ⟨fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hnf]) ax)⟩]
    simp [SlotOK]
  | rotVert _ _ => simp [isRotVertSlot] at hnr
  | inTerm p_lo a =>
    by_cases hg : ctx.isGoodAt v p_lo x'
    · have hInt : IsEmpty (ctx.CellIntAt v (.inTerm p_lo a) x') := ⟨fun i => Fin.elim0 i⟩
      have hAuxEq : ctx.CellAuxAt v (.inTerm p_lo a) x' = ctx.InTermAux ⟨(v, p_lo, x'), hg⟩ a := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [dif_pos hg]
      unfold evalAuxCellAt
      rw [Finset.sum_eq_single (fun i => hInt.elim i)
        (fun f _ hne => absurd (funext fun i => hInt.elim i) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hterm : ∀ ax : ctx.CellAuxAt v (.inTerm p_lo a) x',
          ι (ctx.auxTab (ctx.cellAuxTypeAt v (.inTerm p_lo a) x' ax) fun p =>
            let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
            ctx.evalSlot (fun i => hInt.elim i) (ctx.mergeAtomA nonRotA rotIntA)
              (ctx.auxSlotTargetAt v (.inTerm p_lo a) x' ax sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩) =
          if ∀ q : Fin ctx.u, nonRotA (ctx.nrInRowRoot ⟨(v, p_lo, x'), hg⟩ a (cast hAuxEq ax).1.1 (cast hAuxEq ax).1.2) q = false
          then (1 : K) else 0 := by
        intro ax
        have ht0 : (ctx.cellAuxTypeAt v (.inTerm p_lo a) x' ax).1 = 0 := by
          unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
        rw [ctx.auxTab_eval_zero ι _ ht0]
        refine if_congr (forall_congr' fun q => ?_) rfl rfl
        unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
        dsimp only [evalSlot, mergeAtomA]
        exact Eq.to_iff (congrArg (· = false) (congrArg (nonRotA _) (Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt q.2))))
      refine (Finset.prod_congr rfl fun ax _ => hterm ax).trans ?_
      rw [prod_ite_one_zero]
      refine if_congr ⟨fun h _ ax q => ?_, fun h ax q => h hg (cast hAuxEq ax) q⟩ rfl rfl
      have := h (cast hAuxEq.symm ax) q
      rwa [cast_symm_cancel] at this
    · rw [ctx.evalAuxCellAt_empty_aux K ι _ v (.inTerm p_lo a) x'
        ⟨fun i => Fin.elim0 i⟩ ⟨fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [dif_neg hg]) ax)⟩]
      unfold SlotOK; dsimp only; rw [if_pos (fun hg' => absurd hg' hg)]
  | inRowT p_lo a m =>
    by_cases hg : ctx.isGoodAt v p_lo x'
    · have hInt : IsEmpty (ctx.CellIntAt v (.inRowT p_lo a m) x') := ⟨fun i => Fin.elim0 i⟩
      have hAuxEq : ctx.CellAuxAt v (.inRowT p_lo a m) x' = ctx.RowTreeAux m := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]
      have ht2 : ∀ ax : ctx.CellAuxAt v (.inRowT p_lo a m) x', (ctx.cellAuxTypeAt v (.inRowT p_lo a m) x' ax).1 = 2 := by
        intro ax; unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
      rw [ctx.evalAuxCellAt_idWire K ι _ v (.inRowT p_lo a m) x' hInt ht2]
      refine if_congr ⟨fun h _ ax q => ?_, fun h ax q => ?_⟩ rfl rfl
      · have h0 := h (cast hAuxEq.symm ax) q
        unfold auxSlotTargetAt at h0; rw [dif_neg hnf] at h0; dsimp only at h0; rw [dif_pos hg] at h0
        rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_inRowT_ne_rotIntW v p_lo a m x' hg _ 0 t ht),
            ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_inRowT_ne_rotIntW v p_lo a m x' hg _ 1 t ht)] at h0
        have hcc : cast (by unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]) (cast hAuxEq.symm ax) = ax := cast_cast_eq _ hAuxEq.symm _
        have hstep : ∀ x : ctx.RowTreeAux m, x = ax →
            (ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT v p_lo a m x' hg x 0) q =
             ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT v p_lo a m x' hg x 1) q) →
            ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT v p_lo a m x' hg ax 0) q =
            ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT v p_lo a m x' hg ax 1) q := by rintro _ rfl e; exact e
        exact hstep _ hcc h0
      · unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
        rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_inRowT_ne_rotIntW v p_lo a m x' hg _ 0 t ht),
            ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_inRowT_ne_rotIntW v p_lo a m x' hg _ 1 t ht)]
        exact h hg _ q
    · rw [ctx.evalAuxCellAt_empty_aux K ι _ v (.inRowT p_lo a m) x'
        ⟨fun i => Fin.elim0 i⟩ ⟨fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_neg hg]) ax)⟩]
      unfold SlotOK; dsimp only; rw [if_pos (fun hg' => absurd hg' hg)]
  | outRowT p_lo j m =>
    by_cases hg : ctx.isGoodAt v p_lo x'
    · have hInt : IsEmpty (ctx.CellIntAt v (.outRowT p_lo j m) x') := ⟨fun i => Fin.elim0 i⟩
      have hAuxEq : ctx.CellAuxAt v (.outRowT p_lo j m) x' = ctx.RowTreeAux m := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]
      have ht2 : ∀ ax : ctx.CellAuxAt v (.outRowT p_lo j m) x', (ctx.cellAuxTypeAt v (.outRowT p_lo j m) x' ax).1 = 2 := by
        intro ax; unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
      rw [ctx.evalAuxCellAt_idWire K ι _ v (.outRowT p_lo j m) x' hInt ht2]
      refine if_congr ⟨fun h _ ax q => ?_, fun h ax q => ?_⟩ rfl rfl
      · have h0 := h (cast hAuxEq.symm ax) q
        unfold auxSlotTargetAt at h0; rw [dif_neg hnf] at h0; dsimp only at h0; rw [dif_pos hg] at h0
        rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_outRowT_ne_rotIntW v p_lo j m x' hg _ 0 t ht),
            ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_outRowT_ne_rotIntW v p_lo j m x' hg _ 1 t ht)] at h0
        have hcc : cast (by unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]) (cast hAuxEq.symm ax) = ax := cast_cast_eq _ hAuxEq.symm _
        have hstep : ∀ x : ctx.RowTreeAux m, x = ax →
            (ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT v p_lo j m x' hg x 0) q =
             ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT v p_lo j m x' hg x 1) q) →
            ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT v p_lo j m x' hg ax 0) q =
            ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT v p_lo j m x' hg ax 1) q := by rintro _ rfl e; exact e
        exact hstep _ hcc h0
      · unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
        rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_outRowT_ne_rotIntW v p_lo j m x' hg _ 0 t ht),
            ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_outRowT_ne_rotIntW v p_lo j m x' hg _ 1 t ht)]
        exact h hg _ q
    · rw [ctx.evalAuxCellAt_empty_aux K ι _ v (.outRowT p_lo j m) x'
        ⟨fun i => Fin.elim0 i⟩ ⟨fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_neg hg]) ax)⟩]
      unfold SlotOK; dsimp only; rw [if_pos (fun hg' => absurd hg' hg)]
  | outTerm p_lo j =>
    by_cases hg : ctx.isGoodAt v p_lo x'
    · have hInt : IsEmpty (ctx.CellIntAt v (.outTerm p_lo j) x') := ⟨fun i => Fin.elim0 i⟩
      have hAuxEq : ctx.CellAuxAt v (.outTerm p_lo j) x' = (Fin ctx.L_slices × Fin ctx.w₀) := by
        unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_pos hg]
      unfold evalAuxCellAt
      rw [Finset.sum_eq_single (fun i => hInt.elim i)
        (fun f _ hne => absurd (funext fun i => hInt.elim i) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hterm : ∀ ax : ctx.CellAuxAt v (.outTerm p_lo j) x',
          let s := cast hAuxEq ax
          ι (ctx.auxTab (ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax) fun p =>
            let sl := ⟨p.1 / ctx.u, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 ((ctx.auxArity_eq_mul _).trans (mul_comm _ _)))⟩
            ctx.evalSlot (fun i => hInt.elim i) (ctx.mergeAtomA nonRotA rotIntA)
              (ctx.auxSlotTargetAt v (.outTerm p_lo j) x' ax sl) ⟨p.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩) =
          if Option.elim (ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j s.1 s.2)
              (∀ q : Fin ctx.u, nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j s.1 s.2) q = false)
              (fun ep => ∀ q : Fin ctx.u,
                nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j s.1 s.2) q =
                  ctx.evalTargetNR nonRotA (ctx.auxTarget_outTerm_used v p_lo j x' hg s.1 ep) q)
          then (1 : K) else 0 := by
        intro ax; dsimp only
        cases ho : ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j (cast hAuxEq ax).1 (cast hAuxEq ax).2 with
        | none =>
          have ht0 : (ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax).1 = 0 := by
            unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
            change (Option.elim (ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j (cast hAuxEq ax).1 (cast hAuxEq ax).2)
              (⟨0, _⟩ : Fin ctx.numAuxTypes) (fun _ => ⟨2, _⟩)).1 = 0
            rw [ho]; rfl
          rw [ctx.auxTab_eval_zero ι _ ht0]
          apply if_congr _ rfl rfl
          simp only [Option.elim_none]
          refine forall_congr' fun q => ?_
          unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg, dif_pos (Nat.div_eq_of_lt q.2)]
          dsimp only [evalSlot, mergeAtomA]
          exact Eq.to_iff (congrArg (· = false) (congrArg (nonRotA _) (Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt q.2))))
        | some ep =>
          have ht2 : (ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax).1 = 2 := by
            unfold cellAuxTypeAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg]
            change (Option.elim (ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j (cast hAuxEq ax).1 (cast hAuxEq ax).2)
              (⟨0, _⟩ : Fin ctx.numAuxTypes) (fun _ => ⟨2, _⟩)).1 = 2
            rw [ho]; rfl
          rw [ctx.auxTab_eval_two ι _ ht2]
          apply if_congr _ rfl rfl
          simp only [Option.elim_some]
          refine forall_congr' fun q => ?_
          have hd0 : q.1 / ctx.u = 0 := Nat.div_eq_of_lt q.2
          have hd1 : (ctx.u + q.1) / ctx.u = 1 := by rw [Nat.add_div_left _ ctx.hu1, Nat.div_eq_of_lt q.2]
          have hq1 : (⟨(ctx.u + q.1) % ctx.u, Nat.mod_lt _ ctx.hu1⟩ : Fin ctx.u) = q := Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt q.2])
          have hpc2 : ctx.auxPortCount (ctx.cellAuxTypeAt v (.outTerm p_lo j) x' ax) = 2 := by
            unfold auxPortCount; rw [dif_pos (by omega), if_pos ht2]
          have hL : ctx.evalSlot (fun i => hInt.elim i) (ctx.mergeAtomA nonRotA rotIntA)
              (ctx.auxSlotTargetAt v (.outTerm p_lo j) x' ax ⟨q.1 / ctx.u, by rw [hd0, hpc2]; omega⟩) ⟨q.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩ =
              nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j (cast hAuxEq ax).1 (cast hAuxEq ax).2) q := by
            unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg, dif_pos hd0]
            dsimp only [evalSlot, mergeAtomA]
            exact congrArg (nonRotA _) (Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt q.2))
          have hR : ctx.evalSlot (fun i => hInt.elim i) (ctx.mergeAtomA nonRotA rotIntA)
              (ctx.auxSlotTargetAt v (.outTerm p_lo j) x' ax ⟨(ctx.u + q.1) / ctx.u, by rw [hd1, hpc2]; omega⟩) ⟨(ctx.u + q.1) % ctx.u, Nat.mod_lt _ ctx.hu1⟩ =
              ctx.evalTargetNR nonRotA (ctx.auxTarget_outTerm_used v p_lo j x' hg (cast hAuxEq ax).1 ep) q := by
            unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only; rw [dif_pos hg, dif_neg (by dsimp only; omega)]
            rw [hq1]
            split
            · rename_i ho0; rw [ho] at ho0; cases ho0
            · rename_i ep' ho0
              have hep : ep' = ep := Option.some.inj (ho0.symm.trans ho)
              subst hep
              exact ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q
                (fun t ht => ctx.auxTarget_outTerm_used_ne_rotIntW v p_lo j x' hg _ ep' t ht)
          rw [hL, hR]
      refine (Finset.prod_congr rfl fun ax _ => hterm ax).trans ?_
      rw [prod_ite_one_zero]
      refine if_congr ⟨fun h _ s => ?_, fun h ax => h hg (cast hAuxEq ax)⟩ rfl rfl
      have h0 := h (cast hAuxEq.symm s)
      have hcc : cast hAuxEq (cast hAuxEq.symm s) = s := cast_symm_cancel hAuxEq s
      have hstep : ∀ s' : Fin ctx.L_slices × Fin ctx.w₀, s' = s →
          Option.elim (ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j s'.1 s'.2)
            (∀ q : Fin ctx.u, nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j s'.1 s'.2) q = false)
            (fun ep => ∀ q : Fin ctx.u,
              nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j s'.1 s'.2) q =
                ctx.evalTargetNR nonRotA (ctx.auxTarget_outTerm_used v p_lo j x' hg s'.1 ep) q) →
          Option.elim (ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j s.1 s.2)
            (∀ q : Fin ctx.u, nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j s.1 s.2) q = false)
            (fun ep => ∀ q : Fin ctx.u,
              nonRotA (ctx.nrOutRowRoot ⟨(v, p_lo, x'), hg⟩ j s.1 s.2) q =
                ctx.evalTargetNR nonRotA (ctx.auxTarget_outTerm_used v p_lo j x' hg s.1 ep) q) := by
        rintro _ rfl e; exact e
      exact hstep _ hcc h0
    · rw [ctx.evalAuxCellAt_empty_aux K ι _ v (.outTerm p_lo j) x'
        ⟨fun i => Fin.elim0 i⟩ ⟨fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_neg hg]) ax)⟩]
      unfold SlotOK; dsimp only; rw [if_pos (fun hg' => absurd hg' hg)]
  | contUpT p_lo cIdx m =>
    have hInt : IsEmpty (ctx.CellIntAt v (.contUpT p_lo cIdx m) x') := ⟨fun i => Fin.elim0 i⟩
    have hAuxEq : ctx.CellAuxAt v (.contUpT p_lo cIdx m) x' = ctx.ContUpAux v p_lo cIdx m x' := by
      unfold CellAuxAt; rw [if_neg hnf]
    have ht2 : ∀ ax : ctx.CellAuxAt v (.contUpT p_lo cIdx m) x', (ctx.cellAuxTypeAt v (.contUpT p_lo cIdx m) x' ax).1 = 2 := by
      intro ax; unfold cellAuxTypeAt; rw [dif_neg hnf]
    rw [ctx.evalAuxCellAt_idWire K ι _ v (.contUpT p_lo cIdx m) x' hInt ht2]
    refine if_congr ⟨fun h ax q => ?_, fun h ax q => ?_⟩ rfl rfl
    · have h0 := h (cast hAuxEq.symm ax) q
      unfold auxSlotTargetAt at h0; rw [dif_neg hnf] at h0; dsimp only at h0
      rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_contUpT_ne_rotIntW v p_lo cIdx m x' _ 0 t ht),
          ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_contUpT_ne_rotIntW v p_lo cIdx m x' _ 1 t ht)] at h0
      have hcc : cast (by unfold CellAuxAt; rw [if_neg hnf]) (cast hAuxEq.symm ax) = ax := cast_cast_eq _ hAuxEq.symm _
      have hstep : ∀ x : ctx.ContUpAux v p_lo cIdx m x', x = ax →
          (ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT v p_lo cIdx m x' x 0) q =
           ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT v p_lo cIdx m x' x 1) q) →
          ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT v p_lo cIdx m x' ax 0) q =
          ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT v p_lo cIdx m x' ax 1) q := by rintro _ rfl e; exact e
      exact hstep _ hcc h0
    · unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only
      rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_contUpT_ne_rotIntW v p_lo cIdx m x' _ 0 t ht),
          ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_contUpT_ne_rotIntW v p_lo cIdx m x' _ 1 t ht)]
      exact h _ q
  | contLoT p_lo cIdx m =>
    have hInt : IsEmpty (ctx.CellIntAt v (.contLoT p_lo cIdx m) x') := ⟨fun i => Fin.elim0 i⟩
    have hAuxEq : ctx.CellAuxAt v (.contLoT p_lo cIdx m) x' = ctx.ContLoAux v p_lo cIdx m x' := by
      unfold CellAuxAt; rw [if_neg hnf]
    have ht2 : ∀ ax : ctx.CellAuxAt v (.contLoT p_lo cIdx m) x', (ctx.cellAuxTypeAt v (.contLoT p_lo cIdx m) x' ax).1 = 2 := by
      intro ax; unfold cellAuxTypeAt; rw [dif_neg hnf]
    rw [ctx.evalAuxCellAt_idWire K ι _ v (.contLoT p_lo cIdx m) x' hInt ht2]
    refine if_congr ⟨fun h ax q => ?_, fun h ax q => ?_⟩ rfl rfl
    · have h0 := h (cast hAuxEq.symm ax) q
      unfold auxSlotTargetAt at h0; rw [dif_neg hnf] at h0; dsimp only at h0
      rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_contLoT_ne_rotIntW v p_lo cIdx m x' _ 0 t ht),
          ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_contLoT_ne_rotIntW v p_lo cIdx m x' _ 1 t ht)] at h0
      have hcc : cast (by unfold CellAuxAt; rw [if_neg hnf]) (cast hAuxEq.symm ax) = ax := cast_cast_eq _ hAuxEq.symm _
      have hstep : ∀ x : ctx.ContLoAux v p_lo cIdx m x', x = ax →
          (ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT v p_lo cIdx m x' x 0) q =
           ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT v p_lo cIdx m x' x 1) q) →
          ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT v p_lo cIdx m x' ax 0) q =
          ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT v p_lo cIdx m x' ax 1) q := by rintro _ rfl e; exact e
      exact hstep _ hcc h0
    · unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only
      rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_contLoT_ne_rotIntW v p_lo cIdx m x' _ 0 t ht),
          ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_contLoT_ne_rotIntW v p_lo cIdx m x' _ 1 t ht)]
      exact h _ q
  | badTree sl m =>
    have hInt : IsEmpty (ctx.CellIntAt v (.badTree sl m) x') := ⟨fun i => Fin.elim0 i⟩
    have hAuxEq : ctx.CellAuxAt v (.badTree sl m) x' = ctx.BadTreeAux v sl m x' := by
      unfold CellAuxAt; rw [if_neg hnf]
    have ht2 : ∀ ax : ctx.CellAuxAt v (.badTree sl m) x', (ctx.cellAuxTypeAt v (.badTree sl m) x' ax).1 = 2 := by
      intro ax; unfold cellAuxTypeAt; rw [dif_neg hnf]
    rw [ctx.evalAuxCellAt_idWire K ι _ v (.badTree sl m) x' hInt ht2]
    refine if_congr ⟨fun h ax q => ?_, fun h ax q => ?_⟩ rfl rfl
    · have h0 := h (cast hAuxEq.symm ax) q
      unfold auxSlotTargetAt at h0; rw [dif_neg hnf] at h0; dsimp only at h0
      rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_badTree_ne_rotIntW v sl m x' _ 0 t ht),
          ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_badTree_ne_rotIntW v sl m x' _ 1 t ht)] at h0
      have hcc : cast (by unfold CellAuxAt; rw [if_neg hnf]) (cast hAuxEq.symm ax) = ax := cast_cast_eq _ hAuxEq.symm _
      have hstep : ∀ x : ctx.BadTreeAux v sl m x', x = ax →
          (ctx.evalTargetNR nonRotA (ctx.auxTarget_badTree v sl m x' x 0) q =
           ctx.evalTargetNR nonRotA (ctx.auxTarget_badTree v sl m x' x 1) q) →
          ctx.evalTargetNR nonRotA (ctx.auxTarget_badTree v sl m x' ax 0) q =
          ctx.evalTargetNR nonRotA (ctx.auxTarget_badTree v sl m x' ax 1) q := by rintro _ rfl e; exact e
      exact hstep _ hcc h0
    · unfold auxSlotTargetAt; rw [dif_neg hnf]; dsimp only
      rw [ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_badTree_ne_rotIntW v sl m x' _ 0 t ht),
          ctx.evalSlot_eq_evalTargetNR hInt nonRotA rotIntA _ q (fun t ht => ctx.auxTarget_badTree_ne_rotIntW v sl m x' _ 1 t ht)]
      exact h _ q

private def unitSeedStep (U : ctx.ActUnit) : UnitStep ctx.h_bad ctx.h_rc ctx.y :=
  if ctx.uIsBad U false then (if ctx.uIsBad U true then .bbCross else .bgCross)
  else (if ctx.uIsBad U true then .gbCross else .ggCross)

private lemma unitSeedStep_valid (U : ctx.ActUnit) :
    unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (ctx.unitSeedStep U) = true := by
  unfold unitSeedStep
  cases h1 : ctx.uIsBad U false <;> cases h2 : ctx.uIsBad U true <;> simp [unitStepValid]

private noncomputable def canonWireA
    (tethA : (T : ctx.TethInst) → Fin (ctx.width T.1.1 T.1.2) → Bool)
    (unitA : ctx.ActUnit → Fin ctx.u → Bool) :
    (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool
  | .tethW T => tethA T
  | .unitW d => unitA d.1.1
  | .inRowRootW gb a l ln =>
    Option.elim (ctx.inSlotEndpt gb a l ln) (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb a _ ep).1)
  | .inRowTreeW gb a l ln _ =>
    Option.elim (ctx.inSlotEndpt gb a l ln) (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb a _ ep).1)
  | .inRowAttW gb a l ln =>
    Option.elim (ctx.inSlotEndpt gb a l ln) (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb a _ ep).1)
  | .outRowAttW gb j l ln =>
    Option.elim (ctx.outSlotEndpt gb j l ln) (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb _ j ep).1)
  | .outRowTreeW gb j l ln _ =>
    Option.elim (ctx.outSlotEndpt gb j l ln) (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb _ j ep).1)
  | .outRowRootW gb j l ln =>
    Option.elim (ctx.outSlotEndpt gb j l ln) (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb _ j ep).1)
  | .rotIntW _ _ _ => fun _ => false

private noncomputable def canonNonRotA
    (tethA : (T : ctx.TethInst) → Fin (ctx.width T.1.1 T.1.2) → Bool)
    (unitA : ctx.ActUnit → Fin ctx.u → Bool) :
    (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool :=
  fun ao => ctx.canonWireA tethA unitA ao.1

private lemma outSlotEndpt_bvnPerm_val (gb : ctx.GoodBase) (a : Fin ctx.Y)
    (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) (unitA : ctx.ActUnit → Fin ctx.u → Bool) :
    Option.elim (ctx.outSlotEndpt gb (ctx.bvnPermEquiv gb l a) l lane)
      (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb _ (ctx.bvnPermEquiv gb l a) ep).1) =
    Option.elim (ctx.inSlotEndpt gb a l lane)
      (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb a _ ep).1) := by
  let j := ctx.bvnPermEquiv gb l a
  have ha : (ctx.bvnPermEquiv gb l).symm j = a := (ctx.bvnPermEquiv gb l).symm_apply_apply a
  unfold outSlotEndpt inSlotEndpt
  have hgen : ∀ (a' : Fin ctx.Y) (ha' : a' = a)
      (hp : ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) l a' = j),
      Option.elim (ctx.endptOfSlot gb a' j ⟨(l, lane), hp⟩)
        (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb a' j ep).1) =
      Option.elim (ctx.endptOfSlot gb a j ⟨(l, lane), rfl⟩)
        (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb a j ep).1) := by
    rintro _ rfl hp; rfl
  exact hgen _ ha _

private lemma canonNonRotA_ok
    (tethA : (T : ctx.TethInst) → Fin (ctx.width T.1.1 T.1.2) → Bool)
    (unitA : ctx.ActUnit → Fin ctx.u → Bool) :
    ctx.AllConstraintsOK (ctx.canonNonRotA tethA unitA) := by
  constructor
  · intro v _ ls hnr x'
    cases ls with
    | colSlot _ => trivial
    | zeroAct _ => trivial
    | rotVert _ _ => simp [isRotVertSlot] at hnr
    | inTerm p_lo a =>
      intro hg ax q
      change Option.elim (ctx.inSlotEndpt ⟨(v, p_lo, x'), hg⟩ a ax.1.1 ax.1.2)
        (fun _ => false) (fun ep => unitA (ctx.endptToUnit ⟨(v, p_lo, x'), hg⟩ a _ ep).1) q = false
      rw [ax.2]; rfl
    | inRowT p_lo a m =>
      intro hg ax q; unfold auxTarget_inRowT evalTargetNR; dsimp only
      split_ifs <;> rfl
    | outRowT p_lo j m =>
      intro hg ax q; unfold auxTarget_outRowT evalTargetNR; dsimp only
      split_ifs <;> rfl
    | outTerm p_lo j =>
      intro hg s
      cases ho : ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j s.1 s.2 with
      | none =>
        simp only [Option.elim_none]; intro q
        change Option.elim (ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j s.1 s.2)
          (fun _ => false) (fun ep => unitA (ctx.endptToUnit ⟨(v, p_lo, x'), hg⟩ _ j ep).1) q = false
        rw [ho]; rfl
      | some ep =>
        simp only [Option.elim_some]; intro q
        change Option.elim (ctx.outSlotEndpt ⟨(v, p_lo, x'), hg⟩ j s.1 s.2)
          (fun _ => false) (fun ep' => unitA (ctx.endptToUnit ⟨(v, p_lo, x'), hg⟩ _ j ep').1) q = _
        rw [ho]; unfold auxTarget_outTerm_used evalTargetNR; dsimp only
        split_ifs <;> rfl
    | contUpT p_lo cIdx m =>
      intro ax q; unfold auxTarget_contUpT evalTargetNR; dsimp only
      split_ifs <;> rfl
    | contLoT p_lo cIdx m =>
      intro ax q; unfold auxTarget_contLoT evalTargetNR; dsimp only
      split_ifs <;> rfl
    | badTree sl m =>
      intro ax q; unfold auxTarget_badTree evalTargetNR; dsimp only
      split_ifs <;> rfl
  · intro gb l a lane q
    exact congrFun (ctx.outSlotEndpt_bvnPerm_val gb a l lane unitA) q

private lemma eq_canon_badChain
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (hok : ctx.AllConstraintsOK nonRotA)
    (U : ctx.ActUnit) (isDst : Bool) (hbt : ctx.uIsBad U isDst = true)
    (st : UnitStep ctx.h_bad ctx.h_rc ctx.y)
    (hval : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true)
    (hst : st = .badRoot isDst ∨ ∃ lev : Fin ctx.h_bad, st = .badTree isDst lev) :
    nonRotA (ctx.nrUnitW ⟨(U, st), hval⟩) =
      nonRotA (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩) := by
  let unitA := fun U => nonRotA (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩)
  have hhb : 1 ≤ ctx.h_bad := by dsimp only [h_bad, hBadOf]; omega
  have hv_tree : ∀ l : Fin ctx.h_bad,
      unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.badTree isDst l : UnitStep ctx.h_bad ctx.h_rc ctx.y) = true :=
    fun _ => by cases isDst <;> exact hbt
  have hstep_m : ∀ (m : Fin (treeNumNodes ctx.h_bad))
      (hm : treeNodeAt ctx.h_bad (ctx.uBadLeaf U isDst) (treeNodeLev ctx.h_bad m) = m) (q : Fin ctx.u),
      let ax : ctx.BadTreeAux (ctx.uPos U isDst) (ctx.uColSlot U isDst) m (ctx.uXOut U isDst) :=
        ⟨(U, isDst), hbt, rfl, rfl, rfl, hm⟩
      ctx.evalTargetNR nonRotA (ctx.auxTarget_badTree (ctx.uPos U isDst) (ctx.uColSlot U isDst) m (ctx.uXOut U isDst) ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_badTree (ctx.uPos U isDst) (ctx.uColSlot U isDst) m (ctx.uXOut U isDst) ax 1) q :=
    fun m hm q => hok.1 (ctx.uPos U isDst) (ctx.uPos_not_frozen U isDst) (.badTree (ctx.uColSlot U isDst) m) rfl (ctx.uXOut U isDst)
      ⟨(U, isDst), hbt, rfl, rfl, rfl, hm⟩ q
  have htop_m : ∀ (m : Fin (treeNumNodes ctx.h_bad))
      (hm : treeNodeAt ctx.h_bad (ctx.uBadLeaf U isDst) (treeNodeLev ctx.h_bad m) = m)
      (hlev : (treeNodeLev ctx.h_bad m).1 = ctx.h_bad) (q : Fin ctx.u),
      nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨ctx.h_bad - 1, by omega⟩), hv_tree _⟩) q = unitA U q := by
    intro m hm hlev q
    have hs := hstep_m m hm q
    unfold auxTarget_badTree evalTargetNR at hs; dsimp only at hs
    have hne0 : ¬((treeNodeLev ctx.h_bad m).1 = 0) := by rw [hlev]; omega
    have hnl : ¬((treeNodeLev ctx.h_bad m).1 < ctx.h_bad) := by rw [hlev]; omega
    rw [if_pos rfl, dif_neg hne0, if_neg (by omega), dif_neg hnl] at hs; dsimp only at hs
    have hltm : (treeNodeLev ctx.h_bad m).1 - 1 < ctx.h_bad := by rw [hlev]; omega
    have hLw : nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨ctx.h_bad - 1, by omega⟩), hv_tree _⟩) q =
        ctx.mergeAtomA nonRotA (fun _ _ _ _ => false)
          (.unitW ⟨(U, .badTree isDst ⟨(treeNodeLev ctx.h_bad m).1 - 1, hltm⟩), hv_tree _⟩) ⟨q.1, q.2⟩ := by
      dsimp only [mergeAtomA]; congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW
      apply Subtype.ext; exact Prod.ext rfl (congrArg (UnitStep.badTree isDst) (Fin.ext (by dsimp only; rw [hlev])))
    refine hLw.trans (hs.trans ?_)
    by_cases hopp : ctx.uIsBad U (!isDst) = true
    · rw [dif_pos hopp]; dsimp only [mergeAtomA, unitA]
      have h12 : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = true := by
        cases h : isDst <;> rw [h] at hbt hopp <;> simp only [Bool.not_false, Bool.not_true] at hopp <;> exact ⟨by assumption, by assumption⟩
      have hseed : ctx.unitSeedStep U = .bbCross := by unfold unitSeedStep; rw [h12.1, h12.2]; rfl
      congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext; exact Prod.ext rfl hseed.symm
    · rw [dif_neg hopp]
      have hoppF : ctx.uIsBad U (!isDst) = false := Bool.eq_false_iff.mpr hopp
      by_cases hdst : isDst = true
      · rw [dif_pos hdst]; dsimp only [mergeAtomA, unitA]
        have hT : ctx.uIsBad U true = true := hdst ▸ hbt
        have hF : ctx.uIsBad U false = false := by rw [hdst] at hoppF; exact hoppF
        have hseed : ctx.unitSeedStep U = .gbCross := by unfold unitSeedStep; rw [hF, hT]; rfl
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext; exact Prod.ext rfl hseed.symm
      · rw [dif_neg hdst]; dsimp only [mergeAtomA, unitA]
        have hf : isDst = false := Bool.eq_false_iff.mpr hdst
        have hF : ctx.uIsBad U false = true := hf ▸ hbt
        have hT : ctx.uIsBad U true = false := by rw [hf] at hoppF; exact hoppF
        have hseed : ctx.unitSeedStep U = .bgCross := by unfold unitSeedStep; rw [hF, hT]; rfl
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext; exact Prod.ext rfl hseed.symm
  have htop : ∀ q : Fin ctx.u, nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨ctx.h_bad - 1, by omega⟩), hv_tree _⟩) q = unitA U q :=
    htop_m (treeNodeAt ctx.h_bad (ctx.uBadLeaf U isDst) ⟨ctx.h_bad, Nat.lt_succ_self _⟩)
      (by rw [treeNodeLev_nodeAt]) (congrArg Fin.val (treeNodeLev_nodeAt _ _ _))
  have hstep_mid : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k < ctx.h_bad) (m : Fin (treeNumNodes ctx.h_bad))
      (hm : treeNodeAt ctx.h_bad (ctx.uBadLeaf U isDst) (treeNodeLev ctx.h_bad m) = m)
      (hlev : (treeNodeLev ctx.h_bad m).1 = k) (q : Fin ctx.u),
      nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨k - 1, by omega⟩), hv_tree _⟩) q =
      nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨k, hk⟩), hv_tree _⟩) q := by
    intro k hk0 hk m hm hlev q
    have hs := hstep_m m hm q
    unfold auxTarget_badTree evalTargetNR at hs; dsimp only at hs
    have hne0 : ¬((treeNodeLev ctx.h_bad m).1 = 0) := by rw [hlev]; omega
    have hlt : (treeNodeLev ctx.h_bad m).1 < ctx.h_bad := by rw [hlev]; exact hk
    rw [if_pos rfl, dif_neg hne0, if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
    have h1 : nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨k - 1, by omega⟩), hv_tree _⟩) q =
        nonRotA ⟨.unitW ⟨(U, .badTree isDst ⟨(treeNodeLev ctx.h_bad m).1 - 1, by omega⟩), hv_tree _⟩, fun _ _ _ h => by cases h⟩ q := by
      congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
      exact Prod.ext rfl (congrArg (UnitStep.badTree isDst) (Fin.ext (by dsimp only; rw [hlev])))
    have h2 : nonRotA ⟨.unitW ⟨(U, .badTree isDst ⟨(treeNodeLev ctx.h_bad m).1, hlt⟩), hv_tree _⟩, fun _ _ _ h => by cases h⟩ q =
        nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨k, hk⟩), hv_tree _⟩) q := by
      congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
      exact Prod.ext rfl (congrArg (UnitStep.badTree isDst) (Fin.ext (by dsimp only; rw [hlev])))
    exact h1.trans (hs.trans h2)
  have hdown : ∀ (d : ℕ) (hd : d < ctx.h_bad) (q : Fin ctx.u),
      nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨ctx.h_bad - 1 - d, by omega⟩), hv_tree _⟩) q = unitA U q := by
    intro d
    induction d with
    | zero => intro _ q; exact htop q
    | succ d ih =>
      intro hd q; have hprev := ih (by omega) q
      have hmid := hstep_mid (ctx.h_bad - 1 - d) (by omega) (by omega)
        (treeNodeAt ctx.h_bad (ctx.uBadLeaf U isDst) ⟨ctx.h_bad - 1 - d, by omega⟩)
        (by rw [treeNodeLev_nodeAt]) (congrArg Fin.val (treeNodeLev_nodeAt _ _ _)) q
      have heq : (⟨ctx.h_bad - 1 - (d + 1), by omega⟩ : Fin ctx.h_bad) = ⟨ctx.h_bad - 1 - d - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hgen : ∀ (l₁ l₂ : Fin ctx.h_bad) (hl : l₁ = l₂)
          (hv₁ : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.badTree isDst l₁) = true)
          (hv₂ : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.badTree isDst l₂) = true),
          nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst l₁), hv₁⟩) q =
          nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst l₂), hv₂⟩) q := by rintro _ _ rfl _ _; rfl
      exact (hgen _ _ heq _ _).trans (hmid.trans ((hgen _ _ (Fin.ext rfl) _ _).trans hprev))
  rcases hst with rfl | ⟨lev, rfl⟩
  · have hzero_m : ∀ (m : Fin (treeNumNodes ctx.h_bad))
        (hm : treeNodeAt ctx.h_bad (ctx.uBadLeaf U isDst) (treeNodeLev ctx.h_bad m) = m)
        (hlev : (treeNodeLev ctx.h_bad m).1 = 0) (q : Fin ctx.u),
        nonRotA (ctx.nrUnitW ⟨(U, .badRoot isDst), hval⟩) q =
        nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨ctx.h_bad - 1 - (ctx.h_bad - 1), by omega⟩), hv_tree _⟩) q := by
      intro m hm hlev q
      have hs := hstep_m m hm q
      unfold auxTarget_badTree evalTargetNR at hs; dsimp only at hs
      have hlt : (treeNodeLev ctx.h_bad m).1 < ctx.h_bad := by rw [hlev]; omega
      rw [if_pos rfl, dif_pos hlev, if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
      have h0 : nonRotA ⟨.unitW ⟨(U, .badTree isDst ⟨(treeNodeLev ctx.h_bad m).1, hlt⟩), hv_tree _⟩, fun _ _ _ h => by cases h⟩ q =
          nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst ⟨ctx.h_bad - 1 - (ctx.h_bad - 1), by omega⟩), hv_tree _⟩) q := by
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
        exact Prod.ext rfl (congrArg (UnitStep.badTree isDst) (Fin.ext (by dsimp only; rw [hlev]; omega)))
      exact hs.trans h0
    funext q
    exact (hzero_m (treeNodeAt ctx.h_bad (ctx.uBadLeaf U isDst) ⟨0, Nat.succ_pos _⟩)
      (by rw [treeNodeLev_nodeAt]) (congrArg Fin.val (treeNodeLev_nodeAt _ _ _)) q).trans
      (hdown (ctx.h_bad - 1) (by omega) q)
  · have hd : ctx.h_bad - 1 - lev.1 < ctx.h_bad := by omega
    have hEq : (⟨ctx.h_bad - 1 - (ctx.h_bad - 1 - lev.1), by omega⟩ : Fin ctx.h_bad) = lev :=
      Fin.ext (by dsimp only; omega)
    funext q
    have hgen : ∀ (l' : Fin ctx.h_bad) (hl : l' = lev) (hv : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.badTree isDst l') = true),
        nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst l'), hv⟩) q = unitA U q →
        nonRotA (ctx.nrUnitW ⟨(U, .badTree isDst lev), hval⟩) q = unitA U q := by rintro _ rfl _ e; exact e
    exact hgen _ hEq _ (hdown (ctx.h_bad - 1 - lev.1) hd q)

private lemma eq_canon_contChain
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (hok : ctx.AllConstraintsOK nonRotA)
    (U : ctx.ActUnit) (isDst : Bool) (hg : ctx.uIsBad U isDst = false) (hopp : ctx.uIsBad U (!isDst) = true)
    (st : UnitStep ctx.h_bad ctx.h_rc ctx.y)
    (hval : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st = true)
    (hst : (∃ lev : Fin ctx.h_rc, st = .contLo isDst lev) ∨ st = .contBridge isDst ∨
      (∃ lev : Fin ctx.y, st = .contUp isDst lev) ∨ st = .contUpAtt isDst) :
    nonRotA (ctx.nrUnitW ⟨(U, st), hval⟩) =
      nonRotA (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩) := by
  let unitA := fun U => nonRotA (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩)
  have hhrc : 1 ≤ ctx.h_rc := by dsimp only [h_rc, hRcOf]; omega
  have hy1 : 1 ≤ ctx.y := ctx.hy1
  let cIdx : Fin ctx.Y := ⟨ctx.contactOff (ctx.uPos U isDst) (ctx.uActIdx U isDst) (ctx.uSubC U isDst),
    lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ctx.uOutTerm_good_spec U isDst hg).2.2) (Nat.div_le_self _ _)⟩
  let rcLeaf : Fin (2 ^ ctx.h_rc) := ⟨ctx.uRelCode U isDst, lt_of_lt_of_le (ctx.uRelCode_spec U isDst).1 ctx.Krc_le_pow_hRc⟩
  let upLeaf : Fin (2 ^ ctx.y) := ⟨ctx.uOutSlotOff U, lt_trans (ctx.uOutTerm_good_spec U isDst hg).1 (ctx.qOfEdge_lt_Y U.1.1 U.2.1)⟩
  have hstep_lo : ∀ (k : ℕ) (hk : k ≤ ctx.h_rc) (q : Fin ctx.u),
      let m := treeNodeAt ctx.h_rc rcLeaf ⟨k, Nat.lt_succ_of_le hk⟩
      let ax : ctx.ContLoAux (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) :=
        ⟨(U, isDst), hg, hopp, rfl, rfl, rfl, rfl, by rw [treeNodeLev_nodeAt]⟩
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) ax 1) q :=
    fun k hk q => hok.1 (ctx.uPos U isDst) (ctx.uPos_not_frozen U isDst) (.contLoT (ctx.uPLo U isDst) cIdx _) rfl (ctx.uXOut U isDst) _ q
  have hstep_up : ∀ (k : ℕ) (hk : k ≤ ctx.y) (q : Fin ctx.u),
      let m := treeNodeAt ctx.y upLeaf ⟨k, Nat.lt_succ_of_le hk⟩
      let ax : ctx.ContUpAux (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) :=
        ⟨(U, isDst), ⟨hg, hopp, rfl, rfl, rfl, rfl, by rw [treeNodeLev_nodeAt]⟩⟩
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT (ctx.uPos U isDst) (ctx.uPLo U isDst) cIdx m (ctx.uXOut U isDst) ax 1) q :=
    fun k hk q => hok.1 (ctx.uPos U isDst) (ctx.uPos_not_frozen U isDst) (.contUpT (ctx.uPLo U isDst) cIdx _) rfl (ctx.uXOut U isDst) _ q
  have hv_valid : ∀ st' : UnitStep ctx.h_bad ctx.h_rc ctx.y,
      ((∃ l, st' = .contLo isDst l) ∨ st' = .contBridge isDst ∨ (∃ l, st' = .contUp isDst l) ∨ st' = .contUpAtt isDst) →
      unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) st' = true := by
    intro st' hst'; rcases hst' with ⟨l, rfl⟩ | rfl | ⟨l, rfl⟩ | rfl <;>
      (cases hb : isDst <;> rw [hb] at hg hopp <;> simp only [Bool.not_false, Bool.not_true] at hopp <;> simp [unitStepValid, hg, hopp])
  have hlo_down : ∀ (d : ℕ) (hd : d < ctx.h_rc),
      nonRotA (ctx.nrUnitW ⟨(U, .contLo isDst ⟨ctx.h_rc - 1 - d, by omega⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩) = unitA U := by
    intro d
    induction d with
    | zero =>
      intro _; funext q
      let m := treeNodeAt ctx.h_rc rcLeaf ⟨ctx.h_rc, Nat.lt_succ_of_le le_rfl⟩
      have hs := hstep_lo ctx.h_rc le_rfl q
      change ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT _ _ _ m _ _ 0) q =
        ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT _ _ _ m _ _ 1) q at hs
      unfold auxTarget_contLoT evalTargetNR at hs; dsimp only at hs
      have hlev : (treeNodeLev ctx.h_rc m).1 = ctx.h_rc := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
      rw [if_pos rfl, dif_neg (by rw [hlev]; omega), if_neg (by omega), dif_neg (by rw [hlev]; omega)] at hs
      dsimp only at hs
      have hL : nonRotA (ctx.nrUnitW ⟨(U, .contLo isDst ⟨ctx.h_rc - 1 - 0, by omega⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩) q =
          ctx.mergeAtomA nonRotA (fun _ _ _ _ => false)
            (.unitW ⟨(U, .contLo isDst ⟨(treeNodeLev ctx.h_rc m).1 - 1, by rw [hlev]; omega⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩) ⟨q.1, q.2⟩ := by
        dsimp only [mergeAtomA]; congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
        exact Prod.ext rfl (congrArg (UnitStep.contLo isDst) (Fin.ext (by dsimp only; rw [hlev]; omega)))
      refine hL.trans (hs.trans ?_)
      by_cases hdst : isDst = true
      · rw [dif_pos hdst]; dsimp only [mergeAtomA, unitA]
        have hT : ctx.uIsBad U true = false := hdst ▸ hg
        have hF : ctx.uIsBad U false = true := by rw [hdst] at hopp; exact hopp
        have hseed : ctx.unitSeedStep U = .bgCross := by unfold unitSeedStep; rw [hF, hT]; rfl
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext; exact Prod.ext rfl hseed.symm
      · rw [dif_neg hdst]; dsimp only [mergeAtomA, unitA]
        have hf : isDst = false := Bool.eq_false_iff.mpr hdst
        have hF : ctx.uIsBad U false = false := hf ▸ hg
        have hT : ctx.uIsBad U true = true := by rw [hf] at hopp; exact hopp
        have hseed : ctx.unitSeedStep U = .gbCross := by unfold unitSeedStep; rw [hF, hT]; rfl
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext; exact Prod.ext rfl hseed.symm
    | succ d ih =>
      intro hd; have hprev := ih (by omega); funext q
      have hk : ctx.h_rc - 1 - d ≤ ctx.h_rc := by omega
      let m := treeNodeAt ctx.h_rc rcLeaf ⟨ctx.h_rc - 1 - d, Nat.lt_succ_of_le hk⟩
      have hs := hstep_lo (ctx.h_rc - 1 - d) hk q
      change ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT _ _ _ m _ _ 0) q =
        ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT _ _ _ m _ _ 1) q at hs
      unfold auxTarget_contLoT evalTargetNR at hs; dsimp only at hs
      have hlev : (treeNodeLev ctx.h_rc m).1 = ctx.h_rc - 1 - d := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
      have hlt : (treeNodeLev ctx.h_rc m).1 < ctx.h_rc := by rw [hlev]; omega
      rw [if_pos rfl, dif_neg (by rw [hlev]; omega), if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
      have h1 : nonRotA (ctx.nrUnitW ⟨(U, .contLo isDst ⟨ctx.h_rc - 1 - (d + 1), by omega⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩) q =
          nonRotA ⟨.unitW ⟨(U, .contLo isDst ⟨(treeNodeLev ctx.h_rc m).1 - 1, by omega⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩, fun _ _ _ h => by cases h⟩ q := by
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
        exact Prod.ext rfl (congrArg (UnitStep.contLo isDst) (Fin.ext (by dsimp only; rw [hlev]; omega)))
      have h2 : nonRotA ⟨.unitW ⟨(U, .contLo isDst ⟨(treeNodeLev ctx.h_rc m).1, hlt⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩, fun _ _ _ h => by cases h⟩ q =
          nonRotA (ctx.nrUnitW ⟨(U, .contLo isDst ⟨ctx.h_rc - 1 - d, by omega⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩) q := by
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
        exact Prod.ext rfl (congrArg (UnitStep.contLo isDst) (Fin.ext (by dsimp only; rw [hlev])))
      exact (h1.trans (hs.trans h2)).trans (congrFun hprev q)
  have hbridge : nonRotA (ctx.nrUnitW ⟨(U, .contBridge isDst), hv_valid _ (Or.inr (Or.inl rfl))⟩) = unitA U := by
    funext q
    let m := treeNodeAt ctx.h_rc rcLeaf ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩
    have hs := hstep_lo 0 (Nat.zero_le _) q
    change ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT _ _ _ m _ _ 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contLoT _ _ _ m _ _ 1) q at hs
    unfold auxTarget_contLoT evalTargetNR at hs; dsimp only at hs
    have hlev : (treeNodeLev ctx.h_rc m).1 = 0 := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
    have hlt : (treeNodeLev ctx.h_rc m).1 < ctx.h_rc := by rw [hlev]; omega
    rw [if_pos rfl, dif_pos hlev, if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
    have h0 : nonRotA ⟨.unitW ⟨(U, .contLo isDst ⟨(treeNodeLev ctx.h_rc m).1, hlt⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩, fun _ _ _ h => by cases h⟩ q =
        nonRotA (ctx.nrUnitW ⟨(U, .contLo isDst ⟨ctx.h_rc - 1 - (ctx.h_rc - 1), by omega⟩), hv_valid _ (Or.inl ⟨_, rfl⟩)⟩) q := by
      congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
      exact Prod.ext rfl (congrArg (UnitStep.contLo isDst) (Fin.ext (by dsimp only; rw [hlev]; omega)))
    exact (hs.trans h0).trans (congrFun (hlo_down (ctx.h_rc - 1) (by omega)) q)
  have hup_up : ∀ (k : ℕ) (hk : k < ctx.y),
      nonRotA (ctx.nrUnitW ⟨(U, .contUp isDst ⟨k, hk⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩) = unitA U := by
    intro k
    induction k with
    | zero =>
      intro hk; funext q
      let m := treeNodeAt ctx.y upLeaf ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩
      have hs := hstep_up 0 (Nat.zero_le _) q
      change ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT _ _ _ m _ _ 0) q =
        ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT _ _ _ m _ _ 1) q at hs
      unfold auxTarget_contUpT evalTargetNR at hs; dsimp only at hs
      have hlev : (treeNodeLev ctx.y m).1 = 0 := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
      have hlt : (treeNodeLev ctx.y m).1 < ctx.y := by rw [hlev]; exact hk
      rw [if_pos rfl, dif_pos hlev, if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
      have h0 : nonRotA (ctx.nrUnitW ⟨(U, .contUp isDst ⟨0, hk⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩) q =
          nonRotA ⟨.unitW ⟨(U, .contUp isDst ⟨(treeNodeLev ctx.y m).1, hlt⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩, fun _ _ _ h => by cases h⟩ q := by
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
        exact Prod.ext rfl (congrArg (UnitStep.contUp isDst) (Fin.ext (by dsimp only; rw [hlev])))
      exact (h0.trans hs.symm).trans (congrFun hbridge q)
    | succ k ih =>
      intro hk; have hprev := ih (by omega); funext q
      let m := treeNodeAt ctx.y upLeaf ⟨k + 1, Nat.lt_succ_of_le (le_of_lt hk)⟩
      have hs := hstep_up (k + 1) (le_of_lt hk) q
      change ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT _ _ _ m _ _ 0) q =
        ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT _ _ _ m _ _ 1) q at hs
      unfold auxTarget_contUpT evalTargetNR at hs; dsimp only at hs
      have hlev : (treeNodeLev ctx.y m).1 = k + 1 := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
      have hlt : (treeNodeLev ctx.y m).1 < ctx.y := by rw [hlev]; exact hk
      rw [if_pos rfl, dif_neg (by rw [hlev]; omega), if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
      have h1 : nonRotA (ctx.nrUnitW ⟨(U, .contUp isDst ⟨k + 1, hk⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩) q =
          nonRotA ⟨.unitW ⟨(U, .contUp isDst ⟨(treeNodeLev ctx.y m).1, hlt⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩, fun _ _ _ h => by cases h⟩ q := by
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
        exact Prod.ext rfl (congrArg (UnitStep.contUp isDst) (Fin.ext (by dsimp only; rw [hlev])))
      have h2 : nonRotA ⟨.unitW ⟨(U, .contUp isDst ⟨(treeNodeLev ctx.y m).1 - 1, by omega⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩, fun _ _ _ h => by cases h⟩ q =
          nonRotA (ctx.nrUnitW ⟨(U, .contUp isDst ⟨k, by omega⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩) q := by
        congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
        exact Prod.ext rfl (congrArg (UnitStep.contUp isDst) (Fin.ext (by dsimp only; rw [hlev]; omega)))
      exact (h1.trans (hs.symm.trans h2)).trans (congrFun hprev q)
  rcases hst with ⟨lev, rfl⟩ | rfl | ⟨lev, rfl⟩ | rfl
  · have hd : ctx.h_rc - 1 - lev.1 < ctx.h_rc := by omega
    have hEq : (⟨ctx.h_rc - 1 - (ctx.h_rc - 1 - lev.1), by omega⟩ : Fin ctx.h_rc) = lev :=
      Fin.ext (by dsimp only; omega)
    have hgen : ∀ (l' : Fin ctx.h_rc) (hl : l' = lev) (hv : unitStepValid (ctx.uIsBad U false) (ctx.uIsBad U true) (.contLo isDst l') = true),
        nonRotA (ctx.nrUnitW ⟨(U, .contLo isDst l'), hv⟩) = unitA U →
        nonRotA (ctx.nrUnitW ⟨(U, .contLo isDst lev), hval⟩) = unitA U := by rintro _ rfl _ e; exact e
    exact hgen _ hEq _ (hlo_down (ctx.h_rc - 1 - lev.1) hd)
  · exact hbridge
  · exact hup_up lev.1 lev.2
  · funext q
    let m := treeNodeAt ctx.y upLeaf ⟨ctx.y, Nat.lt_succ_of_le le_rfl⟩
    have hs := hstep_up ctx.y le_rfl q
    change ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT _ _ _ m _ _ 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_contUpT _ _ _ m _ _ 1) q at hs
    unfold auxTarget_contUpT evalTargetNR at hs; dsimp only at hs
    have hlev : (treeNodeLev ctx.y m).1 = ctx.y := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
    rw [if_pos rfl, dif_neg (by rw [hlev]; omega), if_neg (by omega), dif_neg (by rw [hlev]; omega)] at hs
    dsimp only [mergeAtomA] at hs
    have h2 : nonRotA ⟨.unitW ⟨(U, .contUp isDst ⟨(treeNodeLev ctx.y m).1 - 1, by rw [hlev]; omega⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩, fun _ _ _ h => by cases h⟩ q =
        nonRotA (ctx.nrUnitW ⟨(U, .contUp isDst ⟨ctx.y - 1, by omega⟩), hv_valid _ (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))⟩) q := by
      congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
      exact Prod.ext rfl (congrArg (UnitStep.contUp isDst) (Fin.ext (by dsimp only; rw [hlev])))
    exact (hs.symm.trans h2).trans (congrFun (hup_up (ctx.y - 1) (by omega)) q)

private lemma eq_canon_unitAll
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (hok : ctx.AllConstraintsOK nonRotA) (d : ctx.UnitWireData) :
    nonRotA (ctx.nrUnitW d) =
      nonRotA (ctx.nrUnitW ⟨(d.1.1, ctx.unitSeedStep d.1.1), ctx.unitSeedStep_valid d.1.1⟩) := by
  rcases d with ⟨⟨U, st⟩, hval⟩
  cases st with
  | ggCross =>
    have h12 : ctx.uIsBad U false = false ∧ ctx.uIsBad U true = false := by
      simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
    congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
    refine Prod.ext rfl ?_; dsimp only [unitSeedStep]; simp [h12.1, h12.2]
  | bgCross =>
    have h12 : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = false := by
      simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
    congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
    refine Prod.ext rfl ?_; dsimp only [unitSeedStep]; simp [h12.1, h12.2]
  | gbCross =>
    have h12 : ctx.uIsBad U false = false ∧ ctx.uIsBad U true = true := by
      simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
    congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
    refine Prod.ext rfl ?_; dsimp only [unitSeedStep]; simp [h12.1, h12.2]
  | bbCross =>
    have h12 : ctx.uIsBad U false = true ∧ ctx.uIsBad U true = true := by
      simpa [unitStepValid, Bool.and_eq_true] using hval
    congr 1; apply Subtype.ext; apply congrArg AtomWireRaw.unitW; apply Subtype.ext
    refine Prod.ext rfl ?_; dsimp only [unitSeedStep]; simp [h12.1, h12.2]
  | badRoot b => exact ctx.eq_canon_badChain nonRotA hok U b (by cases b <;> exact hval) _ hval (Or.inl rfl)
  | badTree b l => exact ctx.eq_canon_badChain nonRotA hok U b (by cases b <;> exact hval) _ hval (Or.inr ⟨l, rfl⟩)
  | contLo b l =>
    have h12 : ctx.uIsBad U b = false ∧ ctx.uIsBad U (!b) = true := by
      cases b
      · simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
      · exact (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval : _ ∧ _).symm
    exact ctx.eq_canon_contChain nonRotA hok U b h12.1 h12.2 _ hval (Or.inl ⟨l, rfl⟩)
  | contBridge b =>
    have h12 : ctx.uIsBad U b = false ∧ ctx.uIsBad U (!b) = true := by
      cases b
      · simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
      · exact (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval : _ ∧ _).symm
    exact ctx.eq_canon_contChain nonRotA hok U b h12.1 h12.2 _ hval (Or.inr (Or.inl rfl))
  | contUp b l =>
    have h12 : ctx.uIsBad U b = false ∧ ctx.uIsBad U (!b) = true := by
      cases b
      · simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
      · exact (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval : _ ∧ _).symm
    exact ctx.eq_canon_contChain nonRotA hok U b h12.1 h12.2 _ hval (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))
  | contUpAtt b =>
    have h12 : ctx.uIsBad U b = false ∧ ctx.uIsBad U (!b) = true := by
      cases b
      · simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval
      · exact (by simpa [unitStepValid, Bool.and_eq_true, Bool.not_eq_true'] using hval : _ ∧ _).symm
    exact ctx.eq_canon_contChain nonRotA hok U b h12.1 h12.2 _ hval (Or.inr (Or.inr (Or.inr rfl)))

private lemma eq_canon_outRow
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (hok : ctx.AllConstraintsOK nonRotA) (gb : ctx.GoodBase) (j : Fin ctx.Y)
    (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) :
    let unitA := fun U => nonRotA (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩)
    let target := Option.elim (ctx.outSlotEndpt gb j l lane) (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb _ j ep).1)
    nonRotA (ctx.nrOutRowRoot gb j l lane) = target ∧
    (∀ lev : Fin ctx.h_row, nonRotA (ctx.nrOutRowTree gb j l lane lev) = target) ∧
    nonRotA (ctx.nrOutRowAtt gb j l lane) = target := by
  intro unitA target
  have hhr : 1 ≤ ctx.h_row := by dsimp only [h_row, hRowOf]; omega
  have hgb_eq : (⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ : ctx.GoodBase) = gb := Subtype.ext rfl
  have hRoot : nonRotA (ctx.nrOutRowRoot gb j l lane) = target := by
    have h0 := hok.1 gb.1.1 gb.2.1 (.outTerm gb.1.2.1 j) rfl gb.1.2.2 gb.2 (l, lane)
    dsimp only [target]
    cases ho : ctx.outSlotEndpt gb j l lane with
    | none =>
      funext q
      have hgen : ∀ (gb' : ctx.GoodBase) (he : gb' = gb),
          Option.elim (ctx.outSlotEndpt gb' j l lane)
            (∀ q : Fin ctx.u, nonRotA (ctx.nrOutRowRoot gb' j l lane) q = false)
            (fun ep => ∀ q : Fin ctx.u, nonRotA (ctx.nrOutRowRoot gb' j l lane) q =
              ctx.evalTargetNR nonRotA (ctx.auxTarget_outTerm_used gb'.1.1 gb'.1.2.1 j gb'.1.2.2 gb'.2 l ep) q) →
          nonRotA (ctx.nrOutRowRoot gb j l lane) q = false := by
        rintro _ rfl h; rw [ho] at h; exact h q
      exact hgen _ hgb_eq h0
    | some ep =>
      funext q
      have hgen : ∀ (gb' : ctx.GoodBase) (he : gb' = gb),
          Option.elim (ctx.outSlotEndpt gb' j l lane)
            (∀ q : Fin ctx.u, nonRotA (ctx.nrOutRowRoot gb' j l lane) q = false)
            (fun ep' => ∀ q : Fin ctx.u, nonRotA (ctx.nrOutRowRoot gb' j l lane) q =
              ctx.evalTargetNR nonRotA (ctx.auxTarget_outTerm_used gb'.1.1 gb'.1.2.1 j gb'.1.2.2 gb'.2 l ep') q) →
          nonRotA (ctx.nrOutRowRoot gb j l lane) q =
            ctx.evalTargetNR nonRotA (ctx.auxTarget_outTerm_used gb.1.1 gb.1.2.1 j gb.1.2.2 gb.2 l ep) q := by
        rintro _ rfl h; rw [ho] at h; exact h q
      rw [hgen _ hgb_eq h0]; unfold auxTarget_outTerm_used evalTargetNR; dsimp only
      split_ifs <;> exact congrFun (ctx.eq_canon_unitAll nonRotA hok _) q
  let leaf : Fin (2 ^ ctx.h_row) := ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩
  have hstep_o : ∀ (k : ℕ) (hk : k ≤ ctx.h_row) (q : Fin ctx.u),
      let m := treeNodeAt ctx.h_row leaf ⟨k, Nat.lt_succ_of_le hk⟩
      let ax : ctx.RowTreeAux m := ⟨(l, lane), by rw [treeNodeLev_nodeAt]⟩
      ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT gb.1.1 gb.1.2.1 j m gb.1.2.2 gb.2 ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT gb.1.1 gb.1.2.1 j m gb.1.2.2 gb.2 ax 1) q :=
    fun k hk q => hok.1 gb.1.1 gb.2.1 (.outRowT gb.1.2.1 j _) rfl gb.1.2.2 gb.2 _ q
  have hTree : ∀ (k : ℕ) (hk : k < ctx.h_row), nonRotA (ctx.nrOutRowTree gb j l lane ⟨k, hk⟩) = target := by
    intro k
    induction k with
    | zero =>
      intro hk; funext q
      let m := treeNodeAt ctx.h_row leaf ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩
      have hs := hstep_o 0 (Nat.zero_le _) q
      change ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT _ _ _ m _ _ _ 0) q =
        ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT _ _ _ m _ _ _ 1) q at hs
      unfold auxTarget_outRowT evalTargetNR at hs; dsimp only at hs
      have hlev : (treeNodeLev ctx.h_row m).1 = 0 := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
      have hlt : (treeNodeLev ctx.h_row m).1 < ctx.h_row := by rw [hlev]; exact hk
      rw [if_pos rfl, dif_pos hlev, if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
      have h1 : nonRotA (ctx.nrOutRowTree gb j l lane ⟨0, hk⟩) q =
          nonRotA ⟨.outRowTreeW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ j l lane ⟨(treeNodeLev ctx.h_row m).1, hlt⟩, fun _ _ _ h => by cases h⟩ q := by
        congr 1; apply Subtype.ext; exact congrArg₂ (fun g lv => AtomWireRaw.outRowTreeW g j l lane lv) hgb_eq.symm (Fin.ext (by dsimp only; rw [hlev]))
      have h2 : nonRotA ⟨.outRowRootW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ j l lane, fun _ _ _ h => by cases h⟩ q = nonRotA (ctx.nrOutRowRoot gb j l lane) q := rfl
      exact (h1.trans (hs.symm.trans h2)).trans (congrFun hRoot q)
    | succ k ih =>
      intro hk; have hprev := ih (by omega); funext q
      let m := treeNodeAt ctx.h_row leaf ⟨k + 1, Nat.lt_succ_of_le (le_of_lt hk)⟩
      have hs := hstep_o (k + 1) (le_of_lt hk) q
      change ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT _ _ _ m _ _ _ 0) q =
        ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT _ _ _ m _ _ _ 1) q at hs
      unfold auxTarget_outRowT evalTargetNR at hs; dsimp only at hs
      have hlev : (treeNodeLev ctx.h_row m).1 = k + 1 := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
      have hlt : (treeNodeLev ctx.h_row m).1 < ctx.h_row := by rw [hlev]; exact hk
      rw [if_pos rfl, dif_neg (by rw [hlev]; omega), if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
      have h1 : nonRotA (ctx.nrOutRowTree gb j l lane ⟨k + 1, hk⟩) q =
          nonRotA ⟨.outRowTreeW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ j l lane ⟨(treeNodeLev ctx.h_row m).1, hlt⟩, fun _ _ _ h => by cases h⟩ q := by
        congr 1; apply Subtype.ext; exact congrArg₂ (fun g lv => AtomWireRaw.outRowTreeW g j l lane lv) hgb_eq.symm (Fin.ext (by dsimp only; rw [hlev]))
      have h2 : nonRotA ⟨.outRowTreeW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ j l lane ⟨(treeNodeLev ctx.h_row m).1 - 1, by omega⟩, fun _ _ _ h => by cases h⟩ q =
          nonRotA (ctx.nrOutRowTree gb j l lane ⟨k, by omega⟩) q := by
        congr 1; apply Subtype.ext; exact congrArg₂ (fun g lv => AtomWireRaw.outRowTreeW g j l lane lv) hgb_eq (Fin.ext (by dsimp only; rw [hlev]; omega))
      exact (h1.trans (hs.symm.trans h2)).trans (congrFun hprev q)
  have hAtt : nonRotA (ctx.nrOutRowAtt gb j l lane) = target := by
    funext q
    let m := treeNodeAt ctx.h_row leaf ⟨ctx.h_row, Nat.lt_succ_of_le le_rfl⟩
    have hs := hstep_o ctx.h_row le_rfl q
    change ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT _ _ _ m _ _ _ 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_outRowT _ _ _ m _ _ _ 1) q at hs
    unfold auxTarget_outRowT evalTargetNR at hs; dsimp only at hs
    have hlev : (treeNodeLev ctx.h_row m).1 = ctx.h_row := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
    rw [if_pos rfl, dif_neg (by rw [hlev]; omega), if_neg (by omega), dif_neg (by rw [hlev]; omega)] at hs
    dsimp only [mergeAtomA] at hs
    have h1 : nonRotA (ctx.nrOutRowAtt gb j l lane) q = nonRotA (ctx.nrOutRowAtt ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ j l lane) q := rfl
    have h2 : nonRotA ⟨.outRowTreeW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ j l lane ⟨(treeNodeLev ctx.h_row m).1 - 1, by rw [hlev]; omega⟩, fun _ _ _ h => by cases h⟩ q =
        nonRotA (ctx.nrOutRowTree gb j l lane ⟨ctx.h_row - 1, by omega⟩) q := by
      congr 1; apply Subtype.ext; exact congrArg₂ (fun g lv => AtomWireRaw.outRowTreeW g j l lane lv) hgb_eq (Fin.ext (by dsimp only; rw [hlev]))
    exact (h1.trans (hs.symm.trans h2)).trans (congrFun (hTree (ctx.h_row - 1) (by omega)) q)
  exact ⟨hRoot, fun lev => hTree lev.1 lev.2, hAtt⟩

private lemma eq_canon_inRow
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (hok : ctx.AllConstraintsOK nonRotA) (gb : ctx.GoodBase) (a : Fin ctx.Y)
    (l : Fin ctx.L_slices) (lane : Fin ctx.w₀) :
    let unitA := fun U => nonRotA (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩)
    let target := Option.elim (ctx.inSlotEndpt gb a l lane) (fun _ => false) (fun ep => unitA (ctx.endptToUnit gb a _ ep).1)
    nonRotA (ctx.nrInRowAtt gb a l lane) = target ∧
    (∀ lev : Fin ctx.h_row, nonRotA (ctx.nrInRowTree gb a l lane lev) = target) ∧
    nonRotA (ctx.nrInRowRoot gb a l lane) = target := by
  intro unitA target
  have hhr : 1 ≤ ctx.h_row := by dsimp only [h_row, hRowOf]; omega
  have hgb_eq : (⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ : ctx.GoodBase) = gb := Subtype.ext rfl
  have hAtt : nonRotA (ctx.nrInRowAtt gb a l lane) = target := by
    have hr : nonRotA (ctx.nrInRowAtt gb a l lane) = nonRotA (ctx.nrOutRowAtt gb (ctx.bvnPermEquiv gb l a) l lane) :=
      funext fun q => (hok.2 gb l a lane q).symm
    exact (hr.trans (ctx.eq_canon_outRow nonRotA hok gb (ctx.bvnPermEquiv gb l a) l lane).2.2).trans
      (ctx.outSlotEndpt_bvnPerm_val gb a l lane unitA)
  let leaf : Fin (2 ^ ctx.h_row) := ⟨lane.1, lt_of_lt_of_le lane.2 ctx.w0_le_pow_hRow⟩
  have hstep_i : ∀ (k : ℕ) (hk : k ≤ ctx.h_row) (q : Fin ctx.u),
      let m := treeNodeAt ctx.h_row leaf ⟨k, Nat.lt_succ_of_le hk⟩
      let ax : ctx.RowTreeAux m := ⟨(l, lane), by rw [treeNodeLev_nodeAt]⟩
      ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT gb.1.1 gb.1.2.1 a m gb.1.2.2 gb.2 ax 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT gb.1.1 gb.1.2.1 a m gb.1.2.2 gb.2 ax 1) q :=
    fun k hk q => hok.1 gb.1.1 gb.2.1 (.inRowT gb.1.2.1 a _) rfl gb.1.2.2 gb.2 _ q
  have hdown : ∀ (d : ℕ) (hd : d < ctx.h_row),
      nonRotA (ctx.nrInRowTree gb a l lane ⟨ctx.h_row - 1 - d, by omega⟩) = target := by
    intro d
    induction d with
    | zero =>
      intro _; funext q
      let m := treeNodeAt ctx.h_row leaf ⟨ctx.h_row, Nat.lt_succ_of_le le_rfl⟩
      have hs := hstep_i ctx.h_row le_rfl q
      change ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT _ _ _ m _ _ _ 0) q =
        ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT _ _ _ m _ _ _ 1) q at hs
      unfold auxTarget_inRowT evalTargetNR at hs; dsimp only at hs
      have hlev : (treeNodeLev ctx.h_row m).1 = ctx.h_row := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
      rw [if_pos rfl, dif_neg (by rw [hlev]; omega), if_neg (by omega), dif_neg (by rw [hlev]; omega)] at hs
      dsimp only [mergeAtomA] at hs
      have h1 : nonRotA (ctx.nrInRowTree gb a l lane ⟨ctx.h_row - 1, by omega⟩) q =
          nonRotA ⟨.inRowTreeW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ a l lane ⟨(treeNodeLev ctx.h_row m).1 - 1, by rw [hlev]; omega⟩, fun _ _ _ h => by cases h⟩ q := by
        congr 1; apply Subtype.ext; exact congrArg₂ (fun g lv => AtomWireRaw.inRowTreeW g a l lane lv) hgb_eq.symm (Fin.ext (by dsimp only; rw [hlev]))
      have h2 : nonRotA (ctx.nrInRowAtt ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ a l lane) q = nonRotA (ctx.nrInRowAtt gb a l lane) q := rfl
      exact (h1.trans (hs.trans h2)).trans (congrFun hAtt q)
    | succ d ih =>
      intro hd; have hprev := ih (by omega); funext q
      have hk : ctx.h_row - 1 - d ≤ ctx.h_row := by omega
      let m := treeNodeAt ctx.h_row leaf ⟨ctx.h_row - 1 - d, Nat.lt_succ_of_le hk⟩
      have hs := hstep_i (ctx.h_row - 1 - d) hk q
      change ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT _ _ _ m _ _ _ 0) q =
        ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT _ _ _ m _ _ _ 1) q at hs
      unfold auxTarget_inRowT evalTargetNR at hs; dsimp only at hs
      have hlev : (treeNodeLev ctx.h_row m).1 = ctx.h_row - 1 - d := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
      have hlt : (treeNodeLev ctx.h_row m).1 < ctx.h_row := by rw [hlev]; omega
      rw [if_pos rfl, dif_neg (by rw [hlev]; omega), if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
      have h1 : nonRotA (ctx.nrInRowTree gb a l lane ⟨ctx.h_row - 1 - (d + 1), by omega⟩) q =
          nonRotA ⟨.inRowTreeW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ a l lane ⟨(treeNodeLev ctx.h_row m).1 - 1, by omega⟩, fun _ _ _ h => by cases h⟩ q := by
        congr 1; apply Subtype.ext; exact congrArg₂ (fun g lv => AtomWireRaw.inRowTreeW g a l lane lv) hgb_eq.symm (Fin.ext (by dsimp only; rw [hlev]; omega))
      have h2 : nonRotA ⟨.inRowTreeW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ a l lane ⟨(treeNodeLev ctx.h_row m).1, hlt⟩, fun _ _ _ h => by cases h⟩ q =
          nonRotA (ctx.nrInRowTree gb a l lane ⟨ctx.h_row - 1 - d, by omega⟩) q := by
        congr 1; apply Subtype.ext; exact congrArg₂ (fun g lv => AtomWireRaw.inRowTreeW g a l lane lv) hgb_eq (Fin.ext (by dsimp only; rw [hlev]))
      exact (h1.trans (hs.trans h2)).trans (congrFun hprev q)
  have hTree : ∀ lev : Fin ctx.h_row, nonRotA (ctx.nrInRowTree gb a l lane lev) = target := by
    intro lev
    have hEq : (⟨ctx.h_row - 1 - (ctx.h_row - 1 - lev.1), by omega⟩ : Fin ctx.h_row) = lev :=
      Fin.ext (by dsimp only; omega)
    rw [← hEq]; exact hdown (ctx.h_row - 1 - lev.1) (by omega)
  have hRoot : nonRotA (ctx.nrInRowRoot gb a l lane) = target := by
    funext q
    let m := treeNodeAt ctx.h_row leaf ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩
    have hs := hstep_i 0 (Nat.zero_le _) q
    change ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT _ _ _ m _ _ _ 0) q =
      ctx.evalTargetNR nonRotA (ctx.auxTarget_inRowT _ _ _ m _ _ _ 1) q at hs
    unfold auxTarget_inRowT evalTargetNR at hs; dsimp only at hs
    have hlev : (treeNodeLev ctx.h_row m).1 = 0 := congrArg Fin.val (treeNodeLev_nodeAt _ _ _)
    have hlt : (treeNodeLev ctx.h_row m).1 < ctx.h_row := by rw [hlev]; omega
    rw [if_pos rfl, dif_pos hlev, if_neg (by omega), dif_pos hlt] at hs; dsimp only [mergeAtomA] at hs
    have h1 : nonRotA (ctx.nrInRowRoot gb a l lane) q = nonRotA ⟨.inRowRootW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ a l lane, fun _ _ _ h => by cases h⟩ q := rfl
    have h2 : nonRotA ⟨.inRowTreeW ⟨(gb.1.1, gb.1.2.1, gb.1.2.2), gb.2⟩ a l lane ⟨(treeNodeLev ctx.h_row m).1, hlt⟩, fun _ _ _ h => by cases h⟩ q =
        nonRotA (ctx.nrInRowTree gb a l lane ⟨0, by omega⟩) q := by
      congr 1; apply Subtype.ext; exact congrArg₂ (fun g lv => AtomWireRaw.inRowTreeW g a l lane lv) hgb_eq (Fin.ext (by dsimp only; rw [hlev]))
    exact (h1.trans (hs.trans h2)).trans (congrFun (hTree ⟨0, by omega⟩) q)
  exact ⟨hAtt, hTree, hRoot⟩

private lemma eq_canonNonRotA_of_ok
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (hok : ctx.AllConstraintsOK nonRotA) :
    nonRotA = ctx.canonNonRotA
      (fun T => nonRotA (ctx.nrTethW T))
      (fun U => nonRotA (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩)) := by
  funext ⟨ao, hao⟩
  cases ao with
  | rotIntW gb l ie => exact absurd rfl (hao gb l ie)
  | tethW T => rfl
  | unitW d => exact ctx.eq_canon_unitAll nonRotA hok d
  | outRowRootW gb j l ln => exact (ctx.eq_canon_outRow nonRotA hok gb j l ln).1
  | outRowTreeW gb j l ln lv => exact (ctx.eq_canon_outRow nonRotA hok gb j l ln).2.1 lv
  | outRowAttW gb j l ln => exact (ctx.eq_canon_outRow nonRotA hok gb j l ln).2.2
  | inRowAttW gb a l ln => exact (ctx.eq_canon_inRow nonRotA hok gb a l ln).1
  | inRowTreeW gb a l ln lv => exact (ctx.eq_canon_inRow nonRotA hok gb a l ln).2.1 lv
  | inRowRootW gb a l ln => exact (ctx.eq_canon_inRow nonRotA hok gb a l ln).2.2

private noncomputable abbrev readInPort (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (v : Fin ctx.H) (x : Fin ctx.μ → Bool) (e : Fin ctx.E) (isDst : Bool)
    (he : if isDst then ctx.dst e = v else ctx.src e = v)
    (bit : Fin (ctx.edgeWidthAt e isDst x)) : Bool :=
  let xSrc := if isDst then xorVec x (ctx.shift e) else x
  if hact : ctx.isActEdge e = true then
    have hw_eq : ctx.edgeWidthAt e isDst x = ctx.u * (ctx.edgeWidthAt e isDst x / ctx.u) := by
      have h' : ctx.u ∣ ctx.edgeWidthAt e isDst x := by cases isDst <;> exact ctx.hDiv e _ hact
      exact (Nat.mul_div_cancel' h').symm
    have hch_lt : bit.1 / ctx.u < ctx.edgeWidthAt e isDst x / ctx.u :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq bit.2 hw_eq)
    have hch_B : bit.1 / ctx.u < ctx.B := by
      cases isDst
      · exact ctx.width_div_u_lt_B e x hact hch_lt
      · exact ctx.width_div_u_lt_B e (xorVec x (ctx.shift e)) hact hch_lt
    let U : ctx.ActUnit := ⟨(e, xSrc, ⟨bit.1 / ctx.u, hch_B⟩), hact, by cases isDst <;> exact hch_lt⟩
    if hb : ctx.uIsBad U isDst = false then
      let gb := ctx.uGoodBase U isDst hb
      let a := ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst)
      let j := ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1
      let sl := ctx.slotOfEndpt gb a j (ctx.uGoodEndpt U isDst hb)
      nonRotA (ctx.nrInRowRoot gb a sl.1.1 sl.1.2) ⟨bit.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩
    else
      nonRotA (ctx.nrUnitW ⟨(U, .badRoot isDst), by cases isDst <;> exact Bool.eq_true_of_not_eq_false hb⟩)
        ⟨bit.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩
  else
    have hteth : ctx.isTether e = true := by
      cases isDst
      · simp only [Bool.false_eq_true, ↓reduceIte] at he
        by_cases hf : ctx.isFrozen v = true
        · have h1 : ctx.isFrozen (ctx.src e) = true := he.symm ▸ hf
          have h2 : ctx.isFrozen (ctx.dst e) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF e ⟨h1, h⟩
          simp [isTether, h1, h2]
        · have h1 : ctx.isFrozen (ctx.src e) = false := he.symm ▸ Bool.eq_false_iff.mpr hf
          dsimp only [isActEdge, isTether] at hact ⊢
          cases hd : ctx.isFrozen (ctx.dst e) <;> simp [h1, hd] at hact ⊢
      · simp only [↓reduceIte] at he
        by_cases hf : ctx.isFrozen v = true
        · have h1 : ctx.isFrozen (ctx.dst e) = true := he.symm ▸ hf
          have h2 : ctx.isFrozen (ctx.src e) = false := Bool.eq_false_iff.mpr fun h => ctx.hNoFF e ⟨h, h1⟩
          simp [isTether, h1, h2]
        · have h1 : ctx.isFrozen (ctx.dst e) = false := he.symm ▸ Bool.eq_false_iff.mpr hf
          dsimp only [isActEdge, isTether] at hact ⊢
          cases hs : ctx.isFrozen (ctx.src e) <;> simp [h1, hs] at hact ⊢
    have hwpos : 0 < ctx.width e xSrc := by cases isDst <;> exact Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2
    nonRotA (ctx.nrTethW ⟨(e, xSrc), hteth, hwpos⟩) ⟨bit.1, by cases isDst <;> exact bit.2⟩

private lemma exact_value_preservation_atom (K : Type) [Field K] (ι : k →+* K)
    (extDeg : Fin ctx.H → (Fin ctx.μ → Bool) → ℕ)
    (hext : ∀ v x, ctx.isFrozen v = false → extDeg v x = 0)
    (table : ∀ (v : Fin ctx.H) (x : Fin ctx.μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin ctx.E) → ctx.src e = v → Fin (ctx.width e x) → Bool) →
      ((e : Fin ctx.E) → ctx.dst e = v → Fin (ctx.width e (xorVec x (ctx.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool)
    (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool)
    (rotIntA : ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool) :
    let readInPort := ctx.readInPort
    let memberProd (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool) : K :=
      ∏ v : Fin ctx.H, ∏ x : Fin ctx.μ → Bool,
        table v x (ext v x)
          (fun e he bit => readInPort nonRotA v x e false he bit)
          (fun e he bit => readInPort nonRotA v x e true he bit)
    let atomA := ctx.mergeAtomA nonRotA rotIntA
    let assign' := concatAssignEquiv (fun a => ctx.hostEquiv (ctx.atomWHost a)) ctx.atomWSrcBlk ctx.atomWWidth atomA
    (∏ v' : Fin (ctx.c_H_res * ctx.r * ctx.H), ∏ x' : Fin ctx.μ_out → Bool,
      if ctx.isFrozen_out v' then
        ∏ vx ∈ (Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x'))).attach,
          table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
            (fun e he bit =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.tetherOut v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                (fun p => assign' p.1 x' p.2.2)
                (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
            (fun e he bit =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.tetherIn v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                (fun p => assign' p.1 x' p.2.2)
                (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
      else
        ∑ intA : (ib : Fin (ctx.cellNumIntBundles v' x')) → Fin (ctx.cellIntBundleWidth v' x' ib) → Bool,
          (∏ q : Fin (ctx.cellNumIn v' x'),
            let vx := ctx.cellInList v' x' q
            table vx.1 vx.2 (fun _ => false)
              (fun e he bit =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireOut v' x' q e he bit)
                  (fun p => intA p.1 p.2)
                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                    (fun p => assign' p.1 x' p.2.2)
                    (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))
              (fun e he bit =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireIn v' x' q e he bit)
                  (fun p => intA p.1 p.2)
                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                    (fun p => assign' p.1 x' p.2.2)
                    (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))) *
          (∏ a : Fin (ctx.cellNumAux v' x'),
            ι (ctx.auxTab (ctx.cellAuxType v' x' a) fun p =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v' x' a p)
                (fun q => intA q.1 q.2)
                (fun op => Sum.casesOn (motive := fun _ => Bool) op
                  (fun q => assign' q.1 x' q.2.2)
                  (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2))))) =
    memberProd nonRotA *
    (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
      ∏ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
        ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι atomA v ls x') *
    (∏ gb : ctx.GoodBase, ∏ rv : Fin ctx.ℛ.numVerts,
      ctx.evalAuxCellAt K ι atomA gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2) := by
    intro readInPort memberProd atomA assign'
    -- Pull `∏ q : cellNumIn` outside `∑ intA` on every active cell and simplify ports via `eval_outPortOfAtom`
    have hact_cell : ∀ (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool),
        (∑ intA : (ib : Fin (ctx.cellNumIntBundles v' x')) → Fin (ctx.cellIntBundleWidth v' x' ib) → Bool,
          (∏ q : Fin (ctx.cellNumIn v' x'),
            let vx := ctx.cellInList v' x' q
            table vx.1 vx.2 (fun _ => false)
              (fun e he bit =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireOut v' x' q e he bit)
                  (fun p => intA p.1 p.2)
                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                    (fun p => assign' p.1 x' p.2.2)
                    (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))
              (fun e he bit =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireIn v' x' q e he bit)
                  (fun p => intA p.1 p.2)
                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                    (fun p => assign' p.1 x' p.2.2)
                    (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))) *
          (∏ a : Fin (ctx.cellNumAux v' x'),
            ι (ctx.auxTab (ctx.cellAuxType v' x' a) fun p =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v' x' a p)
                (fun q => intA q.1 q.2)
                (fun op => Sum.casesOn (motive := fun _ => Bool) op
                  (fun q => assign' q.1 x' q.2.2)
                  (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2))))) =
        (∏ q : Fin (ctx.cellNumIn v' x'),
          let vx := ctx.cellInList v' x' q
          table vx.1 vx.2 (ext vx.1 vx.2)
            (fun e he bit => readInPort nonRotA vx.1 vx.2 e false he bit)
            (fun e he bit => readInPort nonRotA vx.1 vx.2 e true he bit)) *
        ctx.evalAuxCellAt K ι atomA (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' := by
      intro v' x'
      have hq_indep : ∀ (intA : (ib : Fin (ctx.cellNumIntBundles v' x')) → Fin (ctx.cellIntBundleWidth v' x' ib) → Bool)
          (q : Fin (ctx.cellNumIn v' x')),
          let vx := ctx.cellInList v' x' q
          table vx.1 vx.2 (fun _ => false)
            (fun e he bit =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireOut v' x' q e he bit)
                (fun p => intA p.1 p.2)
                (fun op => Sum.casesOn (motive := fun _ => Bool) op
                  (fun p => assign' p.1 x' p.2.2)
                  (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))
            (fun e he bit =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireIn v' x' q e he bit)
                (fun p => intA p.1 p.2)
                (fun op => Sum.casesOn (motive := fun _ => Bool) op
                  (fun p => assign' p.1 x' p.2.2)
                  (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))) =
          table vx.1 vx.2 (ext vx.1 vx.2)
            (fun e he bit => readInPort nonRotA vx.1 vx.2 e false he bit)
            (fun e he bit => readInPort nonRotA vx.1 vx.2 e true he bit) := by
        intro intA q
        have hmem_nf : ctx.isFrozen (ctx.cellInList v' x' q).1 = false := ((Fintype.equivFin (ctx.CellMember v' x')).symm q).2.1
        have hext_eq : (fun _ : Fin (extDeg (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2) => false) =
            ext (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 := by
          funext i; exact Fin.elim0 (i.cast (hext _ _ hmem_nf))
        have hdir : ∀ (isDst : Bool) (e : Fin ctx.E)
            (he : if isDst then ctx.dst e = (ctx.cellInList v' x' q).1 else ctx.src e = (ctx.cellInList v' x' q).1)
            (bit : Fin (ctx.edgeWidthAt e isDst (ctx.cellInList v' x' q).2)),
            Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireDir v' x' q e isDst he bit)
              (fun p => intA p.1 p.2)
              (fun op => Sum.casesOn (motive := fun _ => Bool) op
                (fun p => assign' p.1 x' p.2.2)
                (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)) =
            readInPort nonRotA (ctx.cellInList v' x' q).1 (ctx.cellInList v' x' q).2 e isDst he bit := by
          intro isDst e he bit
          unfold inPortWireDir; dsimp only [readInPort, ResetCtx.readInPort]
          by_cases hact : ctx.isActEdge e = true
          · rw [dif_pos hact, dif_pos hact]
            refine (ctx.eval_outPortOfAtom atomA v' x' _ _ _).trans ?_
            have harg : ∀ (ao₁ ao₂ : ctx.AtomWire) (heq : ao₁ = ao₂)
                (h₁ : bit.1 % ctx.u < ctx.atomWWidth ao₁) (h₂ : bit.1 % ctx.u < ctx.atomWWidth ao₂),
                atomA ao₁ ⟨bit.1 % ctx.u, h₁⟩ = atomA ao₂ ⟨bit.1 % ctx.u, h₂⟩ := by rintro _ _ rfl _ _; rfl
            let q' := (Fintype.equivFin (ctx.CellMember v' x')).symm q
            let xSrc := if isDst then xorVec q'.1.2 (ctx.shift e) else q'.1.2
            have hch_lt : bit.1 / ctx.u < ctx.edgeWidthAt e isDst q'.1.2 / ctx.u :=
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq bit.2 (by cases isDst <;> exact (Nat.mul_div_cancel' (ctx.hDiv e _ hact)).symm))
            let U : ctx.ActUnit := ⟨(e, xSrc, ⟨bit.1 / ctx.u, by cases isDst <;> exact ctx.width_div_u_lt_B e _ hact hch_lt⟩),
              hact, by cases isDst <;> exact hch_lt⟩
            by_cases hb : ctx.uIsBad U isDst = false
            · refine (harg _ (.inRowRootW (ctx.uGoodBase U isDst hb) (ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst))
                  (ctx.slotOfEndpt (ctx.uGoodBase U isDst hb) (ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst))
                    (ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1)
                    (ctx.uGoodEndpt U isDst hb)).1.1
                  (ctx.slotOfEndpt (ctx.uGoodBase U isDst hb) (ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst))
                    (ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1)
                    (ctx.uGoodEndpt U isDst hb)).1.2)
                (by unfold memActTarget; dsimp only [q', xSrc, U]; rw [dif_pos hb]) _ (Nat.mod_lt _ ctx.hu1)).trans ?_
              dsimp only [atomA, mergeAtomA, cellInList]
              symm; refine (dif_pos ?_).trans ?_
              · exact hb
              · rfl
            · refine (harg _ (.unitW ⟨(U, .badRoot isDst), by cases isDst <;> exact Bool.eq_true_of_not_eq_false hb⟩)
                (by unfold memActTarget; dsimp only [q', xSrc, U]; rw [dif_neg hb]) _ (Nat.mod_lt _ ctx.hu1)).trans ?_
              dsimp only [atomA, mergeAtomA, cellInList]
              symm; refine (dif_neg ?_).trans ?_
              · exact hb
              · rfl
          · rw [dif_neg hact, dif_neg hact]
            refine (ctx.eval_outPortOfAtom atomA v' x' _ _ _).trans ?_
            unfold memTethTarget; dsimp only [atomA, mergeAtomA]
            cases isDst <;> rfl
        dsimp only; rw [hext_eq]; congr 1
        · funext e he bit; exact hdir false e he bit
        · funext e he bit; exact hdir true e he bit
      trans
        ((∏ q : Fin (ctx.cellNumIn v' x'),
            let vx := ctx.cellInList v' x' q
            table vx.1 vx.2 (ext vx.1 vx.2)
              (fun e he bit => readInPort nonRotA vx.1 vx.2 e false he bit)
              (fun e he bit => readInPort nonRotA vx.1 vx.2 e true he bit)) *
          (∑ intA : (ib : Fin (ctx.cellNumIntBundles v' x')) → Fin (ctx.cellIntBundleWidth v' x' ib) → Bool,
            ∏ a : Fin (ctx.cellNumAux v' x'),
              ι (ctx.auxTab (ctx.cellAuxType v' x' a) fun p =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v' x' a p)
                  (fun q => intA q.1 q.2)
                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                    (fun q => assign' q.1 x' q.2.2)
                    (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2)))))
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun intA _ => congrArg (· * _) (Finset.prod_congr rfl fun q _ => hq_indep intA q)
      · congr 1
        have hv_eq := ctx.posEquiv.apply_symm_apply v'
        have hgen : ∀ (v'' : Fin (ctx.c_H_res * ctx.r * ctx.H)), v'' = ctx.encPos (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 →
            (∑ intA : (ib : Fin (ctx.cellNumIntBundles v'' x')) → Fin (ctx.cellIntBundleWidth v'' x' ib) → Bool,
              ∏ a : Fin (ctx.cellNumAux v'' x'),
                ι (ctx.auxTab (ctx.cellAuxType v'' x' a) fun p =>
                  Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v'' x' a p)
                    (fun q => intA q.1 q.2)
                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                      (fun q => assign' q.1 x' q.2.2)
                      (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2)))) =
            ctx.evalAuxCellAt K ι atomA (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x' := by
          rintro _ rfl; exact ctx.cell_aux_sum_eq_at K ι atomA _ _ x'
        exact hgen v' hv_eq.symm
    -- Simplify frozen cells via `eval_outPortOfAtom`
    have hfroz_cell : ∀ (v' : Fin (ctx.c_H_res * ctx.r * ctx.H)) (x' : Fin ctx.μ_out → Bool),
        (∏ vx ∈ (Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x'))).attach,
          table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
            (fun e he bit =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.tetherOut v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                (fun p => assign' p.1 x' p.2.2)
                (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
            (fun e he bit =>
              Sum.casesOn (motive := fun _ => Bool) (ctx.tetherIn v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                (fun p => assign' p.1 x' p.2.2)
                (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))) =
        ∏ vx ∈ Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x')),
          table vx.1.1 vx.1.2 (ext vx.1.1 vx.1.2)
            (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e false he bit)
            (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e true he bit) := by
      intro v' x'
      rw [← Finset.prod_attach (Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x')))]
      refine Finset.prod_congr rfl fun vx _ => ?_
      congr 1
      · funext e he bit
        unfold tetherOut
        refine (ctx.eval_outPortOfAtom atomA v' x' _ _ _).trans ?_
        have hna : ¬(ctx.isActEdge e = true) := by
          have hsf : ctx.isFrozen (ctx.src e) = true := he.symm ▸ vx.1.2
          simp [isActEdge, hsf]
        dsimp only [readInPort, ResetCtx.readInPort]; rw [dif_neg hna]; rfl
      · funext e he bit
        unfold tetherIn
        refine (ctx.eval_outPortOfAtom atomA v' x' _ _ _).trans ?_
        have hna : ¬(ctx.isActEdge e = true) := by
          have hdf : ctx.isFrozen (ctx.dst e) = true := he.symm ▸ vx.1.2
          simp [isActEdge, hdf]
        dsimp only [readInPort, ResetCtx.readInPort]; rw [dif_neg hna]; rfl
    -- Split outer product into (frozen vs active) and collect member tables into `memberProd nonRotA`
    have hsplit_vx : (∏ v' : Fin (ctx.c_H_res * ctx.r * ctx.H), ∏ x' : Fin ctx.μ_out → Bool,
        if ctx.isFrozen_out v' then
          ∏ vx ∈ (Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x'))).attach,
            table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
              (fun e he bit =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.tetherOut v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                  (fun p => assign' p.1 x' p.2.2)
                  (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
              (fun e he bit =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.tetherIn v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                  (fun p => assign' p.1 x' p.2.2)
                  (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
        else
          ∑ intA : (ib : Fin (ctx.cellNumIntBundles v' x')) → Fin (ctx.cellIntBundleWidth v' x' ib) → Bool,
            (∏ q : Fin (ctx.cellNumIn v' x'),
              let vx := ctx.cellInList v' x' q
              table vx.1 vx.2 (fun _ => false)
                (fun e he bit =>
                  Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireOut v' x' q e he bit)
                    (fun p => intA p.1 p.2)
                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                      (fun p => assign' p.1 x' p.2.2)
                      (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))
                (fun e he bit =>
                  Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireIn v' x' q e he bit)
                    (fun p => intA p.1 p.2)
                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                      (fun p => assign' p.1 x' p.2.2)
                      (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))) *
            (∏ a : Fin (ctx.cellNumAux v' x'),
              ι (ctx.auxTab (ctx.cellAuxType v' x' a) fun p =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v' x' a p)
                  (fun q => intA q.1 q.2)
                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                    (fun q => assign' q.1 x' q.2.2)
                    (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2))))) =
      (∏ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool),
        ∏ vx ∈ Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = p),
          table vx.1.1 vx.1.2 (ext vx.1.1 vx.1.2)
            (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e false he bit)
            (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e true he bit)) *
      (∏ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool),
        ∏ q : Fin (ctx.cellNumIn p.1 p.2),
          let vx := ctx.cellInList p.1 p.2 q
          table vx.1 vx.2 (ext vx.1 vx.2)
            (fun e he bit => readInPort nonRotA vx.1 vx.2 e false he bit)
            (fun e he bit => readInPort nonRotA vx.1 vx.2 e true he bit)) *
      (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
        ∏ ls : ctx.LSlot, ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι atomA v ls x') := by
      trans
        (∏ v' : Fin (ctx.c_H_res * ctx.r * ctx.H), ∏ x' : Fin ctx.μ_out → Bool,
          (∏ vx ∈ Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x')),
            table vx.1.1 vx.1.2 (ext vx.1.1 vx.1.2)
              (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e false he bit)
              (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e true he bit)) *
          (∏ q : Fin (ctx.cellNumIn v' x'),
            let vx := ctx.cellInList v' x' q
            table vx.1 vx.2 (ext vx.1 vx.2)
              (fun e he bit => readInPort nonRotA vx.1 vx.2 e false he bit)
              (fun e he bit => readInPort nonRotA vx.1 vx.2 e true he bit)) *
          (if ctx.isFrozen_out v' then (1 : K) else ctx.evalAuxCellAt K ι atomA (ctx.posEquiv.symm v').1 (ctx.posEquiv.symm v').2 x'))
      · refine Finset.prod_congr rfl fun v' _ => Finset.prod_congr rfl fun x' _ => ?_
        by_cases hf : ctx.isFrozen_out v' = true
        · rw [if_pos hf, if_pos hf, hfroz_cell v' x', mul_one]
          have hnoin : IsEmpty (Fin (ctx.cellNumIn v' x')) := ⟨fun q => by
            have hmem := (Fintype.equivFin (ctx.CellMember v' x')).symm q
            have horig := (ctx.cellOfIn_origin_and_blk hmem.1.1 hmem.1.2).1
            rw [hmem.2.2] at horig
            have : ctx.isFrozen hmem.1.1 = true := horig ▸ hf
            rw [hmem.2.1] at this; cases this⟩
          rw [Finset.prod_eq_one fun q _ => hnoin.elim q, mul_one]
        · rw [if_neg hf, if_neg hf, hact_cell v' x']
          have hnofroz : Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x')) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro vx _ hpos
            have horig : ctx.originPos (ctx.frozenPos_out vx).1 = vx.1.1 :=
              originPos_posSlotEquiv _ _ _ _ _ _ _ _ _ _
            rw [hpos] at horig
            have : ctx.isFrozen_out v' = true := by dsimp only [isFrozen_out]; rw [horig]; exact vx.2
            exact hf this
          rw [hnofroz, Finset.prod_empty, one_mul]
      · simp_rw [Finset.prod_mul_distrib]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (Fintype.prod_prod_type' _).symm (Fintype.prod_prod_type' _).symm) ?_
        rw [Fintype.prod_equiv ctx.posEquiv.symm _ (fun p => ∏ x' : Fin ctx.μ_out → Bool,
            if ctx.isFrozen p.1 then (1 : K) else ctx.evalAuxCellAt K ι atomA p.1 p.2 x') (fun v' => by
          refine Finset.prod_congr rfl fun x' _ => ?_
          have horig : ctx.originPos v' = (ctx.posEquiv.symm v').1 := by
            have := ctx.posEquiv.apply_symm_apply v'
            conv_lhs => rw [← this]
            exact ctx.originPos_encPos _ _
          simp only [isFrozen_out, horig])]
        rw [Fintype.prod_prod_type]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin ctx.H => ctx.isFrozen v = false)]
        have h1 : (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ¬(ctx.isFrozen v = false)),
            ∏ ls : ctx.LSlot, ∏ x' : Fin ctx.μ_out → Bool,
              if ctx.isFrozen v then (1 : K) else ctx.evalAuxCellAt K ι atomA v ls x') = 1 :=
          Finset.prod_eq_one fun v hv => Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ =>
            if_pos (Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hv).2)
        rw [h1, mul_one]
        refine Finset.prod_congr rfl fun v hv => Finset.prod_congr rfl fun ls _ => Finset.prod_congr rfl fun x' _ => ?_
        rw [if_neg (by rw [(Finset.mem_filter.mp hv).2]; decide)]
    rw [hsplit_vx]
    -- Combine frozen + active member products into `memberProd nonRotA`
    have hmem_eq :
        (∏ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool),
          ∏ vx ∈ Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = p),
            table vx.1.1 vx.1.2 (ext vx.1.1 vx.1.2)
              (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e false he bit)
              (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e true he bit)) *
        (∏ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool),
          ∏ q : Fin (ctx.cellNumIn p.1 p.2),
            let vx := ctx.cellInList p.1 p.2 q
            table vx.1 vx.2 (ext vx.1 vx.2)
              (fun e he bit => readInPort nonRotA vx.1 vx.2 e false he bit)
              (fun e he bit => readInPort nonRotA vx.1 vx.2 e true he bit)) =
        memberProd nonRotA := by
      have hfroz_all : (∏ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool),
            ∏ vx ∈ Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = p),
              table vx.1.1 vx.1.2 (ext vx.1.1 vx.1.2)
                (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e false he bit)
                (fun e he bit => readInPort nonRotA vx.1.1 vx.1.2 e true he bit)) =
          ∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = true), ∏ x : Fin ctx.μ → Bool,
            table v x (ext v x)
              (fun e he bit => readInPort nonRotA v x e false he bit)
              (fun e he bit => readInPort nonRotA v x e true he bit) := by
        rw [Finset.prod_fiberwise_of_maps_to (g := ctx.frozenPos_out) (fun _ _ => Finset.mem_univ _)]
        let frozEqv : ctx.FrozenOcc ≃ Σ v : { v : Fin ctx.H // ctx.isFrozen v = true }, Fin ctx.μ → Bool :=
          { toFun := fun vx => ⟨⟨vx.1.1, vx.2⟩, vx.1.2⟩
            invFun := fun s => ⟨(s.1.1, s.2), s.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine (Fintype.prod_equiv frozEqv _
          (fun s : Σ v : { v : Fin ctx.H // ctx.isFrozen v = true }, Fin ctx.μ → Bool =>
            table s.1.1 s.2 (ext s.1.1 s.2)
              (fun e he bit => readInPort nonRotA s.1.1 s.2 e false he bit)
              (fun e he bit => readInPort nonRotA s.1.1 s.2 e true he bit))
          fun _ => rfl).trans ?_
        rw [Fintype.prod_sigma]; dsimp only
        exact (Finset.prod_subtype (Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = true))
          (fun _ => by simp)
          (fun v => ∏ x : Fin ctx.μ → Bool,
            table v x (ext v x)
              (fun e he bit => readInPort nonRotA v x e false he bit)
              (fun e he bit => readInPort nonRotA v x e true he bit))).symm
      have hact_all : (∏ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool),
            ∏ q : Fin (ctx.cellNumIn p.1 p.2),
              let vx := ctx.cellInList p.1 p.2 q
              table vx.1 vx.2 (ext vx.1 vx.2)
                (fun e he bit => readInPort nonRotA vx.1 vx.2 e false he bit)
                (fun e he bit => readInPort nonRotA vx.1 vx.2 e true he bit)) =
          ∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false), ∏ x : Fin ctx.μ → Bool,
            table v x (ext v x)
              (fun e he bit => readInPort nonRotA v x e false he bit)
              (fun e he bit => readInPort nonRotA v x e true he bit) := by
        have hstep : ∀ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool),
            (∏ q : Fin (ctx.cellNumIn p.1 p.2),
              let vx := ctx.cellInList p.1 p.2 q
              table vx.1 vx.2 (ext vx.1 vx.2)
                (fun e he bit => readInPort nonRotA vx.1 vx.2 e false he bit)
                (fun e he bit => readInPort nonRotA vx.1 vx.2 e true he bit)) =
            ∏ m : ctx.CellMember p.1 p.2,
              table m.1.1 m.1.2 (ext m.1.1 m.1.2)
                (fun e he bit => readInPort nonRotA m.1.1 m.1.2 e false he bit)
                (fun e he bit => readInPort nonRotA m.1.1 m.1.2 e true he bit) :=
          fun p => Fintype.prod_equiv (Fintype.equivFin (ctx.CellMember p.1 p.2)).symm _ _ (fun _ => rfl)
        refine (Finset.prod_congr rfl fun p _ => hstep p).trans ?_
        refine (Fintype.prod_sigma (fun s : Σ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool), ctx.CellMember p.1 p.2 =>
          table s.2.1.1 s.2.1.2 (ext s.2.1.1 s.2.1.2)
            (fun e he bit => readInPort nonRotA s.2.1.1 s.2.1.2 e false he bit)
            (fun e he bit => readInPort nonRotA s.2.1.1 s.2.1.2 e true he bit))).symm.trans ?_
        let memEqv : (Σ p : Fin (ctx.c_H_res * ctx.r * ctx.H) × (Fin ctx.μ_out → Bool), ctx.CellMember p.1 p.2) ≃
            (Σ v : { v : Fin ctx.H // ctx.isFrozen v = false }, Fin ctx.μ → Bool) :=
          { toFun := fun s => ⟨⟨s.2.1.1, s.2.2.1⟩, s.2.1.2⟩
            invFun := fun t => ⟨ctx.cellOfIn t.1.1 t.2, ⟨(t.1.1, t.2), t.1.2, rfl⟩⟩
            left_inv := fun ⟨p, ⟨⟨v, x⟩, hf, hc⟩⟩ => by
              cases p; dsimp only at hc ⊢; rcases Prod.mk.inj hc with ⟨rfl, rfl⟩; rfl
            right_inv := fun _ => rfl }
        refine (Fintype.prod_equiv memEqv _
          (fun s : Σ v : { v : Fin ctx.H // ctx.isFrozen v = false }, Fin ctx.μ → Bool =>
            table s.1.1 s.2 (ext s.1.1 s.2)
              (fun e he bit => readInPort nonRotA s.1.1 s.2 e false he bit)
              (fun e he bit => readInPort nonRotA s.1.1 s.2 e true he bit))
          fun _ => rfl).trans ?_
        rw [Fintype.prod_sigma]; dsimp only
        exact (Finset.prod_subtype (Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false))
          (fun _ => by simp)
          (fun v => ∏ x : Fin ctx.μ → Bool,
            table v x (ext v x)
              (fun e he bit => readInPort nonRotA v x e false he bit)
              (fun e he bit => readInPort nonRotA v x e true he bit))).symm
      rw [hfroz_all, hact_all]
      have hnot : Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false) =
          Finset.univ.filter (fun v : Fin ctx.H => ¬(ctx.isFrozen v = true)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases ctx.isFrozen v <;> decide
      rw [hnot]; exact Finset.prod_filter_mul_prod_filter_not _ _ _
    -- Split `∏ ls : LSlot` into non-rotVert × rotVert (good bases only, non-good = 1)
    have hrot_split : (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          ∏ ls : ctx.LSlot, ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι atomA v ls x') =
        (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          ∏ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
            ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι atomA v ls x') *
        (∏ gb : ctx.GoodBase, ∏ rv : Fin ctx.ℛ.numVerts,
          ctx.evalAuxCellAt K ι atomA gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2) := by
      have hls : ∀ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          (∏ ls : ctx.LSlot, ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι atomA v ls x') =
          (∏ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
            ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι atomA v ls x') *
          (∏ p_lo : Fin ctx.r, ∏ x' : Fin ctx.μ_out → Bool,
            ∏ rv : Fin ctx.ℛ.numVerts, ctx.evalAuxCellAt K ι atomA v (.rotVert p_lo rv) x') := by
        intro v _
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false)]
        refine congrArg (fun x => _ * x) ?_
        have hfil : Finset.univ.filter (fun ls : ctx.LSlot => ¬(ctx.isRotVertSlot ls = false)) =
            Finset.univ.image (fun p : Fin ctx.r × Fin ctx.ℛ.numVerts => LocalSlot.rotVert p.1 p.2) := by
          ext ls; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          cases ls <;> simp [isRotVertSlot]
        rw [hfil, Finset.prod_image (fun ⟨p₁, r₁⟩ _ ⟨p₂, r₂⟩ _ h => by injection h with h1 h2; exact Prod.ext h1 h2),
            Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun p_lo _ => Finset.prod_comm
      rw [Finset.prod_congr rfl hls, Finset.prod_mul_distrib]
      congr 1
      have hgb_prod : (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
            ∏ p_lo : Fin ctx.r, ∏ x' : Fin ctx.μ_out → Bool,
              ∏ rv : Fin ctx.ℛ.numVerts, ctx.evalAuxCellAt K ι atomA v (.rotVert p_lo rv) x') =
          ∏ t : Fin ctx.H × Fin ctx.r × (Fin ctx.μ_out → Bool),
            if ctx.isGoodAt t.1 t.2.1 t.2.2 then
              ∏ rv : Fin ctx.ℛ.numVerts, ctx.evalAuxCellAt K ι atomA t.1 (.rotVert t.2.1 rv) t.2.2
            else 1 := by
        rw [Fintype.prod_prod_type]; simp_rw [Fintype.prod_prod_type]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin ctx.H => ctx.isFrozen v = false)]
        have hf1 : (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ¬(ctx.isFrozen v = false)),
            ∏ p_lo : Fin ctx.r, ∏ x' : Fin ctx.μ_out → Bool,
              if ctx.isGoodAt v p_lo x' then
                ∏ rv : Fin ctx.ℛ.numVerts, ctx.evalAuxCellAt K ι atomA v (.rotVert p_lo rv) x'
              else 1) = 1 :=
          Finset.prod_eq_one fun v hv => Finset.prod_eq_one fun p_lo _ => Finset.prod_eq_one fun x' _ =>
            if_neg (fun hg => (Finset.mem_filter.mp hv).2 hg.1)
        rw [hf1, mul_one]
        refine Finset.prod_congr rfl fun v hv => Finset.prod_congr rfl fun p_lo _ => Finset.prod_congr rfl fun x' _ => ?_
        by_cases hg : ctx.isGoodAt v p_lo x'
        · rw [if_pos hg]
        · rw [if_neg hg]; refine Finset.prod_eq_one fun rv _ => ?_
          have hnf : ¬(ctx.isFrozen v = true) := by rw [(Finset.mem_filter.mp hv).2]; decide
          exact ctx.evalAuxCellAt_empty_aux K ι atomA v (.rotVert p_lo rv) x'
            ⟨fun i => Fin.elim0 (cast (by unfold CellIntAt; dsimp only; rw [if_neg hg]) i)⟩
            ⟨fun ax => Fin.elim0 (cast (by unfold CellAuxAt; rw [if_neg hnf]; dsimp only; rw [if_neg hg]) ax)⟩
      rw [hgb_prod, ← Finset.prod_filter]
      exact (Finset.prod_subtype (Finset.univ.filter (fun t : Fin ctx.H × Fin ctx.r × (Fin ctx.μ_out → Bool) => ctx.isGoodAt t.1 t.2.1 t.2.2))
        (fun _ => by simp) _)
    rw [hmem_eq, hrot_split, mul_assoc]

private lemma exact_value_preservation (K : Type) [Field K] (ι : k →+* K)
    (extDeg : Fin ctx.H → (Fin ctx.μ → Bool) → ℕ)
    (hext : ∀ v x, ctx.isFrozen v = false → extDeg v x = 0)
    (table : ∀ (v : Fin ctx.H) (x : Fin ctx.μ → Bool),
      (Fin (extDeg v x) → Bool) →
      ((e : Fin ctx.E) → ctx.src e = v → Fin (ctx.width e x) → Bool) →
      ((e : Fin ctx.E) → ctx.dst e = v → Fin (ctx.width e (xorVec x (ctx.shift e))) → Bool) → K)
    (ext : ∀ v x, Fin (extDeg v x) → Bool) :
    (∑ assign : (e : Fin ctx.E) → (x : Fin ctx.μ → Bool) → Fin (ctx.width e x) → Bool,
      ∏ v : Fin ctx.H, ∏ x : Fin ctx.μ → Bool,
        table v x (ext v x)
          (fun e _ bit => assign e x bit)
          (fun e _ bit => assign e (xorVec x (ctx.shift e)) bit)) =
    ∑ assign' : (e' : Fin ctx.E_out) → (x' : Fin ctx.μ_out → Bool) →
        Fin (ctx.width_out e' x') → Bool,
      ∏ v' : Fin (ctx.c_H_res * ctx.r * ctx.H), ∏ x' : Fin ctx.μ_out → Bool,
        if ctx.isFrozen_out v' then
          ∏ vx ∈ (Finset.univ.filter (fun vx : ctx.FrozenOcc =>
              ctx.frozenPos_out vx = (v', x'))).attach,
            table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
              (fun e he bit =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.tetherOut v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                  (fun p => assign' p.1 x' p.2.2)
                  (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
              (fun e he bit =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.tetherIn v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                  (fun p => assign' p.1 x' p.2.2)
                  (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
        else
          ∑ intA : (ib : Fin (ctx.cellNumIntBundles v' x')) →
              Fin (ctx.cellIntBundleWidth v' x' ib) → Bool,
            (∏ q : Fin (ctx.cellNumIn v' x'),
              let vx := ctx.cellInList v' x' q
              table vx.1 vx.2 (fun _ => false)
                (fun e he bit =>
                  Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireOut v' x' q e he bit)
                    (fun p => intA p.1 p.2)
                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                      (fun p => assign' p.1 x' p.2.2)
                      (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))
                (fun e he bit =>
                  Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireIn v' x' q e he bit)
                    (fun p => intA p.1 p.2)
                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                      (fun p => assign' p.1 x' p.2.2)
                      (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))) *
            (∏ a : Fin (ctx.cellNumAux v' x'),
              ι (ctx.auxTab (ctx.cellAuxType v' x' a) fun p =>
                Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v' x' a p)
                  (fun q => intA q.1 q.2)
                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                    (fun q => assign' q.1 x' q.2.2)
                    (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2)))) := by
  let readInPort := ctx.readInPort
  let memberProd (nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool) : K :=
    ∏ v : Fin ctx.H, ∏ x : Fin ctx.μ → Bool,
      table v x (ext v x)
        (fun e he bit => readInPort nonRotA v x e false he bit)
        (fun e he bit => readInPort nonRotA v x e true he bit)
  let atomSplitEqv : ((ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool) ≃
      (((ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool) ×
       (ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool)) :=
    { toFun := fun f => (fun ao => f ao.1, fun gb l ie => f (.rotIntW gb l ie))
      invFun := fun p => ctx.mergeAtomA p.1 p.2
      left_inv := fun f => by funext ao q; cases ao <;> rfl
      right_inv := fun ⟨p₁, p₂⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨ao, hao⟩ q; cases ao with
          | rotIntW gb l ie => exact absurd rfl (hao gb l ie)
          | _ => rfl
        · funext gb l ie q; rfl }
  -- Step 2: Collapse `rotIntA` via `rotVert_sum_collapse`, then collapse `nonRotA` via `AllConstraintsOK`
  symm
  trans
    (∑ tethA : (T : ctx.TethInst) → Fin (ctx.width T.1.1 T.1.2) → Bool,
      ∑ unitA : ctx.ActUnit → Fin ctx.u → Bool,
        memberProd (ctx.canonNonRotA tethA unitA))
  · let ceqv := concatAssignEquiv (fun a => ctx.hostEquiv (ctx.atomWHost a)) ctx.atomWSrcBlk ctx.atomWWidth
    refine (Fintype.sum_equiv ceqv _ _ (fun _ => rfl)).symm.trans ?_
    refine (Fintype.sum_equiv atomSplitEqv _
      (fun p => memberProd p.1 *
        (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
          ∏ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
            ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι (ctx.mergeAtomA p.1 p.2) v ls x') *
        (∏ gb : ctx.GoodBase, ∏ rv : Fin ctx.ℛ.numVerts,
          ctx.evalAuxCellAt K ι (ctx.mergeAtomA p.1 p.2) gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2))
      (fun atomA => by
        have hgen : ∀ (atomA' : (ao : ctx.AtomWire) → Fin (ctx.atomWWidth ao) → Bool),
            atomA' = ctx.mergeAtomA (atomSplitEqv atomA).1 (atomSplitEqv atomA).2 →
            (let assign' := ceqv atomA'
             ∏ v' : Fin (ctx.c_H_res * ctx.r * ctx.H), ∏ x' : Fin ctx.μ_out → Bool,
               if ctx.isFrozen_out v' then
                 ∏ vx ∈ (Finset.univ.filter (fun vx : ctx.FrozenOcc => ctx.frozenPos_out vx = (v', x'))).attach,
                   table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
                     (fun e he bit =>
                       Sum.casesOn (motive := fun _ => Bool) (ctx.tetherOut v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                         (fun p => assign' p.1 x' p.2.2)
                         (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
                     (fun e he bit =>
                       Sum.casesOn (motive := fun _ => Bool) (ctx.tetherIn v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                         (fun p => assign' p.1 x' p.2.2)
                         (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2))
               else
                 ∑ intA : (ib : Fin (ctx.cellNumIntBundles v' x')) → Fin (ctx.cellIntBundleWidth v' x' ib) → Bool,
                   (∏ q : Fin (ctx.cellNumIn v' x'),
                     let vx := ctx.cellInList v' x' q
                     table vx.1 vx.2 (fun _ => false)
                       (fun e he bit =>
                         Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireOut v' x' q e he bit)
                           (fun p => intA p.1 p.2)
                           (fun op => Sum.casesOn (motive := fun _ => Bool) op
                             (fun p => assign' p.1 x' p.2.2)
                             (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))
                       (fun e he bit =>
                         Sum.casesOn (motive := fun _ => Bool) (ctx.inPortWireIn v' x' q e he bit)
                           (fun p => intA p.1 p.2)
                           (fun op => Sum.casesOn (motive := fun _ => Bool) op
                             (fun p => assign' p.1 x' p.2.2)
                             (fun p => assign' p.1 (xorVec x' (ctx.shift_out p.1)) p.2.2)))) *
                   (∏ a : Fin (ctx.cellNumAux v' x'),
                     ι (ctx.auxTab (ctx.cellAuxType v' x' a) fun p =>
                       Sum.casesOn (motive := fun _ => Bool) (ctx.auxPortWire v' x' a p)
                         (fun q => intA q.1 q.2)
                         (fun op => Sum.casesOn (motive := fun _ => Bool) op
                           (fun q => assign' q.1 x' q.2.2)
                           (fun q => assign' q.1 (xorVec x' (ctx.shift_out q.1)) q.2.2))))) =
            memberProd (atomSplitEqv atomA).1 *
            (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
              ∏ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
                ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι (ctx.mergeAtomA (atomSplitEqv atomA).1 (atomSplitEqv atomA).2) v ls x') *
            (∏ gb : ctx.GoodBase, ∏ rv : Fin ctx.ℛ.numVerts,
              ctx.evalAuxCellAt K ι (ctx.mergeAtomA (atomSplitEqv atomA).1 (atomSplitEqv atomA).2) gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2) := by
          rintro _ rfl
          exact ctx.exact_value_preservation_atom K ι extDeg hext table ext (atomSplitEqv atomA).1 (atomSplitEqv atomA).2
        exact hgen atomA (atomSplitEqv.left_inv atomA).symm)).trans ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ nonRotA : (ao : ctx.NonRotAtom) → Fin (ctx.atomWWidth ao.1) → Bool,
        (∑ rotIntA : ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool,
          memberProd nonRotA *
          (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
            ∏ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
              ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι (ctx.mergeAtomA nonRotA rotIntA) v ls x') *
          (∏ gb : ctx.GoodBase, ∏ rv : Fin ctx.ℛ.numVerts,
            ctx.evalAuxCellAt K ι (ctx.mergeAtomA nonRotA rotIntA) gb.1.1 (.rotVert gb.1.2.1 rv) gb.1.2.2)) =
        if ctx.AllConstraintsOK nonRotA then memberProd nonRotA else 0 := by
      intro nonRotA
      have hnr_prod : ∀ rotIntA : ctx.GoodBase → Fin ctx.L_slices → ctx.OuterRotInt → Fin ctx.u → Bool,
          (∏ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
            ∏ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
              ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι (ctx.mergeAtomA nonRotA rotIntA) v ls x') =
          if ∀ (v : Fin ctx.H), ctx.isFrozen v = false → ∀ (ls : ctx.LSlot), ctx.isRotVertSlot ls = false →
              ∀ (x' : Fin ctx.μ_out → Bool), ctx.SlotOK v ls x' nonRotA then (1 : K) else 0 := by
        intro rotIntA
        have h1 : ∀ v ∈ Finset.univ.filter (fun v : Fin ctx.H => ctx.isFrozen v = false),
            (∏ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
              ∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι (ctx.mergeAtomA nonRotA rotIntA) v ls x') =
            if ∀ ls, ctx.isRotVertSlot ls = false → ∀ x', ctx.SlotOK v ls x' nonRotA then (1 : K) else 0 := by
          intro v hv
          have hf := (Finset.mem_filter.mp hv).2
          have h2 : ∀ ls ∈ Finset.univ.filter (fun ls : ctx.LSlot => ctx.isRotVertSlot ls = false),
              (∏ x' : Fin ctx.μ_out → Bool, ctx.evalAuxCellAt K ι (ctx.mergeAtomA nonRotA rotIntA) v ls x') =
              if ∀ x', ctx.SlotOK v ls x' nonRotA then (1 : K) else 0 := by
            intro ls hls
            exact (Finset.prod_congr rfl fun x' _ => ctx.evalAuxCellAt_nonRotVert K ι nonRotA rotIntA v hf ls (Finset.mem_filter.mp hls).2 x').trans
              (prod_ite_one_zero _)
          rw [Finset.prod_congr rfl h2]
          by_cases h : ∀ ls, ctx.isRotVertSlot ls = false → ∀ x', ctx.SlotOK v ls x' nonRotA
          · rw [if_pos h]; exact Finset.prod_eq_one fun ls hls => if_pos (h ls (Finset.mem_filter.mp hls).2)
          · rw [if_neg h]; push Not at h; rcases h with ⟨ls, hls, x', hx'⟩
            exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hls⟩) (if_neg fun h' => hx' (h' x'))
        rw [Finset.prod_congr rfl h1]
        by_cases h : ∀ v, ctx.isFrozen v = false → ∀ ls, ctx.isRotVertSlot ls = false → ∀ x', ctx.SlotOK v ls x' nonRotA
        · rw [if_pos h]; exact Finset.prod_eq_one fun v hv => if_pos (h v (Finset.mem_filter.mp hv).2)
        · rw [if_neg h]; push Not at h; rcases h with ⟨v, hv, ls, hls, x', hx'⟩
          exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) (if_neg fun h' => hx' (h' ls hls x'))
      simp_rw [hnr_prod, ← Finset.mul_sum, ctx.rotVert_sum_collapse K ι nonRotA]
      unfold AllConstraintsOK RotOK
      by_cases h1 : ∀ v, ctx.isFrozen v = false → ∀ ls, ctx.isRotVertSlot ls = false → ∀ x', ctx.SlotOK v ls x' nonRotA <;>
        by_cases h2 : ∀ gb l a lane (q : Fin ctx.u), nonRotA (ctx.nrOutRowAtt gb (ctx.bvnPermEquiv gb l a) l lane) q = nonRotA (ctx.nrInRowAtt gb a l lane) q <;>
        simp [h1, h2]
    simp_rw [hinner, ← Finset.sum_filter, ← Fintype.sum_prod_type']
    refine (Finset.sum_nbij
      (fun p : ((T : ctx.TethInst) → Fin (ctx.width T.1.1 T.1.2) → Bool) × (ctx.ActUnit → Fin ctx.u → Bool) =>
        ctx.canonNonRotA p.1 p.2)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ctx.canonNonRotA_ok p.1 p.2⟩)
      (fun ⟨t₁, u₁⟩ _ ⟨t₂, u₂⟩ _ h => by
        refine Prod.ext ?_ ?_
        · funext T b; exact congrFun (congrFun h (ctx.nrTethW T)) b
        · funext U q; exact congrFun (congrFun h (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩)) q)
      (fun nonRotA hmem =>
        ⟨(fun T => nonRotA (ctx.nrTethW T), fun U => nonRotA (ctx.nrUnitW ⟨(U, ctx.unitSeedStep U), ctx.unitSeedStep_valid U⟩)),
          Finset.mem_univ _, (ctx.eq_canonNonRotA_of_ok nonRotA (Finset.mem_filter.mp hmem).2).symm⟩)
      (fun _ _ => rfl)).symm
  · -- Step 3: Reindex `(tethA, unitA) ≃ assign` and verify `memberProd (canonNonRotA tethA unitA)` equals LHS integrand
    let assignEqv : (((T : ctx.TethInst) → Fin (ctx.width T.1.1 T.1.2) → Bool) × (ctx.ActUnit → Fin ctx.u → Bool)) ≃
        ((e : Fin ctx.E) → (x : Fin ctx.μ → Bool) → Fin (ctx.width e x) → Bool) :=
      { toFun := fun p e x bit =>
          if hact : ctx.isActEdge e = true then
            have hch_lt : bit.1 / ctx.u < ctx.width e x / ctx.u :=
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq bit.2 (Nat.mul_div_cancel' (ctx.hDiv e x hact)).symm)
            p.2 ⟨(e, x, ⟨bit.1 / ctx.u, ctx.width_div_u_lt_B e x hact hch_lt⟩), hact, hch_lt⟩
              ⟨bit.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩
          else
            have hteth : ctx.isTether e = true := by
              dsimp only [isActEdge, isTether] at hact ⊢
              cases h1 : ctx.isFrozen (ctx.src e) <;> cases h2 : ctx.isFrozen (ctx.dst e)
              · simp [h1, h2] at hact
              · rfl
              · rfl
              · exact absurd ⟨h1, h2⟩ (ctx.hNoFF e)
            p.1 ⟨(e, x), hteth, Nat.lt_of_le_of_lt (Nat.zero_le _) bit.2⟩ bit
        invFun := fun assign =>
          (fun T bit => assign T.1.1 T.1.2 bit,
           fun U q => assign U.1.1 U.1.2.1 ⟨U.1.2.2.1 * ctx.u + q.1, by
             have hdiv := Nat.mul_div_cancel' (ctx.hDiv U.1.1 U.1.2.1 U.2.1)
             have hlt := Nat.lt_of_lt_of_le
               (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (U.1.2.2.1 * ctx.u)) (Nat.succ_mul U.1.2.2.1 ctx.u).symm)
               (Nat.mul_le_mul_right ctx.u U.2.2)
             exact Nat.lt_of_lt_of_eq hlt (by rw [mul_comm]; exact hdiv)⟩)
        left_inv := fun ⟨tA, uA⟩ => by
          refine Prod.ext ?_ ?_
          · funext T bit; cases T with
            | mk pr hpr =>
              cases pr with
              | mk e x =>
                dsimp only
                have hna : ¬(ctx.isActEdge e = true) := by
                  have := hpr.1; dsimp only [isTether, isActEdge] at this ⊢
                  cases h1 : ctx.isFrozen (ctx.src e) <;> cases h2 : ctx.isFrozen (ctx.dst e) <;> simp [h1, h2] at this ⊢
                rw [dif_neg hna]
          · funext U q; dsimp only; rw [dif_pos U.2.1]
            have hdiv : (U.1.2.2.1 * ctx.u + q.1) / ctx.u = U.1.2.2.1 := by
              rw [Nat.mul_comm U.1.2.2.1 ctx.u, Nat.mul_add_div ctx.hu1, Nat.div_eq_of_lt q.2, add_zero]
            have hmod : (U.1.2.2.1 * ctx.u + q.1) % ctx.u = q.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.2]
            exact congrArg₂ uA (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Fin.ext hdiv)))) (Fin.ext hmod)
        right_inv := fun assign => by
          funext e x bit; dsimp only
          by_cases hact : ctx.isActEdge e = true
          · rw [dif_pos hact]; congr 1; apply Fin.ext; dsimp only
            rw [mul_comm, Nat.div_add_mod]
          · rw [dif_neg hact] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv assignEqv _ _ fun ⟨tA, uA⟩ => ?_
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun x _ => ?_
    have hread : ∀ (isDst : Bool) (e : Fin ctx.E)
        (he : if isDst then ctx.dst e = v else ctx.src e = v)
        (bit : Fin (ctx.edgeWidthAt e isDst x)),
        readInPort (ctx.canonNonRotA tA uA) v x e isDst he bit =
          assignEqv (tA, uA) e (if isDst then xorVec x (ctx.shift e) else x) (by cases isDst <;> exact bit) := by
      intro isDst e he bit
      dsimp only [readInPort, ResetCtx.readInPort, assignEqv, Equiv.coe_fn_mk]
      by_cases hact : ctx.isActEdge e = true
      · rw [dif_pos hact, dif_pos hact]
        let xSrc := if isDst then xorVec x (ctx.shift e) else x
        have hch_lt : bit.1 / ctx.u < ctx.edgeWidthAt e isDst x / ctx.u :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq bit.2 (by cases isDst <;> exact (Nat.mul_div_cancel' (ctx.hDiv e _ hact)).symm))
        let U : ctx.ActUnit := ⟨(e, xSrc, ⟨bit.1 / ctx.u, by cases isDst <;> exact ctx.width_div_u_lt_B e _ hact hch_lt⟩),
          hact, by cases isDst <;> exact hch_lt⟩
        by_cases hb : ctx.uIsBad U isDst = false
        · rw [dif_pos hb]
          let gb := ctx.uGoodBase U isDst hb
          let a := ctx.termOf (ctx.uPos U isDst) (ctx.uBlk U isDst)
          let j := ctx.unitOutTerm (ctx.uPos U isDst) (ctx.uBlk U isDst) (ctx.uActIdx U isDst) U.1.2.2.1
          let sl := ctx.slotOfEndpt gb a j (ctx.uGoodEndpt U isDst hb)
          have hj_eq : ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) sl.1.1 a = j := sl.2
          have hgen : ∀ (j' : Fin ctx.Y) (hj' : j' = j)
              (hp : ctx.bvnPerm gb.1.1 (ctx.pFullOf gb.1.1 gb.1.2.2 gb.1.2.1.1) sl.1.1 a = j'),
              Option.elim (ctx.endptOfSlot gb a j' ⟨(sl.1.1, sl.1.2), hp⟩)
                (fun _ => false) (fun ep => uA (ctx.endptToUnit gb a j' ep).1) = uA U := by
            rintro _ rfl hp
            have hsl' : (⟨(sl.1.1, sl.1.2), hp⟩ : ctx.GoodSlot gb a j) = sl := Subtype.ext rfl
            rw [hsl', ctx.endptOfSlot_slotOfEndpt]; simp only [Option.elim_some]
            exact congrArg uA (congrArg Prod.fst (ctx.endptToUnit_uGoodEndpt U isDst hb))
          have hval := congrFun (hgen _ hj_eq rfl) ⟨bit.1 % ctx.u, Nat.mod_lt _ ctx.hu1⟩
          change Option.elim (ctx.endptOfSlot gb a _ ⟨(sl.1.1, sl.1.2), rfl⟩)
            (fun _ => false) (fun ep => uA (ctx.endptToUnit gb a _ ep).1) ⟨bit.1 % ctx.u, _⟩ = _
          exact hval.trans (by cases isDst <;> rfl)
        · rw [dif_neg hb]; cases isDst <;> rfl
      · rw [dif_neg hact, dif_neg hact]; cases isDst <;> rfl
    congr 1
    · funext e he bit; exact hread false e he bit
    · funext e he bit; exact hread true e he bit

end ResetCtx

private lemma isBadNat_congr {H E μ ϱ Δ S_scale B : ℕ}
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ) (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    {F₁ F₂ K1₁ K1₂ : ℕ} {stepOf₁ stepOf₂ : Fin E → ℕ} {θ₁ θ₂ : ℕ → ℕ} {eV₁ eV₂ : Fin H → ℕ}
    {v : Fin H} {p₁ p₂ : ℕ}
    (hF : F₁ = F₂) (hK1 : K1₁ = K1₂) (hstep : stepOf₁ = stepOf₂) (hθ : θ₁ = θ₂) (heV : eV₁ = eV₂) (hp : p₁ = p₂) :
    (let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
     let jV (v : Fin H) : ℕ := ϱ - eV₁ v
     let subLoadNat (v : Fin H) (j p : ℕ) : ℕ :=
       ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ₁ x.1 >>> (ϱ - j) = p), loadNat v (natToBits x.1)
     let baseMarkTableNat : ℕ → ℕ → Fin H → ℕ → Bool :=
       Nat.rec
         (fun _ v p => decide (subLoadNat v ϱ p > 2 * F₁ * S_scale * B))
         (fun rem prev r' v p =>
           if r' ≤ rem then prev r' v p
           else
             let j := ϱ - (rem + 1)
             decide (subLoadNat v j p > 2 * F₁ * S_scale * B) ||
             prev rem v (2 * p) || prev rem v (2 * p + 1) ||
             (List.finRange E).any fun e =>
               let s := stepOf₁ e
               if 1 ≤ s ∧ s ≤ rem + 1 then
                 let τs := θ₁ (bitsToNat (shift e)) >>> (ϱ - (j + s))
                 (List.range (2 ^ s)).any fun q =>
                   let p' := ((p <<< s) ^^^ q) ^^^ τs
                   (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                   (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
               else false)
     let baseMarkNat (v : Fin H) (j p : ℕ) : Bool := baseMarkTableNat ϱ (ϱ - j) v p
     let eMinEdge (e : Fin E) : ℕ := min (eV₁ (src e)) (eV₁ (dst e))
     let sumWEdge (e : Fin E) : ℕ := ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
     let numCap (e : Fin E) : ℕ := sumWEdge e * K1₁ + 2 ^ (μ - eMinEdge e) * F₁ * B
     let denCap (e : Fin E) : ℕ := 2 ^ (μ - eMinEdge e) * K1₁
     let contactLoadNat (e : Fin E) (c : ℕ) : ℕ :=
       ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ₁ x.1 >>> eMinEdge e = c),
         if isActEdge e then width e (natToBits x.1) else 0
     let contactOverNat (e : Fin E) (c : ℕ) : Bool := decide (contactLoadNat e c * denCap e > numCap e)
     baseMarkNat v (jV v) p₁ ||
     (!isFrozen v &&
       (List.finRange Δ).any fun aIdx =>
         Option.elim (actInc v aIdx) false fun pr =>
           let e := pr.1; let isDst := pr.2
           let d := eV₁ v - eMinEdge e
           let τc := θ₁ (bitsToNat (shift e)) >>> eMinEdge e
           (List.range (2 ^ d)).any fun subC =>
             let c := if isDst then ((p₁ <<< d) ^^^ subC) ^^^ τc else (p₁ <<< d) ^^^ subC
             contactOverNat e c)) =
    (let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
     let jV (v : Fin H) : ℕ := ϱ - eV₂ v
     let subLoadNat (v : Fin H) (j p : ℕ) : ℕ :=
       ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ₂ x.1 >>> (ϱ - j) = p), loadNat v (natToBits x.1)
     let baseMarkTableNat : ℕ → ℕ → Fin H → ℕ → Bool :=
       Nat.rec
         (fun _ v p => decide (subLoadNat v ϱ p > 2 * F₂ * S_scale * B))
         (fun rem prev r' v p =>
           if r' ≤ rem then prev r' v p
           else
             let j := ϱ - (rem + 1)
             decide (subLoadNat v j p > 2 * F₂ * S_scale * B) ||
             prev rem v (2 * p) || prev rem v (2 * p + 1) ||
             (List.finRange E).any fun e =>
               let s := stepOf₂ e
               if 1 ≤ s ∧ s ≤ rem + 1 then
                 let τs := θ₂ (bitsToNat (shift e)) >>> (ϱ - (j + s))
                 (List.range (2 ^ s)).any fun q =>
                   let p' := ((p <<< s) ^^^ q) ^^^ τs
                   (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                   (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
               else false)
     let baseMarkNat (v : Fin H) (j p : ℕ) : Bool := baseMarkTableNat ϱ (ϱ - j) v p
     let eMinEdge (e : Fin E) : ℕ := min (eV₂ (src e)) (eV₂ (dst e))
     let sumWEdge (e : Fin E) : ℕ := ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
     let numCap (e : Fin E) : ℕ := sumWEdge e * K1₂ + 2 ^ (μ - eMinEdge e) * F₂ * B
     let denCap (e : Fin E) : ℕ := 2 ^ (μ - eMinEdge e) * K1₂
     let contactLoadNat (e : Fin E) (c : ℕ) : ℕ :=
       ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ₂ x.1 >>> eMinEdge e = c),
         if isActEdge e then width e (natToBits x.1) else 0
     let contactOverNat (e : Fin E) (c : ℕ) : Bool := decide (contactLoadNat e c * denCap e > numCap e)
     baseMarkNat v (jV v) p₂ ||
     (!isFrozen v &&
       (List.finRange Δ).any fun aIdx =>
         Option.elim (actInc v aIdx) false fun pr =>
           let e := pr.1; let isDst := pr.2
           let d := eV₂ v - eMinEdge e
           let τc := θ₂ (bitsToNat (shift e)) >>> eMinEdge e
           (List.range (2 ^ d)).any fun subC =>
             let c := if isDst then ((p₂ <<< d) ^^^ subC) ^^^ τc else (p₂ <<< d) ^^^ subC
             contactOverNat e c)) := by
  subst hF; subst hK1; subst hstep; subst hθ; subst heV; subst hp; rfl

private lemma badLoadNat_congr {H E μ ϱ Δ S_scale B : ℕ}
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ) (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    {F₁ F₂ K1₁ K1₂ : ℕ}
    {stepOf₁ stepOf₂ : Fin E → ℕ}
    {θ₁ θ₂ : ℕ → ℕ}
    {eV₁ eV₂ : Fin H → ℕ}
    (hF : F₁ = F₂) (hK1 : K1₁ = K1₂) (hstep : stepOf₁ = stepOf₂) (hθ : θ₁ = θ₂) (heV : eV₁ = eV₂) :
    (let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
     let jV (v : Fin H) : ℕ := ϱ - eV₁ v
     let subLoadNat (v : Fin H) (j p : ℕ) : ℕ :=
       ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ₁ x.1 >>> (ϱ - j) = p),
         loadNat v (natToBits x.1)
     let baseMarkTableNat : ℕ → ℕ → Fin H → ℕ → Bool :=
       Nat.rec
         (fun _ v p => decide (subLoadNat v ϱ p > 2 * F₁ * S_scale * B))
         (fun rem prev r' v p =>
           if r' ≤ rem then prev r' v p
           else
             let j := ϱ - (rem + 1)
             decide (subLoadNat v j p > 2 * F₁ * S_scale * B) ||
             prev rem v (2 * p) || prev rem v (2 * p + 1) ||
             (List.finRange E).any fun e =>
               let s := stepOf₁ e
               if 1 ≤ s ∧ s ≤ rem + 1 then
                 let τs := θ₁ (bitsToNat (shift e)) >>> (ϱ - (j + s))
                 (List.range (2 ^ s)).any fun q =>
                   let p' := ((p <<< s) ^^^ q) ^^^ τs
                   (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                   (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
               else false)
     let baseMarkNat (v : Fin H) (j p : ℕ) : Bool := baseMarkTableNat ϱ (ϱ - j) v p
     let eMinEdge (e : Fin E) : ℕ := min (eV₁ (src e)) (eV₁ (dst e))
     let sumWEdge (e : Fin E) : ℕ :=
       ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
     let numCap (e : Fin E) : ℕ := sumWEdge e * K1₁ + 2 ^ (μ - eMinEdge e) * F₁ * B
     let denCap (e : Fin E) : ℕ := 2 ^ (μ - eMinEdge e) * K1₁
     let contactLoadNat (e : Fin E) (c : ℕ) : ℕ :=
       ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ₁ x.1 >>> eMinEdge e = c),
         if isActEdge e then width e (natToBits x.1) else 0
     let contactOverNat (e : Fin E) (c : ℕ) : Bool :=
       decide (contactLoadNat e c * denCap e > numCap e)
     let isBadNat (v : Fin H) (p : ℕ) : Bool :=
       baseMarkNat v (jV v) p ||
       (!isFrozen v &&
         (List.finRange Δ).any fun aIdx =>
           Option.elim (actInc v aIdx) false fun pr =>
             let e := pr.1; let isDst := pr.2
             let d := eV₁ v - eMinEdge e
             let τc := θ₁ (bitsToNat (shift e)) >>> eMinEdge e
             (List.range (2 ^ d)).any fun subC =>
               let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
               contactOverNat e c)
     ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV₁ v)),
       if isBadNat v p.1 then subLoadNat v (jV v) p.1 else 0) =
    (let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
     let jV (v : Fin H) : ℕ := ϱ - eV₂ v
     let subLoadNat (v : Fin H) (j p : ℕ) : ℕ :=
       ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ₂ x.1 >>> (ϱ - j) = p),
         loadNat v (natToBits x.1)
     let baseMarkTableNat : ℕ → ℕ → Fin H → ℕ → Bool :=
       Nat.rec
         (fun _ v p => decide (subLoadNat v ϱ p > 2 * F₂ * S_scale * B))
         (fun rem prev r' v p =>
           if r' ≤ rem then prev r' v p
           else
             let j := ϱ - (rem + 1)
             decide (subLoadNat v j p > 2 * F₂ * S_scale * B) ||
             prev rem v (2 * p) || prev rem v (2 * p + 1) ||
             (List.finRange E).any fun e =>
               let s := stepOf₂ e
               if 1 ≤ s ∧ s ≤ rem + 1 then
                 let τs := θ₂ (bitsToNat (shift e)) >>> (ϱ - (j + s))
                 (List.range (2 ^ s)).any fun q =>
                   let p' := ((p <<< s) ^^^ q) ^^^ τs
                   (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                   (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
               else false)
     let baseMarkNat (v : Fin H) (j p : ℕ) : Bool := baseMarkTableNat ϱ (ϱ - j) v p
     let eMinEdge (e : Fin E) : ℕ := min (eV₂ (src e)) (eV₂ (dst e))
     let sumWEdge (e : Fin E) : ℕ :=
       ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
     let numCap (e : Fin E) : ℕ := sumWEdge e * K1₂ + 2 ^ (μ - eMinEdge e) * F₂ * B
     let denCap (e : Fin E) : ℕ := 2 ^ (μ - eMinEdge e) * K1₂
     let contactLoadNat (e : Fin E) (c : ℕ) : ℕ :=
       ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θ₂ x.1 >>> eMinEdge e = c),
         if isActEdge e then width e (natToBits x.1) else 0
     let contactOverNat (e : Fin E) (c : ℕ) : Bool :=
       decide (contactLoadNat e c * denCap e > numCap e)
     let isBadNat (v : Fin H) (p : ℕ) : Bool :=
       baseMarkNat v (jV v) p ||
       (!isFrozen v &&
         (List.finRange Δ).any fun aIdx =>
           Option.elim (actInc v aIdx) false fun pr =>
             let e := pr.1; let isDst := pr.2
             let d := eV₂ v - eMinEdge e
             let τc := θ₂ (bitsToNat (shift e)) >>> eMinEdge e
             (List.range (2 ^ d)).any fun subC =>
               let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
               contactOverNat e c)
     ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV₂ v)),
       if isBadNat v p.1 then subLoadNat v (jV v) p.1 else 0) := by
  subst hF; subst hK1; subst hstep; subst hθ; subst heV; rfl

private lemma assemble_from_prep
    (k : Type) [Field k] (ζ : ℝ) (a : ℕ) (C_rot : ℝ) (ha : 2 ≤ a) (hC_rot : 0 < C_rot)
    (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (ℛ : TensorNet k (YOf Δ * (yOf Δ + 2 * w0Of a Δ)))
    (hTriv : ℛ.isTrivalent)
    (hEval : ℛ.eval = tagFun k (yOf Δ) (w0Of a Δ))
    (hSize : (ℛ.size : ℝ) ≤ C_rot * (YOf Δ : ℝ) * (w0Of a Δ : ℝ) * (yOf Δ : ℝ) ^ ζ)
    (hPos : 1 ≤ ℛ.numVerts)
    (hTouch : ∀ ie : Fin ℛ.numIntEdges, ∃ (v : Fin ℛ.numVerts) (p : Fin (ℛ.deg v)), ℛ.wire v p = Sum.inl ie)
    (hPerm : ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
      (π : Equiv.Perm (Fin (YOf Δ)))
      (inPay outPay : Fin (YOf Δ) → Fin (w0Of a Δ) → Fin u → Bool),
      (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
        ∏ v : Fin ℛ.numVerts,
          ι (∏ q : Fin u, ℛ.table v fun p =>
            Sum.casesOn (motive := fun _ => Bool) (ℛ.wire v p)
              (fun ie => intA ie q)
              (fun extBit =>
                let ep := finProdFinEquiv.symm extBit
                let aIdx : Fin (YOf Δ) := ep.1
                if h1 : ep.2.1 < yOf Δ then Nat.testBit (π aIdx).1 ep.2.1
                else if h2 : ep.2.1 < yOf Δ + w0Of a Δ then
                  inPay aIdx ⟨ep.2.1 - yOf Δ, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ q
                else
                  outPay aIdx ⟨ep.2.1 - (yOf Δ + w0Of a Δ),
                    Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
                      (Nat.lt_of_lt_of_eq ep.2.2
                        ((congrArg (yOf Δ + ·) (Nat.two_mul (w0Of a Δ))).trans
                          (Nat.add_assoc (yOf Δ) (w0Of a Δ) (w0Of a Δ)).symm))⟩ q))) =
        if ∀ (aIdx : Fin (YOf Δ)) (b : Fin (w0Of a Δ)) (q : Fin u),
            outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0)
    (H E μ ϱ D_full B u S_scale : ℕ) (σ : ℝ)
    (hϱ1 : 1 ≤ ϱ) (hϱμ : ϱ ≤ μ) (hΔD : Δ ≤ D_full) (hu1 : 1 ≤ u) (huB : u ≤ B)
    (hS1 : 1 ≤ S_scale) (hc_res : FOf a Δ ≤ 2 ^ ϱ)
    (hσ : ((FOf a Δ * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ)
    (isFrozen : Fin H → Bool) (src dst : Fin E → Fin H)
    (shift : Fin E → (Fin μ → Bool)) (width : Fin E → (Fin μ → Bool) → ℕ)
    (loadNat : Fin H → (Fin μ → Bool) → ℕ)
    (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
    (tethInc : Fin H → Fin D_full → Option (Fin E × Bool))
    (hNoFF : ∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true))
    (hActInc : ∀ v : Fin H, isFrozen v = false →
      ∀ (e : Fin E) (isDst : Bool),
        ((!isFrozen (src e) && !isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin Δ, actInc v idx = some (e, isDst))
    (hActInj : ∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂)
    (hTethInc : ∀ v : Fin H,
      ∀ (e : Fin E) (isDst : Bool),
        ((isFrozen (src e) != isFrozen (dst e)) = true ∧ (if isDst then dst e = v else src e = v)) ↔
          ∃ idx : Fin D_full, tethInc v idx = some (e, isDst))
    (hTethInj : ∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂)
    (hDiv : ∀ e x, (!isFrozen (src e) && !isFrozen (dst e)) = true → u ∣ width e x)
    (hLoadCap : ∀ v x, loadNat v x ≤ S_scale * B)
    (hActLoad : ∀ v x, isFrozen v = false →
      S_scale * ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x) +
        (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e)))) ≤ loadNat v x)
    {numH : ℕ}
    {θVal : Fin numH → ℕ → ℕ}
    {eV : Fin H → ℕ}
    {jUnm : Fin numH → Fin H → (Fin μ → Bool) → ℕ}
    {P_mark : Fin numH → Fin H → (Fin μ → Bool) → Prop}
    {isBad_3 : Fin numH → Fin H → (Fin μ → Bool) → Bool}
    {qOfEdge : Fin E → ℕ}
    {contactOff : Fin H → Fin Δ → ℕ → ℕ}
    {isBad_5 : ∀ (_idx : Fin numH) (v : Fin H), Fin (2 ^ (μ - eV v)) → Bool}
    {termOf_x : Fin numH → Fin H → Fin (2 ^ μ) → Fin (YOf Δ)}
    {isBad_6a : Fin numH → Fin H → (Fin μ → Bool) → Bool}
    {isBad_6b : ∀ (_idx : Fin numH) (v : Fin H), Fin (2 ^ (μ - eV v)) → Bool}
    {unitsAToJ_6 : ∀ (_idx : Fin numH) (v : Fin H), Fin (2 ^ (μ - eV v)) → Fin (YOf Δ) → Fin (YOf Δ) → ℕ}
    {isBad_7 : ∀ (_idx : Fin numH) (v : Fin H), Fin (2 ^ (μ - eV v)) → Bool}
    {unitsAToJ_7 matM : ∀ (_idx : Fin numH) (v : Fin H), Fin (2 ^ (μ - eV v)) → Fin (YOf Δ) → Fin (YOf Δ) → ℕ}
    {bvnPerm : ∀ (_idx : Fin numH) (v : Fin H), Fin (2 ^ (μ - eV v)) →
        Fin ((10 * FOf a Δ * B) / (YOf Δ * u * w0Of a Δ) + 1) → Fin (YOf Δ) → Fin (YOf Δ)}
    {badLoadNat : Fin numH → ℕ}
    (hP1 : 1 ≤ numH ∧ numH ≤ 16 * μ ^ 2 * (2 ^ ϱ) ^ 2 ∧
      1 ≤ yOf Δ ∧ 16 * K1Of Δ + 2 ≤ YOf Δ ∧ 1 ≤ w0Of a Δ ∧ YOf Δ ∣ 2 * FOf a Δ ∧ 2 * (YOf Δ) ^ 2 * w0Of a Δ ≤ FOf a Δ ∧
      1 ≤ fExpOf a Δ ∧ fExpOf a Δ ≤ ϱ ∧
      ((10 * FOf a Δ * B) / (YOf Δ * u * w0Of a Δ) + 1) * YOf Δ * w0Of a Δ * u ≤ 11 * FOf a Δ * B ∧
      ((8 * FOf a Δ * B) / (YOf Δ * u) + 1) * u * YOf Δ ≤ 9 * FOf a Δ * B ∧
      Nat.log 2 (2 * (D_full * K_rc (64 * Nat.clog 2 (4 * D_full)) * (YOf Δ + 1) + 3)) ≤ 270 * Nat.log 2 (2 * D_full) ∧
      (∀ (idx : Fin numH) (x : Fin (2 ^ μ)), θVal idx x.1 < 2 ^ μ) ∧
      (∀ (idx : Fin numH) (x y : Fin (2 ^ μ)),
        θVal idx (x.1 ^^^ y.1) = θVal idx x.1 ^^^ θVal idx y.1) ∧
      (∀ idx : Fin numH,
        Function.Bijective fun x : Fin (2 ^ μ) =>
          (⟨θVal idx x.1 % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos μ)⟩ : Fin (2 ^ μ))))
    (hP2 : (∀ v, fExpOf a Δ ≤ eV v ∧ eV v ≤ ϱ) ∧
      (∀ e,
        let st := if (isFrozen (src e) != isFrozen (dst e)) then 64 * Nat.clog 2 (4 * D_full) else scOf Δ
        eV (src e) ≤ eV (dst e) + st / 2 ∧ eV (dst e) ≤ eV (src e) + st / 2) ∧
      (∑ v : Fin H, (2 ^ μ : ℝ) / ((2 ^ eV v : ℕ) : ℝ)) ≤
        (2 * σ + 4 * ((∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ))) /
          ((FOf a Δ : ℝ) * (B : ℝ)))
    (hP3a : ∀ idx v x,
        ϱ - eV v ≤ jUnm idx v x ∧ jUnm idx v x ≤ ϱ ∧ P_mark idx v x ∧
        (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
            θVal idx x'.1 >>> (ϱ - jUnm idx v x) = θVal idx (bitsToNat x) >>> (ϱ - jUnm idx v x)),
          loadNat v (natToBits x'.1)) ≤ 2 * FOf a Δ * S_scale * B)
    (hP3b : ∀ idx v x, isBad_3 idx v x = false → jUnm idx v x = ϱ - eV v)
    (hP3c : ∀ (idx : Fin numH) (e : Fin E) (x : Fin μ → Bool),
        let st := if (isFrozen (src e) != isFrozen (dst e)) then 64 * Nat.clog 2 (4 * D_full) else scOf Δ
        let j₁ := jUnm idx (src e) x
        let j₂ := jUnm idx (dst e) (xorVec x (shift e))
        let p₁ := (θVal idx (bitsToNat x) >>> (ϱ - j₁)) % 2 ^ j₁
        let p₂ := (θVal idx (bitsToNat (xorVec x (shift e))) >>> (ϱ - j₂)) % 2 ^ j₂
        let τ_lo := θVal idx (bitsToNat (shift e)) % 2 ^ ϱ
        j₁ ≤ j₂ + st ∧ j₂ ≤ j₁ + st ∧
        relCodeOf ϱ st j₁ j₂ p₂ τ_lo < K_rc st ∧
        applyRelCode ϱ st j₁ p₁ τ_lo (relCodeOf ϱ st j₁ j₂ p₂ τ_lo) = some (j₂, p₂) ∧
        relCodeOf ϱ st j₂ j₁ p₁ τ_lo < K_rc st ∧
        applyRelCode ϱ st j₂ p₂ τ_lo (relCodeOf ϱ st j₂ j₁ p₁ τ_lo) = some (j₁, p₁))
    (hP4 : (∀ e, 1 ≤ qOfEdge e) ∧
      (∀ v, isFrozen v = false →
        (∑ aIdx : Fin Δ, Option.elim (actInc v aIdx) 0 fun pr =>
          2 ^ (eV v - min (eV (src pr.1)) (eV (dst pr.1))) * qOfEdge pr.1) < YOf Δ / 2) ∧
      (∀ v a₁ a₂ pr₁ pr₂ s₁ s₂,
        isFrozen v = false →
        actInc v a₁ = some pr₁ → actInc v a₂ = some pr₂ →
        s₁ < 2 ^ (eV v - min (eV (src pr₁.1)) (eV (dst pr₁.1))) →
        s₂ < 2 ^ (eV v - min (eV (src pr₂.1)) (eV (dst pr₂.1))) →
        (a₁ ≠ a₂ ∨ s₁ ≠ s₂) →
        ∀ t₁ t₂, t₁ < qOfEdge pr₁.1 → t₂ < qOfEdge pr₂.1 →
          contactOff v a₁ s₁ + t₁ ≠ contactOff v a₂ s₂ + t₂))
    (hP5 : ∀ idx v (p : Fin (2 ^ (μ - eV v))) (a' : Fin (YOf Δ)),
      isFrozen v = false → isBad_5 idx v p = false →
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          (!isFrozen v && decide ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e (natToBits x.1)) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec (natToBits x.1) (shift e))) = 0)) = false ∧
          θVal idx x.1 >>> eV v = p.1 ∧ termOf_x idx v x = a'),
        loadNat v (natToBits x.1)) ≤ (3 * FOf a Δ / YOf Δ) * S_scale * B)
    (hP6 :
      let unitRank (idx : Fin numH) (e : Fin E) (xSrc : Fin μ → Bool) (chunk : ℕ) : ℕ :=
        let eMin := min (eV (src e)) (eV (dst e))
        let bSrc := θVal idx (bitsToNat xSrc)
        let c := bSrc >>> eMin
        let off := bSrc % 2 ^ eMin
        (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
            θVal idx x'.1 >>> eMin = c ∧ θVal idx x'.1 % 2 ^ eMin < off),
          (width e (natToBits x'.1) / u)) + chunk
      let unitOutTerm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) (aIdx : Fin Δ) (chunk : ℕ) : Fin (YOf Δ) :=
        Option.elim (actInc v aIdx) ⟨0, Nat.two_pow_pos (yOf Δ)⟩ fun pr =>
          let e := pr.1; let isDst := pr.2
          let xSrc := if isDst then xorVec x (shift e) else x
          let d := eV v - min (eV (src e)) (eV (dst e))
          let subC := (θVal idx (bitsToNat x) >>> min (eV (src e)) (eV (dst e))) % 2 ^ d
          let rk := unitRank idx e xSrc chunk
          let t := rk / ((8 * FOf a Δ * B) / (YOf Δ * u) + 1)
          ⟨min (YOf Δ - 1) (contactOff v aIdx subC + t),
            Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos (yOf Δ)) Nat.zero_lt_one)⟩
      (∀ idx v x aIdx pr ch,
        isFrozen v = false →
        isBad_6a idx v x = false →
        actInc v aIdx = some pr →
        ch < (if pr.2 then width pr.1 (xorVec x (shift pr.1)) else width pr.1 x) / u →
        let xSrc := if pr.2 then xorVec x (shift pr.1) else x
        let d := eV v - min (eV (src pr.1)) (eV (dst pr.1))
        let subC := (θVal idx (bitsToNat x) >>> min (eV (src pr.1)) (eV (dst pr.1))) % 2 ^ d
        let rk := unitRank idx pr.1 xSrc ch
        let C_out := (8 * FOf a Δ * B) / (YOf Δ * u) + 1
        rk / C_out < qOfEdge pr.1 ∧
        (unitOutTerm idx v x aIdx ch).1 = contactOff v aIdx subC + rk / C_out ∧
        contactOff v aIdx subC + rk / C_out < YOf Δ / 2) ∧
      (∀ idx v (p : Fin (2 ^ (μ - eV v))) (j : Fin (YOf Δ)),
        isFrozen v = false → isBad_6b idx v p = false →
        (∑ a' : Fin (YOf Δ), unitsAToJ_6 idx v p a' j) ≤ (8 * FOf a Δ * B) / (YOf Δ * u) + 1) ∧
      (∀ idx e (x₁ x₂ : Fin μ → Bool) ch₁ ch₂,
        θVal idx (bitsToNat x₁) >>> min (eV (src e)) (eV (dst e)) =
          θVal idx (bitsToNat x₂) >>> min (eV (src e)) (eV (dst e)) →
        ch₁ < width e x₁ / u → ch₂ < width e x₂ / u →
        unitRank idx e x₁ ch₁ = unitRank idx e x₂ ch₂ →
        x₁ = x₂ ∧ ch₁ = ch₂))
    (hP7 : ∀ idx v (p : Fin (2 ^ (μ - eV v))),
      isFrozen v = false → isBad_7 idx v p = false →
      (∀ a' : Fin (YOf Δ), ∑ j : Fin (YOf Δ), matM idx v p a' j ≤ (10 * FOf a Δ * B) / (YOf Δ * u * w0Of a Δ) + 1) ∧
      (∀ j : Fin (YOf Δ), ∑ a' : Fin (YOf Δ), matM idx v p a' j ≤ (10 * FOf a Δ * B) / (YOf Δ * u * w0Of a Δ) + 1) ∧
      (∀ l, Function.Bijective (bvnPerm idx v p l)) ∧
      (∀ a' j, unitsAToJ_7 idx v p a' j ≤
        (Finset.univ.filter fun l => bvnPerm idx v p l a' = j).card * w0Of a Δ))
    (hP8 : (WDetOf Δ : ℝ) *
      ((∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ)) ≤
      ((∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)) + σ)
    (hisBad_3 : ∀ idx v x (h : θVal idx (bitsToNat x) >>> eV v < 2 ^ (μ - eV v)),
      isBad_3 idx v x = isBad_5 idx v ⟨θVal idx (bitsToNat x) >>> eV v, h⟩)
    (hisBad_6a : ∀ idx v x (h : θVal idx (bitsToNat x) >>> eV v < 2 ^ (μ - eV v)),
      isBad_6a idx v x = isBad_5 idx v ⟨θVal idx (bitsToNat x) >>> eV v, h⟩)
    (_hisBad_6b : ∀ idx v p, isBad_6b idx v p = isBad_5 idx v p)
    (hisBad_7 : ∀ idx v p, isBad_7 idx v p = isBad_5 idx v p)
    (hcontactOff_def : ∀ v aIdx subC,
      contactOff v aIdx subC =
        (∑ a' ∈ Finset.univ.filter (fun a' : Fin Δ => a'.1 < aIdx.1),
          Option.elim (actInc v a') 0 fun pr =>
            2 ^ (eV v - min (eV (src pr.1)) (eV (dst pr.1))) * qOfEdge pr.1) +
        Option.elim (actInc v aIdx) 0 fun pr => subC * qOfEdge pr.1)
    (hUnitsAToJ_7_def :
      let unitRank (idx : Fin numH) (e : Fin E) (xSrc : Fin μ → Bool) (chunk : ℕ) : ℕ :=
        let eMin := min (eV (src e)) (eV (dst e))
        let bSrc := θVal idx (bitsToNat xSrc)
        let c := bSrc >>> eMin
        let off := bSrc % 2 ^ eMin
        (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
            θVal idx x'.1 >>> eMin = c ∧ θVal idx x'.1 % 2 ^ eMin < off),
          (width e (natToBits x'.1) / u)) + chunk
      let unitOutTerm (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) (aIdx : Fin Δ) (chunk : ℕ) : Fin (YOf Δ) :=
        Option.elim (actInc v aIdx) ⟨0, Nat.two_pow_pos (yOf Δ)⟩ fun pr =>
          let e := pr.1; let isDst := pr.2
          let xSrc := if isDst then xorVec x (shift e) else x
          let d := eV v - min (eV (src e)) (eV (dst e))
          let subC := (θVal idx (bitsToNat x) >>> min (eV (src e)) (eV (dst e))) % 2 ^ d
          let rk := unitRank idx e xSrc chunk
          let t := rk / ((8 * FOf a Δ * B) / (YOf Δ * u) + 1)
          ⟨min (YOf Δ - 1) (contactOff v aIdx subC + t),
            Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos (yOf Δ)) Nat.zero_lt_one)⟩
      ∀ idx v (p : Fin (2 ^ (μ - eV v))) a' j',
        unitsAToJ_7 idx v p a' j' =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
              (!isFrozen v && decide ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e (natToBits x.1)) +
                (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec (natToBits x.1) (shift e))) = 0)) = false ∧
              θVal idx x.1 >>> eV v = p.1 ∧ termOf_x idx v x = a'),
            ∑ aIdx : Fin Δ,
              Option.elim (actInc v aIdx) 0 fun pr =>
                (Finset.univ.filter fun ch : Fin ((if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1))
                    else width pr.1 (natToBits x.1)) / u) =>
                  unitOutTerm idx v (natToBits x.1) aIdx ch.1 = j').card)
    (hBadLoad_def : ∀ idx,
      badLoadNat idx =
        ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
          if isBad_5 idx v p then
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (ϱ - (ϱ - eV v)) = p.1),
              loadNat v (natToBits x.1)
          else 0)
    (θVal_out : Fin numH → ℕ → ℕ) (badLoadNat_out : Fin numH → ℕ)
    (hθ_eq : θVal = θVal_out) (hbad_eq : badLoadNat = badLoadNat_out) :
    let r : ℕ := 2 ^ ϱ
    let μ_out : ℕ := μ - ϱ
    let c_H_res : ℕ :=
      2 + 1 + 2 * YOf Δ + ℛ.numVerts + 2 * YOf Δ * (2 ^ (hRowOf a Δ + 1) - 1) +
        YOf Δ * (2 ^ (yOf Δ + 1) - 1) + YOf Δ * (2 ^ (hRcOf Δ + 1) - 1) + 2 * (2 ^ (hBadOf Δ + 1) - 1)
    let c_B_res : ℕ := 200 * FOf a Δ * (1 + ℛ.size)
    let numAuxTypes : ℕ := 3 + ℛ.numVerts
    let auxArity (t : Fin numAuxTypes) : ℕ :=
      if h3 : t.1 < 3 then (if t.1 = 2 then 2 * u else u)
      else ℛ.deg ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩ * u
    let auxTab (t : Fin numAuxTypes) : (Fin (auxArity t) → Bool) → k :=
      if h3 : t.1 < 3 then
        if h2 : t.1 = 2 then
          fun x => idWireTab k u (fun p => x (p.cast
            (((dif_pos h3 : auxArity t = (if t.1 = 2 then 2 * u else u)).trans (if_pos h2)).symm)))
        else if t.1 = 1 then
          fun x => const1Tab k u (fun p => x (p.cast
            (((dif_pos h3 : auxArity t = (if t.1 = 2 then 2 * u else u)).trans (if_neg h2)).symm)))
        else
          fun x => const0Tab k u (fun p => x (p.cast
            (((dif_pos h3 : auxArity t = (if t.1 = 2 then 2 * u else u)).trans (if_neg h2)).symm)))
      else
        fun x =>
          let rv : Fin ℛ.numVerts := ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩
          ∏ q : Fin u, ℛ.table rv (fun p : Fin (ℛ.deg rv) =>
            x (Fin.cast (dif_neg h3 : auxArity t = ℛ.deg rv * u).symm
              ⟨p.1 * u + q.1,
                Nat.lt_of_lt_of_le
                  (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * u)) (Nat.succ_mul p.1 u).symm)
                  (Nat.mul_le_mul_right u p.2)⟩))
    let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
    let M_real : ℝ := (∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
    let originPos (v' : Fin (c_H_res * r * H)) : Fin H := ⟨v'.1 / (c_H_res * r), Nat.div_lt_of_lt_mul v'.2⟩
    let isFrozen_out (v' : Fin (c_H_res * r * H)) : Bool := isFrozen (originPos v')
    let adj1 (u₀ v₀ : Fin H) : Prop :=
      u₀ = v₀ ∨ ∃ e : Fin E, (src e = u₀ ∧ dst e = v₀) ∨ (dst e = u₀ ∧ src e = v₀)
    let FrozenOcc := { vx : Fin H × (Fin μ → Bool) // isFrozen vx.1 = true }
    ∃ (D_full_out : ℕ)
      (E_out : Fin numH → ℕ)
      (src_out dst_out : ∀ (idx : Fin numH), Fin (E_out idx) → Fin (c_H_res * r * H))
      (shift_out : ∀ (idx : Fin numH), Fin (E_out idx) → (Fin μ_out → Bool))
      (width_out : ∀ (idx : Fin numH), Fin (E_out idx) → (Fin μ_out → Bool) → ℕ)
      (frozenPos_out : Fin numH → FrozenOcc → Fin (c_H_res * r * H) × (Fin μ_out → Bool))
      (cellOfIn : Fin numH → Fin H → (Fin μ → Bool) → Fin (c_H_res * r * H) × (Fin μ_out → Bool))
      (cellNumIn : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
      (cellInList : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
        Fin (cellNumIn idx v' x') → Fin H × (Fin μ → Bool))
      (cellNumAux : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
      (cellAuxType : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
        Fin (cellNumAux idx v' x') → Fin numAuxTypes)
      (cellNumIntBundles : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
      (cellIntBundleWidth : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
        Fin (cellNumIntBundles idx v' x') → ℕ)
      (numAtomOuter : Fin numH → ℕ)
      (atomWidth : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → ℕ)
      (atomSrc atomDst : ∀ (idx : Fin numH), Fin (numAtomOuter idx) →
        Fin (c_H_res * r * H) × (Fin μ_out → Bool))
      (atomHostEdge : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → Fin (E_out idx))
      (atomEdgeOff : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → ℕ)
      (cellNumAtt : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
      (cellAtt : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
        Fin (cellNumAtt idx v' x') → Fin 7 → ℕ),
      let isActEdge_out (idx : Fin numH) (e' : Fin (E_out idx)) : Bool :=
        !isFrozen_out (src_out idx e') && !isFrozen_out (dst_out idx e')
      let outWidth_out (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
        ∑ e' ∈ Finset.univ.filter (fun e' => src_out idx e' = v'), width_out idx e' x'
      let inWidth_out (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
        ∑ e' ∈ Finset.univ.filter (fun e' => dst_out idx e' = v'),
          width_out idx e' (xorVec x' (shift_out idx e'))
      let X_out (idx : Fin numH) : ℕ :=
        ∑ e' ∈ Finset.univ.filter (fun e' => isActEdge_out idx e' = true),
          ∑ x' : Fin μ_out → Bool, width_out idx e' x'
      let OutPort (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) :=
        (Σ' (e' : Fin (E_out idx)) (_ : src_out idx e' = v'),
          Fin (width_out idx e' x')) ⊕
        (Σ' (e' : Fin (E_out idx)) (_ : dst_out idx e' = v'),
          Fin (width_out idx e' (xorVec x' (shift_out idx e'))))
      ∃ (inPortWireOut : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
          (q : Fin (cellNumIn idx v' x')) (e : Fin E),
          src e = (cellInList idx v' x' q).1 →
          Fin (width e (cellInList idx v' x' q).2) →
          (Σ ib : Fin (cellNumIntBundles idx v' x'),
            Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
        (inPortWireIn : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
          (q : Fin (cellNumIn idx v' x')) (e : Fin E),
          dst e = (cellInList idx v' x' q).1 →
          Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e))) →
          (Σ ib : Fin (cellNumIntBundles idx v' x'),
            Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
        (auxPortWire : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
          (a : Fin (cellNumAux idx v' x')),
          Fin (auxArity (cellAuxType idx v' x' a)) →
          (Σ ib : Fin (cellNumIntBundles idx v' x'),
            Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
        (tetherOut : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
          (vx : FrozenOcc), frozenPos_out idx vx = (v', x') →
          (e : Fin E) → src e = vx.1.1 → Fin (width e vx.1.2) →
          OutPort idx v' x')
        (tetherIn : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
          (vx : FrozenOcc), frozenPos_out idx vx = (v', x') →
          (e : Fin E) → dst e = vx.1.1 → Fin (width e (xorVec vx.1.2 (shift e))) →
          OutPort idx v' x')
        (tetherOutSlice : ∀ (idx : Fin numH) (vx : FrozenOcc) (e : Fin E),
          src e = vx.1.1 → Fin (E_out idx) × ℕ)
        (tetherInSlice : ∀ (idx : Fin numH) (vx : FrozenOcc) (e : Fin E),
          dst e = vx.1.1 → Fin (E_out idx) × ℕ),
        1 ≤ numH ∧ numH ≤ 16 * (μ * μ) * (r * r) ∧
        Nat.log 2 (2 * D_full_out) ≤ 270 * Nat.log 2 (2 * D_full) ∧
        (∀ (idx : Fin numH),
          (∀ (e' : Fin (E_out idx)), ¬(isFrozen_out (src_out idx e') = true ∧ isFrozen_out (dst_out idx e') = true)) ∧
          (∀ (v' : Fin (c_H_res * r * H)), isFrozen_out v' = false →
            (Finset.univ.filter (fun e' => isActEdge_out idx e' = true ∧ src_out idx e' = v')).card +
            (Finset.univ.filter (fun e' => isActEdge_out idx e' = true ∧ dst_out idx e' = v')).card ≤ 3) ∧
          (∀ (v' : Fin (c_H_res * r * H)),
            (Finset.univ.filter (fun e' => src_out idx e' = v')).card +
            (Finset.univ.filter (fun e' => dst_out idx e' = v')).card ≤ D_full_out) ∧
          (∀ (e' : Fin (E_out idx)), adj1 (originPos (src_out idx e')) (originPos (dst_out idx e'))) ∧
          (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool), isActEdge_out idx e' = true → u ∣ width_out idx e' x') ∧
          ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
            (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool), width_out idx e' x' = 0 ∨ u ≤ width_out idx e' x') ∧
            numAtomOuter idx ≤ c_B_res * c_H_res * (B / u) * H * 2 ^ μ) ∧
          (∀ ao : Fin (numAtomOuter idx),
            0 < atomWidth idx ao ∧
            atomSrc idx ao ≠ atomDst idx ao ∧
            (atomSrc idx ao).1 = src_out idx (atomHostEdge idx ao) ∧
            (atomDst idx ao).1 = dst_out idx (atomHostEdge idx ao) ∧
            (atomDst idx ao).2 =
              xorVec (atomSrc idx ao).2 (shift_out idx (atomHostEdge idx ao)) ∧
            atomEdgeOff idx ao + atomWidth idx ao ≤
              width_out idx (atomHostEdge idx ao) (atomSrc idx ao).2) ∧
          (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool),
            width_out idx e' x' =
              ∑ ao ∈ Finset.univ.filter (fun ao : Fin (numAtomOuter idx) =>
                  atomHostEdge idx ao = e' ∧ (atomSrc idx ao).2 = x'),
                atomWidth idx ao) ∧
          (∀ ao : Fin (numAtomOuter idx),
            (Finset.univ.filter fun c : Σ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAtt idx v' x') =>
              cellAtt idx c.1 c.2.1 c.2.2 5 = 1 ∧
              cellAtt idx c.1 c.2.1 c.2.2 6 = ao.1).card ≤ 2) ∧
          (∀ vx : FrozenOcc,
            originPos (frozenPos_out idx vx).1 = vx.1.1 ∧
            (frozenPos_out idx vx).2 = natToBits (θVal_out idx (bitsToNat vx.1.2) >>> ϱ)) ∧
          (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool), isFrozen_out v' = true →
            let grp := Finset.univ.filter (fun vx : FrozenOcc =>
              frozenPos_out idx vx = (v', x'))
            (∑ vx ∈ grp, loadNat vx.1.1 vx.1.2) ≤ 2 * FOf a Δ * S_scale * B ∧
            outWidth_out idx v' x' + inWidth_out idx v' x' ≤
              ∑ vx ∈ grp,
                ((∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ src e = vx.1.1),
                  width e vx.1.2) +
                (∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ dst e = vx.1.1),
                  width e (xorVec vx.1.2 (shift e))))) ∧
          (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) (vx : FrozenOcc)
             (hvx : frozenPos_out idx vx = (v', x'))
             (e : Fin E) (he : src e = vx.1.1) (bit : Fin (width e vx.1.2)),
            let sl := tetherOutSlice idx vx e he
            Sum.casesOn (motive := fun _ => Prop) (tetherOut idx v' x' vx hvx e he bit)
              (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
              (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
          (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) (vx : FrozenOcc)
             (hvx : frozenPos_out idx vx = (v', x'))
             (e : Fin E) (he : dst e = vx.1.1) (bit : Fin (width e (xorVec vx.1.2 (shift e)))),
            let sl := tetherInSlice idx vx e he
            Sum.casesOn (motive := fun _ => Prop) (tetherIn idx v' x' vx hvx e he bit)
              (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
              (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
          (∀ (v₀ : Fin H) (x₀ : Fin μ → Bool), isFrozen v₀ = false →
            isFrozen_out (cellOfIn idx v₀ x₀).1 = false ∧
            ∃! q : Fin (cellNumIn idx (cellOfIn idx v₀ x₀).1 (cellOfIn idx v₀ x₀).2),
              cellInList idx (cellOfIn idx v₀ x₀).1 (cellOfIn idx v₀ x₀).2 q = (v₀, x₀)) ∧
          (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool), isFrozen_out v' = false →
            outWidth_out idx v' x' + inWidth_out idx v' x' ≤ c_B_res * B ∧
            (∑ q : Fin (cellNumIn idx v' x'),
              loadNat (cellInList idx v' x' q).1 (cellInList idx v' x' q).2) ≤
              3 * FOf a Δ * S_scale * B ∧
            (∑ a : Fin (cellNumAux idx v' x'),
              auxArity (cellAuxType idx v' x' a)) ≤ c_B_res * B ∧
            (∑ ib : Fin (cellNumIntBundles idx v' x'),
              cellIntBundleWidth idx v' x' ib) ≤ c_B_res * B ∧
            cellNumAux idx v' x' ≤ c_B_res * (B / u) ∧
            cellNumIntBundles idx v' x' ≤ c_B_res * (B / u) ∧
            ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
              cellNumIn idx v' x' ≤ c_B_res * (B / u) ∧
              cellNumAtt idx v' x' ≤ c_B_res * (B / u)) ∧
            (∀ q : Fin (cellNumIn idx v' x'),
              let vx := cellInList idx v' x' q
              isFrozen vx.1 = false ∧
              cellOfIn idx vx.1 vx.2 = (v', x') ∧
              originPos v' = vx.1 ∧
              x' = natToBits (θVal_out idx (bitsToNat vx.2) >>> ϱ)) ∧
            (∀ ib : Fin (cellNumIntBundles idx v' x'),
              (Finset.univ.filter fun j : Fin (cellNumAtt idx v' x') =>
                cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = ib.1).card ≤ 2) ∧
            (∀ j : Fin (cellNumAtt idx v' x'),
              cellAtt idx v' x' j 0 ≤ 1 ∧
              (cellAtt idx v' x' j 0 = 0 →
                cellAtt idx v' x' j 1 < cellNumIn idx v' x' ∧
                cellAtt idx v' x' j 2 < E ∧ cellAtt idx v' x' j 3 ≤ 1) ∧
              (cellAtt idx v' x' j 0 = 1 →
                cellAtt idx v' x' j 1 < cellNumAux idx v' x') ∧
              cellAtt idx v' x' j 4 ≤ 3 * B ∧
              cellAtt idx v' x' j 5 ≤ 1 ∧
              (cellAtt idx v' x' j 5 = 0 →
                cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x') ∧
              (cellAtt idx v' x' j 5 = 1 →
                cellAtt idx v' x' j 6 < numAtomOuter idx)) ∧
            (∀ (q : Fin (cellNumIn idx v' x')) (e : Fin E)
               (he : src e = (cellInList idx v' x' q).1)
               (bit : Fin (width e (cellInList idx v' x' q).2)),
              ∃ j : Fin (cellNumAtt idx v' x'),
                cellAtt idx v' x' j 0 = 0 ∧ cellAtt idx v' x' j 1 = q.1 ∧
                cellAtt idx v' x' j 2 = e.1 ∧ cellAtt idx v' x' j 3 = 0 ∧
                cellAtt idx v' x' j 4 ≤ bit.1 ∧
                Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                  (fun p =>
                    cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = p.1.1 ∧
                    bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                  (fun op =>
                    ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                      cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                      bit.1 = cellAtt idx v' x' j 4 + off.1 ∧
                      Sum.casesOn (motive := fun _ => Prop) op
                        (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1)
                        (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
            (∀ (q : Fin (cellNumIn idx v' x')) (e : Fin E)
               (he : dst e = (cellInList idx v' x' q).1)
               (bit : Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e)))),
              ∃ j : Fin (cellNumAtt idx v' x'),
                cellAtt idx v' x' j 0 = 0 ∧ cellAtt idx v' x' j 1 = q.1 ∧
                cellAtt idx v' x' j 2 = e.1 ∧ cellAtt idx v' x' j 3 = 1 ∧
                cellAtt idx v' x' j 4 ≤ bit.1 ∧
                Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                  (fun p =>
                    cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = p.1.1 ∧
                    bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                  (fun op =>
                    ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                      cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                      bit.1 = cellAtt idx v' x' j 4 + off.1 ∧
                      Sum.casesOn (motive := fun _ => Prop) op
                        (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1)
                        (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
            (∀ (a : Fin (cellNumAux idx v' x'))
               (p : Fin (auxArity (cellAuxType idx v' x' a))),
              ∃ j : Fin (cellNumAtt idx v' x'),
                cellAtt idx v' x' j 0 = 1 ∧ cellAtt idx v' x' j 1 = a.1 ∧
                cellAtt idx v' x' j 4 ≤ p.1 ∧
                Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                  (fun q =>
                    cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = q.1.1 ∧
                    p.1 = cellAtt idx v' x' j 4 + q.2.1)
                  (fun op =>
                    ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                      cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                      p.1 = cellAtt idx v' x' j 4 + off.1 ∧
                      Sum.casesOn (motive := fun _ => Prop) op
                        (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + off.1)
                        (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
            (∀ (j : Fin (cellNumAtt idx v' x')) (q : Fin (cellNumIn idx v' x')) (e : Fin E)
               (he : src e = (cellInList idx v' x' q).1)
               (bit : Fin (width e (cellInList idx v' x' q).2)),
              cellAtt idx v' x' j 0 = 0 → cellAtt idx v' x' j 1 = q.1 →
              cellAtt idx v' x' j 2 = e.1 → cellAtt idx v' x' j 3 = 0 →
              cellAtt idx v' x' j 4 ≤ bit.1 →
              (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                 (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                bit.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                  (fun p => p.1.1 = cellAtt idx v' x' j 6 ∧ bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                  (fun _ => False)) ∧
              (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                 (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                bit.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                  (fun _ => False)
                  (fun op =>
                    let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                    Sum.casesOn (motive := fun _ => Prop) op
                      (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))
                      (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))))) ∧
            (∀ (j : Fin (cellNumAtt idx v' x')) (q : Fin (cellNumIn idx v' x')) (e : Fin E)
               (he : dst e = (cellInList idx v' x' q).1)
               (bit : Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e)))),
              cellAtt idx v' x' j 0 = 0 → cellAtt idx v' x' j 1 = q.1 →
              cellAtt idx v' x' j 2 = e.1 → cellAtt idx v' x' j 3 = 1 →
              cellAtt idx v' x' j 4 ≤ bit.1 →
              (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                 (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                bit.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                  (fun p => p.1.1 = cellAtt idx v' x' j 6 ∧ bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                  (fun _ => False)) ∧
              (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                 (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                bit.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                  (fun _ => False)
                  (fun op =>
                    let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                    Sum.casesOn (motive := fun _ => Prop) op
                      (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))
                      (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))))) ∧
            (∀ (j : Fin (cellNumAtt idx v' x')) (a : Fin (cellNumAux idx v' x'))
               (p : Fin (auxArity (cellAuxType idx v' x' a))),
              cellAtt idx v' x' j 0 = 1 → cellAtt idx v' x' j 1 = a.1 →
              cellAtt idx v' x' j 4 ≤ p.1 →
              (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                 (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                p.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                  (fun q => q.1.1 = cellAtt idx v' x' j 6 ∧ p.1 = cellAtt idx v' x' j 4 + q.2.1)
                  (fun _ => False)) ∧
              (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                 (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                p.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                  (fun _ => False)
                  (fun op =>
                    let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                    Sum.casesOn (motive := fun _ => Prop) op
                      (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + (p.1 - cellAtt idx v' x' j 4))
                      (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + (p.1 - cellAtt idx v' x' j 4))))))) ∧
        (∀ (K : Type) [Field K] (ι : k →+* K)
          (extDeg : Fin H → (Fin μ → Bool) → ℕ)
          (_hext : ∀ v x, isFrozen v = false → extDeg v x = 0)
          (table : ∀ (v : Fin H) (x : Fin μ → Bool),
            (Fin (extDeg v x) → Bool) →
            ((e : Fin E) → src e = v → Fin (width e x) → Bool) →
            ((e : Fin E) → dst e = v → Fin (width e (xorVec x (shift e))) → Bool) → K)
          (idx : Fin numH) (ext : ∀ v x, Fin (extDeg v x) → Bool),
          (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (width e x) → Bool,
            ∏ v : Fin H, ∏ x : Fin μ → Bool,
              table v x (ext v x)
                (fun e _ bit => assign e x bit)
                (fun e _ bit => assign e (xorVec x (shift e)) bit)) =
          ∑ assign' : (e' : Fin (E_out idx)) → (x' : Fin μ_out → Bool) →
              Fin (width_out idx e' x') → Bool,
            ∏ v' : Fin (c_H_res * r * H), ∏ x' : Fin μ_out → Bool,
              if isFrozen_out v' then
                ∏ vx ∈ (Finset.univ.filter (fun vx : FrozenOcc =>
                    frozenPos_out idx vx = (v', x'))).attach,
                  table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
                    (fun e he bit =>
                      Sum.casesOn (motive := fun _ => Bool) (tetherOut idx v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                        (fun p => assign' p.1 x' p.2.2)
                        (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2))
                    (fun e he bit =>
                      Sum.casesOn (motive := fun _ => Bool) (tetherIn idx v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                        (fun p => assign' p.1 x' p.2.2)
                        (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2))
              else
                ∑ intA : (ib : Fin (cellNumIntBundles idx v' x')) →
                    Fin (cellIntBundleWidth idx v' x' ib) → Bool,
                  (∏ q : Fin (cellNumIn idx v' x'),
                    let vx := cellInList idx v' x' q
                    table vx.1 vx.2 (fun _ => false)
                      (fun e he bit =>
                        Sum.casesOn (motive := fun _ => Bool) (inPortWireOut idx v' x' q e he bit)
                          (fun p => intA p.1 p.2)
                          (fun op => Sum.casesOn (motive := fun _ => Bool) op
                            (fun p => assign' p.1 x' p.2.2)
                            (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2)))
                      (fun e he bit =>
                        Sum.casesOn (motive := fun _ => Bool) (inPortWireIn idx v' x' q e he bit)
                          (fun p => intA p.1 p.2)
                          (fun op => Sum.casesOn (motive := fun _ => Bool) op
                            (fun p => assign' p.1 x' p.2.2)
                            (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2)))) *
                  (∏ a : Fin (cellNumAux idx v' x'),
                    ι (auxTab (cellAuxType idx v' x' a) fun p =>
                      Sum.casesOn (motive := fun _ => Bool) (auxPortWire idx v' x' a p)
                        (fun q => intA q.1 q.2)
                        (fun op => Sum.casesOn (motive := fun _ => Bool) op
                          (fun q => assign' q.1 x' q.2.2)
                          (fun q => assign' q.1 (xorVec x' (shift_out idx q.1)) q.2.2))))) ∧
        (∀ idx : Fin numH,
          (X_out idx : ℝ) ≤
            (44 * C_rot * (yOf Δ : ℝ) ^ ζ + 88 * ((hRowOf a Δ + 2 : ℕ) : ℝ) + 1) * (M_real + σ) +
            (WDetOf Δ : ℝ) * ((badLoadNat_out idx : ℝ) / (S_scale : ℝ))) ∧
        ((∑ idx : Fin numH, (X_out idx : ℝ)) / (numH : ℝ) ≤
          200 * (1 + C_rot * (yOf Δ : ℝ) ^ ζ + (hRowOf a Δ : ℝ)) * (M_real + σ)) := by
  subst hθ_eq; subst hbad_eq
  rcases hP1 with ⟨hnumH1, hnumHle, hy1', hYK1, hw01', hYF, hYwF, hfExp1, hfExpϱ, hL_bd, hCout_bd, hLogD, hθ_lt, hθ_xor, hθ_bij⟩
  rcases hP2 with ⟨heV_bd, heV_sm, hBaseCnt⟩
  rcases hP4 with ⟨hq_pos, hcont_sum, hcont_disj⟩
  rcases hP6 with ⟨hOutTerm_eq, _, _⟩
  let D_full_out : ℕ := D_full * K_rc (64 * Nat.clog 2 (4 * D_full)) * (YOf Δ + 1) + 3
  have hshift_lt : ∀ idx v (x : Fin μ → Bool), θVal idx (bitsToNat x) >>> eV v < 2 ^ (μ - eV v) := fun idx v x => by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' (le_trans (heV_bd v).2 hϱμ)]
    exact hθ_lt idx ⟨bitsToNat x, bitsToNat_lt x⟩
  let unitRankFn (idx : Fin numH) (e : Fin E) (xSrc : Fin μ → Bool) (chunk : ℕ) : ℕ :=
    let eMin := min (eV (src e)) (eV (dst e))
    let bSrc := θVal idx (bitsToNat xSrc)
    let c := bSrc >>> eMin
    let off := bSrc % 2 ^ eMin
    (∑ x' ∈ Finset.univ.filter (fun x' : Fin (2 ^ μ) =>
        θVal idx x'.1 >>> eMin = c ∧ θVal idx x'.1 % 2 ^ eMin < off),
      (width e (natToBits x'.1) / u)) + chunk
  let unitOutTermFn (idx : Fin numH) (v : Fin H) (x : Fin μ → Bool) (aIdx : Fin Δ) (chunk : ℕ) : Fin (YOf Δ) :=
    Option.elim (actInc v aIdx) ⟨0, Nat.two_pow_pos (yOf Δ)⟩ fun pr =>
      let e := pr.1; let isDst := pr.2
      let xSrc := if isDst then xorVec x (shift e) else x
      let d := eV v - min (eV (src e)) (eV (dst e))
      let subC := (θVal idx (bitsToNat x) >>> min (eV (src e)) (eV (dst e))) % 2 ^ d
      let rk := unitRankFn idx e xSrc chunk
      let t := rk / ((8 * FOf a Δ * B) / (YOf Δ * u) + 1)
      ⟨min (YOf Δ - 1) (contactOff v aIdx subC + t),
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos (yOf Δ)) Nat.zero_lt_one)⟩
  let ctx (idx : Fin numH) : ResetCtx k := {
    ζ := ζ, a := a, C_rot := C_rot, ha := ha, hC_rot := hC_rot, Δ := Δ, hΔ := hΔ
    ℛ := ℛ, hℛ_triv := hTriv, hℛ_eval := hEval, hℛ_size := hSize, hℛ_pos := hPos
    hℛ_touch := hTouch, hℛ_perm := hPerm
    H := H, E := E, μ := μ, ϱ := ϱ, D_full := D_full, B := B, u := u, S_scale := S_scale, σ := σ
    hϱ1 := hϱ1, hϱμ := hϱμ, hΔD := hΔD, hu1 := hu1, huB := huB, hS1 := hS1, hc_res := hc_res, hσ := hσ
    isFrozen := isFrozen, src := src, dst := dst, shift := shift, width := width
    loadNat := loadNat, actInc := actInc, tethInc := tethInc
    hNoFF := hNoFF, hActInc := hActInc, hActInj := hActInj, hTethInc := hTethInc, hTethInj := hTethInj
    hDiv := hDiv, hLoadCap := hLoadCap, hActLoad := hActLoad
    θ := θVal idx
    eV := eV
    jUnm := jUnm idx
    qOfEdge := qOfEdge
    isBad := fun v p => if h : p < 2 ^ (μ - eV v) then isBad_5 idx v ⟨p, h⟩ else true
    contactOff := contactOff
    termOf := fun v x => termOf_x idx v ⟨bitsToNat x, bitsToNat_lt x⟩
    unitRank := unitRankFn idx
    unitOutTerm := unitOutTermFn idx
    unitsAToJ := fun v p a' j' =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
          (!isFrozen v && decide ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e (natToBits x.1)) +
            (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec (natToBits x.1) (shift e))) = 0)) = false ∧
          θVal idx x.1 >>> eV v = p ∧ termOf_x idx v ⟨bitsToNat (natToBits x.1), bitsToNat_lt _⟩ = a'),
        ∑ aIdx : Fin Δ,
          Option.elim (actInc v aIdx) 0 fun pr =>
            (Finset.univ.filter fun ch : Fin ((if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1))
                else width pr.1 (natToBits x.1)) / u) =>
              unitOutTermFn idx v (natToBits x.1) aIdx ch.1 = j').card
    bvnPerm := fun v p l => if h : p < 2 ^ (μ - eV v) then bvnPerm idx v ⟨p, h⟩ l else id
    badLoadNat := badLoadNat idx
    hy1 := hy1', hYK1 := hYK1, hw01 := hw01', hYF := hYF, hYwF := hYwF
    hfExp1 := hfExp1, hfExpϱ := hfExpϱ, hL_bound := hL_bd, hCout_bound := hCout_bd
    hθ_lt := hθ_lt idx, hθ_xor := hθ_xor idx, hθ_bij := hθ_bij idx
    heV_bounds := heV_bd, heV_smooth := heV_sm, hBaseCount := hBaseCnt
    hjUnm_bounds := fun v x => ⟨(hP3a idx v x).1, (hP3a idx v x).2.1, (hP3a idx v x).2.2.2⟩
    hjUnm_good := fun v x hb => by
      have hlt := hshift_lt idx v x
      rw [dif_pos hlt] at hb
      exact hP3b idx v x ((hisBad_3 idx v x hlt).trans hb)
    hjUnm_smooth := hP3c idx
    hq_pos := hq_pos, hcontact_sum := hcont_sum
    hcontactOff_def := hcontactOff_def
    hcontact_disj := hcont_disj
    hGoodInLoad := fun v p a' hf hb => by
      rw [dif_pos p.2] at hb
      have h := hP5 idx v p a' hf hb
      refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx : (⟨bitsToNat (natToBits (n := μ) x.1), bitsToNat_lt _⟩ : Fin (2 ^ μ)) = x :=
        Fin.ext (bitsToNat_natToBits x.2)
      rw [hx]
    hOutTerm_eq := fun v x aIdx pr ch hf hb hact hch => by
      have hlt := hshift_lt idx v x
      rw [dif_pos hlt] at hb
      exact hOutTerm_eq idx v x aIdx pr ch hf ((hisBad_6a idx v x hlt).trans hb) hact hch
    hUnitsAToJ_def := fun _ _ _ _ => rfl
    hBvnBij := fun v p hf hb l => by
      rw [dif_pos p.2] at hb
      rw [dif_pos p.2]
      exact (hP7 idx v p hf ((hisBad_7 idx v p).trans hb)).2.2.1 l
    hBvnCap := fun v p hf hb a' j' => by
      rw [dif_pos p.2] at hb
      have hcap := (hP7 idx v p hf ((hisBad_7 idx v p).trans hb)).2.2.2 a' j'
      have hEq1 : (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) =>
            (!isFrozen v && decide ((∑ e ∈ Finset.univ.filter (fun e => src e = v), width e (natToBits x.1)) +
              (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec (natToBits x.1) (shift e))) = 0)) = false ∧
            θVal idx x.1 >>> eV v = p.1 ∧ termOf_x idx v ⟨bitsToNat (natToBits x.1), bitsToNat_lt _⟩ = a'),
          ∑ aIdx : Fin Δ,
            Option.elim (actInc v aIdx) 0 fun pr =>
              (Finset.univ.filter fun ch : Fin ((if pr.2 then width pr.1 (xorVec (natToBits x.1) (shift pr.1))
                  else width pr.1 (natToBits x.1)) / u) =>
                unitOutTermFn idx v (natToBits x.1) aIdx ch.1 = j').card) = unitsAToJ_7 idx v p a' j' := by
        rw [hUnitsAToJ_7_def idx v p a' j']
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx : (⟨bitsToNat (natToBits (n := μ) x.1), bitsToNat_lt _⟩ : Fin (2 ^ μ)) = x :=
          Fin.ext (bitsToNat_natToBits x.2)
        rw [hx]
      have hEq2 : (Finset.univ.filter fun l => (if h : p.1 < 2 ^ (μ - eV v) then bvnPerm idx v ⟨p.1, h⟩ l else id) a' = j') =
          (Finset.univ.filter fun l => bvnPerm idx v p l a' = j') := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos p.2]
      rw [hEq1, hEq2]; exact hcap
    hBadLoad_def := (hBadLoad_def idx).trans <|
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => by
        rw [dif_pos p.2]
        refine if_congr Iff.rfl (Finset.sum_congr ?_ fun _ _ => rfl) rfl
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_sub_self (heV_bd v).2]
  }
  refine ⟨D_full_out,
    fun idx => (ctx idx).E_out,
    fun idx => (ctx idx).src_out,
    fun idx => (ctx idx).dst_out,
    fun idx => (ctx idx).shift_out,
    fun idx => (ctx idx).width_out,
    fun idx => (ctx idx).frozenPos_out,
    fun idx => (ctx idx).cellOfIn,
    fun idx => (ctx idx).cellNumIn,
    fun idx => (ctx idx).cellInList,
    fun idx => (ctx idx).cellNumAux,
    fun idx => (ctx idx).cellAuxType,
    fun idx => (ctx idx).cellNumIntBundles,
    fun idx => (ctx idx).cellIntBundleWidth,
    fun idx => (ctx idx).numAtomOuter,
    fun idx ao => (ctx idx).atomWWidth ((ctx idx).atomEquiv.symm ao),
    fun idx ao => (ctx idx).atomWSrc ((ctx idx).atomEquiv.symm ao),
    fun idx ao => (ctx idx).atomWDst ((ctx idx).atomEquiv.symm ao),
    fun idx ao => (ctx idx).hostEquiv ((ctx idx).atomWHost ((ctx idx).atomEquiv.symm ao)),
    fun idx ao => (ctx idx).atomWOff ((ctx idx).atomEquiv.symm ao),
    fun idx => (ctx idx).cellNumAtt,
    fun idx => (ctx idx).cellAtt,
    fun idx => (ctx idx).inPortWireOut,
    fun idx => (ctx idx).inPortWireIn,
    fun idx => (ctx idx).auxPortWire,
    fun idx => (ctx idx).tetherOut,
    fun idx => (ctx idx).tetherIn,
    fun idx => (ctx idx).tetherOutSlice,
    fun idx => (ctx idx).tetherInSlice,
    hnumH1, by simpa [sq] using hnumHle, hLogD, ?_, ?_, ?_, ?_⟩
  · intro idx
    refine ⟨(ctx idx).host_no_ff,
      fun v' _ => (ctx idx).host_act_deg_le_three v',
      (ctx idx).host_full_deg_le,
      (ctx idx).host_adj1,
      (ctx idx).width_out_dvd_u,
      fun h0u => ⟨(ctx idx).width_out_zero_or_ge_u h0u, (ctx idx).numAtomOuter_le h0u⟩,
      (ctx idx).atom_consistent,
      (ctx idx).width_out_eq_sum_atom,
      (ctx idx).outer_atom_fanout_le_two,
      fun vx => ⟨(ctx idx).originPos_encPos _ _, rfl⟩,
      fun v' x' hf => ⟨(ctx idx).frozen_load_le v' x' hf, (ctx idx).frozen_width_le v' x' hf⟩,
      (ctx idx).tetherOut_slice_spec,
      (ctx idx).tetherIn_slice_spec,
      (ctx idx).active_partition,
      fun v' x' hf => ?_⟩
    have hAI := (ctx idx).active_cell_aux_int_bounds v' x'
    have hcb : 132 * FOf a Δ ≤ 200 * FOf a Δ * (1 + ℛ.size) :=
      calc 132 * FOf a Δ ≤ 200 * FOf a Δ := Nat.mul_le_mul_right _ (by omega)
        _ = 200 * FOf a Δ * 1 := (Nat.mul_one _).symm
        _ ≤ 200 * FOf a Δ * (1 + ℛ.size) := Nat.mul_le_mul_left _ (Nat.le_add_right 1 _)
    refine ⟨(ctx idx).active_width_le v' x' hf,
      (ctx idx).active_cell_load_le v' x',
      le_trans hAI.2.1 (Nat.mul_le_mul_right B (le_trans (Nat.mul_le_mul_right _ (by omega)) hcb)),
      le_trans hAI.2.2.2.2 (Nat.mul_le_mul_right B (le_trans (Nat.mul_le_mul_right _ (by omega)) hcb)),
      le_trans hAI.1 (Nat.mul_le_mul_right (B / u) (le_trans (Nat.mul_le_mul_right _ (by omega)) hcb)),
      le_trans hAI.2.2.2.1 (Nat.mul_le_mul_right (B / u) hcb),
      fun h0u => ⟨le_trans ((ctx idx).cellNumIn_le_of_0u h0u v' x')
          (Nat.mul_le_mul_right (B / u) (le_trans (Nat.mul_le_mul_right _ (by omega)) hcb)),
        (ctx idx).cellNumAtt_le_of_0u h0u v' x'⟩,
      (ctx idx).active_cell_member_props v' x',
      (ctx idx).int_bundle_fanout_le_two v' x',
      (ctx idx).att_field_bounds v' x',
      fun q e he bit => (ctx idx).att_sound_dir v' x' q e false he bit,
      fun q e he bit => (ctx idx).att_sound_dir v' x' q e true he bit,
      (ctx idx).att_sound_aux v' x',
      fun j q e he bit h0 h1 h2 h3 h4 => (ctx idx).att_uniq_dir v' x' j q e false he bit h0 h1 h2 h3 h4,
      fun j q e he bit h0 h1 h2 h3 h4 => (ctx idx).att_uniq_dir v' x' j q e true he bit h0 h1 h2 h3 h4,
      (ctx idx).att_uniq_aux v' x'⟩
  · intro K _ ι extDeg hext table idx ext
    exact (ctx idx).exact_value_preservation K ι extDeg hext table ext
  · intro idx
    exact (ctx idx).X_out_le_det
  · have hnumH_pos : (0 : ℝ) < (numH : ℝ) := by exact_mod_cast hnumH1
    have hsum_le : (∑ idx : Fin numH, ((ctx idx).X_out : ℝ)) ≤
        (numH : ℝ) * ((44 * C_rot * (yOf Δ : ℝ) ^ ζ +
            88 * ((hRowOf a Δ + 2 : ℕ) : ℝ) + 1) *
          (((∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)) + σ)) +
        (WDetOf Δ : ℝ) *
          (∑ idx : Fin numH, ((badLoadNat idx : ℝ) / (S_scale : ℝ))) := by
      calc (∑ idx : Fin numH, ((ctx idx).X_out : ℝ))
          ≤ ∑ idx : Fin numH,
              ((44 * C_rot * (yOf Δ : ℝ) ^ ζ +
                  88 * ((hRowOf a Δ + 2 : ℕ) : ℝ) + 1) *
                (((∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)) + σ) +
               (WDetOf Δ : ℝ) * (((badLoadNat idx : ℝ) / (S_scale : ℝ)))) :=
            Finset.sum_le_sum fun idx _ => (ctx idx).X_out_le_det
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
    have hdiv_le : (∑ idx : Fin numH, ((ctx idx).X_out : ℝ)) / (numH : ℝ) ≤
        (44 * C_rot * (yOf Δ : ℝ) ^ ζ +
            88 * ((hRowOf a Δ + 2 : ℕ) : ℝ) + 1) *
          (((∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)) + σ) +
        (WDetOf Δ : ℝ) *
          ((∑ idx : Fin numH, (badLoadNat idx : ℝ) / (S_scale : ℝ)) / (numH : ℝ)) := by
      calc (∑ idx : Fin numH, ((ctx idx).X_out : ℝ)) / (numH : ℝ)
          ≤ _ / (numH : ℝ) := div_le_div_of_nonneg_right hsum_le (le_of_lt hnumH_pos)
        _ = _ := by
            rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hnumH_pos), mul_div_assoc]
    have hMσ0 : 0 ≤ ((∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)) + σ :=
      add_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hσ)
    have hCy0 : 0 ≤ C_rot * (yOf Δ : ℝ) ^ ζ :=
      mul_nonneg (le_of_lt hC_rot) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hhr0 : (0 : ℝ) ≤ (hRowOf a Δ : ℝ) := Nat.cast_nonneg _
    have hcoeff : (44 * C_rot * (yOf Δ : ℝ) ^ ζ +
          88 * ((hRowOf a Δ + 2 : ℕ) : ℝ) + 2) ≤
        200 * (1 + C_rot * (yOf Δ : ℝ) ^ ζ + (hRowOf a Δ : ℝ)) := by
      push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hMσ0
    change (∑ idx : Fin numH, ((ctx idx).X_out : ℝ)) / (numH : ℝ) ≤ _
    linarith [hP8]

end SimpleOmega94.HalvingReset

/-! ## Section 7: Top-Level Solution -/

open SimpleOmega94 in
theorem solution
    (k : Type) [Field k]
    (ζ : ℝ) (a : ℕ) (C_rot : ℝ)
    (_hζ : 0 < ζ) (ha : 2 ≤ a) (hC_rot : 0 < C_rot)
    (hRotor : ∀ y w₀ : ℕ, 1 ≤ y → y ^ a ≤ w₀ →
      ∃ ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)),
        ℛ.isTrivalent ∧
        ℛ.eval = tagFun k y w₀ ∧
        (ℛ.size : ℝ) ≤ C_rot * (2 ^ y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ ∧
        ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
          (π : Equiv.Perm (Fin (2 ^ y)))
          (inPay outPay : Fin (2 ^ y) → Fin w₀ → Fin u → Bool),
          (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
            ∏ v : Fin ℛ.numVerts,
              ι (tensorPowFun u (ℛ.table v) fun p =>
                let pr := finProdFinEquiv.symm p
                Sum.casesOn (motive := fun _ => Bool) (ℛ.wire v pr.2)
                  (fun ie => intA ie pr.1)
                  (fun extBit =>
                    let ep := finProdFinEquiv.symm extBit
                    let aIdx : Fin (2 ^ y) := ep.1
                    if h1 : ep.2.1 < y then Nat.testBit (π aIdx).1 ep.2.1
                    else if h2 : ep.2.1 < y + w₀ then
                      inPay aIdx ⟨ep.2.1 - y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ pr.1
                    else
                      outPay aIdx ⟨ep.2.1 - (y + w₀),
                        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
                          (Nat.lt_of_lt_of_eq ep.2.2
                            ((congrArg (y + ·) (Nat.two_mul w₀)).trans
                              (Nat.add_assoc y w₀ w₀).symm))⟩ pr.1))) =
            if ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀) (q : Fin u),
                outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0) :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natToBits {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) fun n ih acc =>
        ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)
    let polyMulBits (a b : ℕ) : ℕ :=
      polyMulLoop a b (Nat.log 2 a + 1) 0
    let polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) fun step ih a =>
        let db := Nat.log 2 b
        ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)
    let polyRemBits (a b : ℕ) : ℕ :=
      if b = 0 then a else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a
    let polyMulModBits (P a b : ℕ) : ℕ :=
      polyRemBits (polyMulBits a b) P
    let isIrredPolyBits (d P : ℕ) : Bool :=
      decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
        (List.range (2 ^ (d / 2 + 1))).all
          (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))
    let irredPoly (d : ℕ) : ℕ :=
      Option.elim ((List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)))
        0 (fun c => 2 ^ d + c)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let polyMulTransBits (d P c z : ℕ) : ℕ :=
      ∑ k ∈ Finset.range d,
        if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0
    let polyPowModBits (P α : ℕ) : ℕ → ℕ :=
      Nat.rec 1 fun _ ih => polyMulModBits P ih α
    let mixTheta (μ ρ' P L v α x : ℕ) : ℕ :=
      let x0 := x % 2 ^ ρ'
      let y0 := polyMulTransBits ρ' P v x0
      let yHi :=
        (List.range (L - 1)).foldl
          (fun acc m' =>
            let m := m' + 1
            let shift := m * ρ'
            let mask := polyMulTransBits ρ' P (polyPowModBits P α m) x0
            acc ^^^ (mask <<< shift)) ((x >>> ρ') <<< ρ')
      (yHi ^^^ y0) % 2 ^ μ
    let explMixRhoPrime (μ ϱ : ℕ) : ℕ :=
      min μ (Nat.clog 2 (2 * μ * 2 ^ ϱ))
    let explMixL (μ ϱ : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      (μ + ρ' - 1) / ρ'
    let explMixNumH (μ ϱ : ℕ) : ℕ :=
      let Q := 2 ^ explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      (Q - 1) * (if L = 1 then 1 else Q)
    let mixThetaIdx (μ ϱ idx x : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      let Q := 2 ^ ρ'
      let P := irredPoly ρ'
      let A := if L = 1 then 1 else Q
      let v := idx / A + 1
      let α := idx % A
      mixTheta μ ρ' P L v α x
    let K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let const0Tab (u : ℕ) : (Fin u → Bool) → k := fun x =>
      if ∀ i : Fin u, x i = false then 1 else 0
    let const1Tab (u : ℕ) : (Fin u → Bool) → k := fun x =>
      if ∀ i : Fin u, x i = true then 1 else 0
    let idWireTab (u : ℕ) : (Fin (2 * u) → Bool) → k := fun x =>
      if ∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_two))⟩ =
        x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩
      then 1 else 0
    ∀ Δ : ℕ, 1 ≤ Δ →
      let s_c : ℕ := 64 * Nat.clog 2 (2 * Δ)
      let K_1 : ℕ := Δ * 2 ^ (s_c / 2)
      let y : ℕ := Nat.clog 2 (16 * K_1 + 2)
      let Y : ℕ := 2 ^ y
      let w₀ : ℕ := y ^ a
      let h_row : ℕ := max 1 (Nat.clog 2 w₀)
      let h_rc : ℕ := max 1 (Nat.clog 2 (K_rc s_c))
      let h_bad : ℕ := max 1 (Nat.clog 2 (Δ * K_rc s_c))
      let W_det : ℕ := 2 * h_bad + y + h_rc + 4
      let m_f : ℕ := Nat.clog 2 (2 * Y ^ 2 * w₀ + 18 * W_det * K_1 ^ 2 + 1104 * W_det + 1)
      let fExp : ℕ := 8 * m_f
      let F : ℕ := 2 ^ fExp
      let c_res : ℕ := F
      ∃ ℛ : TensorNet k (Y * (y + 2 * w₀)),
        ℛ.isTrivalent ∧
        ℛ.eval = tagFun k y w₀ ∧
        (ℛ.size : ℝ) ≤ C_rot * (Y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ ∧
        1 ≤ ℛ.numVerts ∧
        let c_H_res : ℕ :=
          2 + 1 + 2 * Y + ℛ.numVerts + 2 * Y * (2 ^ (h_row + 1) - 1) +
            Y * (2 ^ (y + 1) - 1) + Y * (2 ^ (h_rc + 1) - 1) + 2 * (2 ^ (h_bad + 1) - 1)
        let c_B_res : ℕ := 200 * F * (1 + ℛ.size)
        let numAuxTypes : ℕ := 3 + ℛ.numVerts
        let auxArity (u : ℕ) (t : Fin numAuxTypes) : ℕ :=
          if h3 : t.1 < 3 then (if t.1 = 2 then 2 * u else u)
          else ℛ.deg ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩ * u
        let auxTab (u : ℕ) (t : Fin numAuxTypes) : (Fin (auxArity u t) → Bool) → k :=
          if h3 : t.1 < 3 then
            if h2 : t.1 = 2 then
              fun x => idWireTab u (fun p => x (p.cast
                (((dif_pos h3 : auxArity u t = (if t.1 = 2 then 2 * u else u)).trans (if_pos h2)).symm)))
            else if t.1 = 1 then
              fun x => const1Tab u (fun p => x (p.cast
                (((dif_pos h3 : auxArity u t = (if t.1 = 2 then 2 * u else u)).trans (if_neg h2)).symm)))
            else
              fun x => const0Tab u (fun p => x (p.cast
                (((dif_pos h3 : auxArity u t = (if t.1 = 2 then 2 * u else u)).trans (if_neg h2)).symm)))
          else
            fun x =>
              let rv : Fin ℛ.numVerts := ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩
              ∏ q : Fin u, ℛ.table rv (fun p : Fin (ℛ.deg rv) =>
                x (Fin.cast (dif_neg h3 : auxArity u t = ℛ.deg rv * u).symm
                  ⟨p.1 * u + q.1,
                    Nat.lt_of_lt_of_le
                      (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * u)) (Nat.succ_mul p.1 u).symm)
                      (Nat.mul_le_mul_right u p.2)⟩))
        (∀ (u : ℕ), 1 ≤ u → ∀ (t : Fin numAuxTypes),
          auxArity u t ≤ 3 * u ∧ netVol k (auxTab u t) ≤ 4 * u) ∧
        ∀ (H E μ ϱ D_full B u S_scale : ℕ) (σ : ℝ),
          1 ≤ ϱ → ϱ ≤ μ → Δ ≤ D_full → 1 ≤ u → u ≤ B →
          1 ≤ S_scale → c_res ≤ 2 ^ ϱ →
          ((c_res * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
          ∀ (isFrozen : Fin H → Bool)
            (src dst : Fin E → Fin H)
            (shift : Fin E → (Fin μ → Bool))
            (width : Fin E → (Fin μ → Bool) → ℕ)
            (loadNat : Fin H → (Fin μ → Bool) → ℕ)
            (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
            (tethInc : Fin H → Fin D_full → Option (Fin E × Bool)),
            let r : ℕ := 2 ^ ϱ
            let μ_out : ℕ := μ - ϱ
            let numH : ℕ := explMixNumH μ ϱ
            let s_teth : ℕ := 64 * Nat.clog 2 (4 * D_full)
            let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
            let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
            let stepOf : Fin E → ℕ := fun e => if isTether e then s_teth else s_c
            let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
              ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
            let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
              ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
            let M_real : ℝ :=
              (∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
            let θVal (idx : Fin numH) (x : ℕ) : ℕ := mixThetaIdx μ ϱ idx.1 x
            let baseExpInitNat (v : Fin H) : ℕ :=
              let sumL := ∑ x : Fin (2 ^ μ), loadNat v (natToBits x.1)
              ((List.range (ϱ + 1)).reverse.find? fun e =>
                decide (fExp ≤ e ∧ 2 ^ e * sumL ≤ F * S_scale * B * 2 ^ μ)).getD fExp
            let baseExpStepNat (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
              let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
                (fun e => eCur (dst e) + stepOf e / 2)
              (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
                (fun e => eCur (src e) + stepOf e / 2)
            let eV : Fin H → ℕ := Nat.iterate baseExpStepNat (ϱ + 1) baseExpInitNat
            let jV (v : Fin H) : ℕ := ϱ - eV v
            let subLoadNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : ℕ :=
              ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (ϱ - j) = p),
                loadNat v (natToBits x.1)
            let baseMarkTableNat (idx : Fin numH) : ℕ → ℕ → Fin H → ℕ → Bool :=
              Nat.rec
                (fun _ v p => decide (subLoadNat idx v ϱ p > 2 * F * S_scale * B))
                (fun rem prev r' v p =>
                  if r' ≤ rem then prev r' v p
                  else
                    let j := ϱ - (rem + 1)
                    decide (subLoadNat idx v j p > 2 * F * S_scale * B) ||
                    prev rem v (2 * p) || prev rem v (2 * p + 1) ||
                    (List.finRange E).any fun e =>
                      let s := stepOf e
                      if 1 ≤ s ∧ s ≤ rem + 1 then
                        let τs := θVal idx (bitsToNat (shift e)) >>> (ϱ - (j + s))
                        (List.range (2 ^ s)).any fun q =>
                          let p' := ((p <<< s) ^^^ q) ^^^ τs
                          (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                          (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                      else false)
            let baseMarkNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : Bool :=
              baseMarkTableNat idx ϱ (ϱ - j) v p
            let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
            let sumWEdge (e : Fin E) : ℕ :=
              ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
            let numCap (e : Fin E) : ℕ :=
              sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
            let denCap (e : Fin E) : ℕ :=
              2 ^ (μ - eMinEdge e) * K_1
            let contactLoadNat (idx : Fin numH) (e : Fin E) (c : ℕ) : ℕ :=
              ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eMinEdge e = c),
                if isActEdge e then width e (natToBits x.1) else 0
            let contactOverNat (idx : Fin numH) (e : Fin E) (c : ℕ) : Bool :=
              decide (contactLoadNat idx e c * denCap e > numCap e)
            let isBadNat (idx : Fin numH) (v : Fin H) (p : ℕ) : Bool :=
              baseMarkNat idx v (jV v) p ||
              (!isFrozen v &&
                (List.finRange Δ).any fun aIdx =>
                  Option.elim (actInc v aIdx) false fun pr =>
                    let e := pr.1; let isDst := pr.2
                    let d := eV v - eMinEdge e
                    let τc := θVal idx (bitsToNat (shift e)) >>> eMinEdge e
                    (List.range (2 ^ d)).any fun subC =>
                      let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
                      contactOverNat idx e c)
            let badLoadNat (idx : Fin numH) : ℕ :=
              ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
                if isBadNat idx v p.1 then subLoadNat idx v (jV v) p.1 else 0
            let originPos (v' : Fin (c_H_res * r * H)) : Fin H :=
              ⟨v'.1 / (c_H_res * r), Nat.div_lt_of_lt_mul v'.2⟩
            let isFrozen_out (v' : Fin (c_H_res * r * H)) : Bool := isFrozen (originPos v')
            let adj1 (u v : Fin H) : Prop :=
              u = v ∨ ∃ e : Fin E, (src e = u ∧ dst e = v) ∨ (dst e = u ∧ src e = v)
            let FrozenOcc := { vx : Fin H × (Fin μ → Bool) // isFrozen vx.1 = true }
            (∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)) →
            (∀ v : Fin H, isFrozen v = false →
              ∀ (e : Fin E) (isDst : Bool),
                (isActEdge e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                  ∃ idx : Fin Δ, actInc v idx = some (e, isDst)) →
            (∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂) →
            (∀ v : Fin H,
              ∀ (e : Fin E) (isDst : Bool),
                (isTether e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                  ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)) →
            (∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂) →
            (∀ e x, isActEdge e = true → u ∣ width e x) →
            (∀ v x, loadNat v x ≤ S_scale * B) →
            (∀ v x, isFrozen v = false →
              S_scale * (outWidth v x + inWidth v x) ≤ loadNat v x) →
            ∃ (D_full_out : ℕ)
              (E_out : Fin numH → ℕ)
              (src_out dst_out : ∀ (idx : Fin numH), Fin (E_out idx) → Fin (c_H_res * r * H))
              (shift_out : ∀ (idx : Fin numH), Fin (E_out idx) → (Fin μ_out → Bool))
              (width_out : ∀ (idx : Fin numH), Fin (E_out idx) → (Fin μ_out → Bool) → ℕ)
              (frozenPos_out : Fin numH → FrozenOcc → Fin (c_H_res * r * H) × (Fin μ_out → Bool))
              (cellOfIn : Fin numH → Fin H → (Fin μ → Bool) → Fin (c_H_res * r * H) × (Fin μ_out → Bool))
              (cellNumIn : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellInList : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumIn idx v' x') → Fin H × (Fin μ → Bool))
              (cellNumAux : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellAuxType : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAux idx v' x') → Fin numAuxTypes)
              (cellNumIntBundles : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellIntBundleWidth : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumIntBundles idx v' x') → ℕ)
              (numAtomOuter : Fin numH → ℕ)
              (atomWidth : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → ℕ)
              (atomSrc atomDst : ∀ (idx : Fin numH), Fin (numAtomOuter idx) →
                Fin (c_H_res * r * H) × (Fin μ_out → Bool))
              (atomHostEdge : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → Fin (E_out idx))
              (atomEdgeOff : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → ℕ)
              (cellNumAtt : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellAtt : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAtt idx v' x') → Fin 7 → ℕ),
              let isActEdge_out (idx : Fin numH) (e' : Fin (E_out idx)) : Bool :=
                !isFrozen_out (src_out idx e') && !isFrozen_out (dst_out idx e')
              let outWidth_out (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => src_out idx e' = v'), width_out idx e' x'
              let inWidth_out (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => dst_out idx e' = v'),
                  width_out idx e' (xorVec x' (shift_out idx e'))
              let X_out (idx : Fin numH) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => isActEdge_out idx e' = true),
                  ∑ x' : Fin μ_out → Bool, width_out idx e' x'
              let OutPort (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) :=
                (Σ' (e' : Fin (E_out idx)) (_ : src_out idx e' = v'),
                  Fin (width_out idx e' x')) ⊕
                (Σ' (e' : Fin (E_out idx)) (_ : dst_out idx e' = v'),
                  Fin (width_out idx e' (xorVec x' (shift_out idx e'))))
              ∃ (inPortWireOut : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (q : Fin (cellNumIn idx v' x')) (e : Fin E),
                  src e = (cellInList idx v' x' q).1 →
                  Fin (width e (cellInList idx v' x' q).2) →
                  (Σ ib : Fin (cellNumIntBundles idx v' x'),
                    Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
                (inPortWireIn : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (q : Fin (cellNumIn idx v' x')) (e : Fin E),
                  dst e = (cellInList idx v' x' q).1 →
                  Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e))) →
                  (Σ ib : Fin (cellNumIntBundles idx v' x'),
                    Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
                (auxPortWire : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (a : Fin (cellNumAux idx v' x')),
                  Fin (auxArity u (cellAuxType idx v' x' a)) →
                  (Σ ib : Fin (cellNumIntBundles idx v' x'),
                    Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
                (tetherOut : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (vx : FrozenOcc), frozenPos_out idx vx = (v', x') →
                  (e : Fin E) → src e = vx.1.1 → Fin (width e vx.1.2) →
                  OutPort idx v' x')
                (tetherIn : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (vx : FrozenOcc), frozenPos_out idx vx = (v', x') →
                  (e : Fin E) → dst e = vx.1.1 → Fin (width e (xorVec vx.1.2 (shift e))) →
                  OutPort idx v' x')
                (tetherOutSlice : ∀ (idx : Fin numH) (vx : FrozenOcc) (e : Fin E),
                  src e = vx.1.1 → Fin (E_out idx) × ℕ)
                (tetherInSlice : ∀ (idx : Fin numH) (vx : FrozenOcc) (e : Fin E),
                  dst e = vx.1.1 → Fin (E_out idx) × ℕ),
                1 ≤ numH ∧ numH ≤ 16 * (μ * μ) * (r * r) ∧
                Nat.log 2 (2 * D_full_out) ≤ 270 * Nat.log 2 (2 * D_full) ∧
                (∀ (idx : Fin numH),
                  (∀ (e' : Fin (E_out idx)), ¬(isFrozen_out (src_out idx e') = true ∧ isFrozen_out (dst_out idx e') = true)) ∧
                  (∀ (v' : Fin (c_H_res * r * H)), isFrozen_out v' = false →
                    (Finset.univ.filter (fun e' => isActEdge_out idx e' = true ∧ src_out idx e' = v')).card +
                    (Finset.univ.filter (fun e' => isActEdge_out idx e' = true ∧ dst_out idx e' = v')).card ≤ 3) ∧
                  (∀ (v' : Fin (c_H_res * r * H)),
                    (Finset.univ.filter (fun e' => src_out idx e' = v')).card +
                    (Finset.univ.filter (fun e' => dst_out idx e' = v')).card ≤ D_full_out) ∧
                  (∀ (e' : Fin (E_out idx)), adj1 (originPos (src_out idx e')) (originPos (dst_out idx e'))) ∧
                  (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool), isActEdge_out idx e' = true → u ∣ width_out idx e' x') ∧
                  ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
                    (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool), width_out idx e' x' = 0 ∨ u ≤ width_out idx e' x') ∧
                    numAtomOuter idx ≤ c_B_res * c_H_res * (B / u) * H * 2 ^ μ) ∧
                  (∀ ao : Fin (numAtomOuter idx),
                    0 < atomWidth idx ao ∧
                    atomSrc idx ao ≠ atomDst idx ao ∧
                    (atomSrc idx ao).1 = src_out idx (atomHostEdge idx ao) ∧
                    (atomDst idx ao).1 = dst_out idx (atomHostEdge idx ao) ∧
                    (atomDst idx ao).2 =
                      xorVec (atomSrc idx ao).2 (shift_out idx (atomHostEdge idx ao)) ∧
                    atomEdgeOff idx ao + atomWidth idx ao ≤
                      width_out idx (atomHostEdge idx ao) (atomSrc idx ao).2) ∧
                  (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool),
                    width_out idx e' x' =
                      ∑ ao ∈ Finset.univ.filter (fun ao : Fin (numAtomOuter idx) =>
                          atomHostEdge idx ao = e' ∧ (atomSrc idx ao).2 = x'),
                        atomWidth idx ao) ∧
                  (∀ ao : Fin (numAtomOuter idx),
                    (Finset.univ.filter fun c : Σ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                        Fin (cellNumAtt idx v' x') =>
                      cellAtt idx c.1 c.2.1 c.2.2 5 = 1 ∧
                      cellAtt idx c.1 c.2.1 c.2.2 6 = ao.1).card ≤ 2) ∧
                  (∀ vx : FrozenOcc,
                    originPos (frozenPos_out idx vx).1 = vx.1.1 ∧
                    (frozenPos_out idx vx).2 = natToBits (θVal idx (bitsToNat vx.1.2) >>> ϱ)) ∧
                  (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool), isFrozen_out v' = true →
                    let grp := Finset.univ.filter (fun vx : FrozenOcc =>
                      frozenPos_out idx vx = (v', x'))
                    (∑ vx ∈ grp, loadNat vx.1.1 vx.1.2) ≤ 2 * F * S_scale * B ∧
                    outWidth_out idx v' x' + inWidth_out idx v' x' ≤
                      ∑ vx ∈ grp,
                        ((∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ src e = vx.1.1),
                          width e vx.1.2) +
                        (∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ dst e = vx.1.1),
                          width e (xorVec vx.1.2 (shift e))))) ∧
                  (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) (vx : FrozenOcc)
                     (hvx : frozenPos_out idx vx = (v', x'))
                     (e : Fin E) (he : src e = vx.1.1) (bit : Fin (width e vx.1.2)),
                    let sl := tetherOutSlice idx vx e he
                    Sum.casesOn (motive := fun _ => Prop) (tetherOut idx v' x' vx hvx e he bit)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
                  (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) (vx : FrozenOcc)
                     (hvx : frozenPos_out idx vx = (v', x'))
                     (e : Fin E) (he : dst e = vx.1.1) (bit : Fin (width e (xorVec vx.1.2 (shift e)))),
                    let sl := tetherInSlice idx vx e he
                    Sum.casesOn (motive := fun _ => Prop) (tetherIn idx v' x' vx hvx e he bit)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
                  (∀ (v₀ : Fin H) (x₀ : Fin μ → Bool), isFrozen v₀ = false →
                    isFrozen_out (cellOfIn idx v₀ x₀).1 = false ∧
                    ∃! q : Fin (cellNumIn idx (cellOfIn idx v₀ x₀).1 (cellOfIn idx v₀ x₀).2),
                      cellInList idx (cellOfIn idx v₀ x₀).1 (cellOfIn idx v₀ x₀).2 q = (v₀, x₀)) ∧
                  (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool), isFrozen_out v' = false →
                    outWidth_out idx v' x' + inWidth_out idx v' x' ≤ c_B_res * B ∧
                    (∑ q : Fin (cellNumIn idx v' x'),
                      loadNat (cellInList idx v' x' q).1 (cellInList idx v' x' q).2) ≤
                      3 * F * S_scale * B ∧
                    (∑ a : Fin (cellNumAux idx v' x'),
                      auxArity u (cellAuxType idx v' x' a)) ≤ c_B_res * B ∧
                    (∑ ib : Fin (cellNumIntBundles idx v' x'),
                      cellIntBundleWidth idx v' x' ib) ≤ c_B_res * B ∧
                    cellNumAux idx v' x' ≤ c_B_res * (B / u) ∧
                    cellNumIntBundles idx v' x' ≤ c_B_res * (B / u) ∧
                    ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
                      cellNumIn idx v' x' ≤ c_B_res * (B / u) ∧
                      cellNumAtt idx v' x' ≤ c_B_res * (B / u)) ∧
                    (∀ q : Fin (cellNumIn idx v' x'),
                      let vx := cellInList idx v' x' q
                      isFrozen vx.1 = false ∧
                      cellOfIn idx vx.1 vx.2 = (v', x') ∧
                      originPos v' = vx.1 ∧
                      x' = natToBits (θVal idx (bitsToNat vx.2) >>> ϱ)) ∧
                    (∀ ib : Fin (cellNumIntBundles idx v' x'),
                      (Finset.univ.filter fun j : Fin (cellNumAtt idx v' x') =>
                        cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = ib.1).card ≤ 2) ∧
                    (∀ j : Fin (cellNumAtt idx v' x'),
                      cellAtt idx v' x' j 0 ≤ 1 ∧
                      (cellAtt idx v' x' j 0 = 0 →
                        cellAtt idx v' x' j 1 < cellNumIn idx v' x' ∧
                        cellAtt idx v' x' j 2 < E ∧ cellAtt idx v' x' j 3 ≤ 1) ∧
                      (cellAtt idx v' x' j 0 = 1 →
                        cellAtt idx v' x' j 1 < cellNumAux idx v' x') ∧
                      cellAtt idx v' x' j 4 ≤ 3 * B ∧
                      cellAtt idx v' x' j 5 ≤ 1 ∧
                      (cellAtt idx v' x' j 5 = 0 →
                        cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x') ∧
                      (cellAtt idx v' x' j 5 = 1 →
                        cellAtt idx v' x' j 6 < numAtomOuter idx)) ∧
                    (∀ (q : Fin (cellNumIn idx v' x')) (e : Fin E)
                       (he : src e = (cellInList idx v' x' q).1)
                       (bit : Fin (width e (cellInList idx v' x' q).2)),
                      ∃ j : Fin (cellNumAtt idx v' x'),
                        cellAtt idx v' x' j 0 = 0 ∧ cellAtt idx v' x' j 1 = q.1 ∧
                        cellAtt idx v' x' j 2 = e.1 ∧ cellAtt idx v' x' j 3 = 0 ∧
                        cellAtt idx v' x' j 4 ≤ bit.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                          (fun p =>
                            cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = p.1.1 ∧
                            bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                              cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                              bit.1 = cellAtt idx v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1)
                                (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
                    (∀ (q : Fin (cellNumIn idx v' x')) (e : Fin E)
                       (he : dst e = (cellInList idx v' x' q).1)
                       (bit : Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e)))),
                      ∃ j : Fin (cellNumAtt idx v' x'),
                        cellAtt idx v' x' j 0 = 0 ∧ cellAtt idx v' x' j 1 = q.1 ∧
                        cellAtt idx v' x' j 2 = e.1 ∧ cellAtt idx v' x' j 3 = 1 ∧
                        cellAtt idx v' x' j 4 ≤ bit.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                          (fun p =>
                            cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = p.1.1 ∧
                            bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                              cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                              bit.1 = cellAtt idx v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1)
                                (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
                    (∀ (a : Fin (cellNumAux idx v' x'))
                       (p : Fin (auxArity u (cellAuxType idx v' x' a))),
                      ∃ j : Fin (cellNumAtt idx v' x'),
                        cellAtt idx v' x' j 0 = 1 ∧ cellAtt idx v' x' j 1 = a.1 ∧
                        cellAtt idx v' x' j 4 ≤ p.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                          (fun q =>
                            cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = q.1.1 ∧
                            p.1 = cellAtt idx v' x' j 4 + q.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                              cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                              p.1 = cellAtt idx v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + off.1)
                                (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
                    (∀ (j : Fin (cellNumAtt idx v' x')) (q : Fin (cellNumIn idx v' x')) (e : Fin E)
                       (he : src e = (cellInList idx v' x' q).1)
                       (bit : Fin (width e (cellInList idx v' x' q).2)),
                      cellAtt idx v' x' j 0 = 0 → cellAtt idx v' x' j 1 = q.1 →
                      cellAtt idx v' x' j 2 = e.1 → cellAtt idx v' x' j 3 = 0 →
                      cellAtt idx v' x' j 4 ≤ bit.1 →
                      (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                         (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                        bit.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                          (fun p => p.1.1 = cellAtt idx v' x' j 6 ∧ bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                          (fun _ => False)) ∧
                      (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                         (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                        bit.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                          (fun _ => False)
                          (fun op =>
                            let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                            Sum.casesOn (motive := fun _ => Prop) op
                              (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))
                              (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))))) ∧
                    (∀ (j : Fin (cellNumAtt idx v' x')) (q : Fin (cellNumIn idx v' x')) (e : Fin E)
                       (he : dst e = (cellInList idx v' x' q).1)
                       (bit : Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e)))),
                      cellAtt idx v' x' j 0 = 0 → cellAtt idx v' x' j 1 = q.1 →
                      cellAtt idx v' x' j 2 = e.1 → cellAtt idx v' x' j 3 = 1 →
                      cellAtt idx v' x' j 4 ≤ bit.1 →
                      (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                         (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                        bit.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                          (fun p => p.1.1 = cellAtt idx v' x' j 6 ∧ bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                          (fun _ => False)) ∧
                      (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                         (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                        bit.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                          (fun _ => False)
                          (fun op =>
                            let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                            Sum.casesOn (motive := fun _ => Prop) op
                              (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))
                              (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))))) ∧
                    (∀ (j : Fin (cellNumAtt idx v' x')) (a : Fin (cellNumAux idx v' x'))
                       (p : Fin (auxArity u (cellAuxType idx v' x' a))),
                      cellAtt idx v' x' j 0 = 1 → cellAtt idx v' x' j 1 = a.1 →
                      cellAtt idx v' x' j 4 ≤ p.1 →
                      (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                         (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                        p.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                          (fun q => q.1.1 = cellAtt idx v' x' j 6 ∧ p.1 = cellAtt idx v' x' j 4 + q.2.1)
                          (fun _ => False)) ∧
                      (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                         (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                        p.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                          (fun _ => False)
                          (fun op =>
                            let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                            Sum.casesOn (motive := fun _ => Prop) op
                              (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + (p.1 - cellAtt idx v' x' j 4))
                              (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + (p.1 - cellAtt idx v' x' j 4))))))) ∧
                (∀ (K : Type) [Field K] (ι : k →+* K)
                  (extDeg : Fin H → (Fin μ → Bool) → ℕ)
                  (_hext : ∀ v x, isFrozen v = false → extDeg v x = 0)
                  (table : ∀ (v : Fin H) (x : Fin μ → Bool),
                    (Fin (extDeg v x) → Bool) →
                    ((e : Fin E) → src e = v → Fin (width e x) → Bool) →
                    ((e : Fin E) → dst e = v → Fin (width e (xorVec x (shift e))) → Bool) → K)
                  (idx : Fin numH) (ext : ∀ v x, Fin (extDeg v x) → Bool),
                  (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (width e x) → Bool,
                    ∏ v : Fin H, ∏ x : Fin μ → Bool,
                      table v x (ext v x)
                        (fun e _ bit => assign e x bit)
                        (fun e _ bit => assign e (xorVec x (shift e)) bit)) =
                  ∑ assign' : (e' : Fin (E_out idx)) → (x' : Fin μ_out → Bool) →
                      Fin (width_out idx e' x') → Bool,
                    ∏ v' : Fin (c_H_res * r * H), ∏ x' : Fin μ_out → Bool,
                      if isFrozen_out v' then
                        ∏ vx ∈ (Finset.univ.filter (fun vx : FrozenOcc =>
                            frozenPos_out idx vx = (v', x'))).attach,
                          table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
                            (fun e he bit =>
                              Sum.casesOn (motive := fun _ => Bool) (tetherOut idx v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                                (fun p => assign' p.1 x' p.2.2)
                                (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2))
                            (fun e he bit =>
                              Sum.casesOn (motive := fun _ => Bool) (tetherIn idx v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                                (fun p => assign' p.1 x' p.2.2)
                                (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2))
                      else
                        ∑ intA : (ib : Fin (cellNumIntBundles idx v' x')) →
                            Fin (cellIntBundleWidth idx v' x' ib) → Bool,
                          (∏ q : Fin (cellNumIn idx v' x'),
                            let vx := cellInList idx v' x' q
                            table vx.1 vx.2 (fun _ => false)
                              (fun e he bit =>
                                Sum.casesOn (motive := fun _ => Bool) (inPortWireOut idx v' x' q e he bit)
                                  (fun p => intA p.1 p.2)
                                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                    (fun p => assign' p.1 x' p.2.2)
                                    (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2)))
                              (fun e he bit =>
                                Sum.casesOn (motive := fun _ => Bool) (inPortWireIn idx v' x' q e he bit)
                                  (fun p => intA p.1 p.2)
                                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                    (fun p => assign' p.1 x' p.2.2)
                                    (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2)))) *
                          (∏ a : Fin (cellNumAux idx v' x'),
                            ι (auxTab u (cellAuxType idx v' x' a) fun p =>
                              Sum.casesOn (motive := fun _ => Bool) (auxPortWire idx v' x' a p)
                                (fun q => intA q.1 q.2)
                                (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                  (fun q => assign' q.1 x' q.2.2)
                                  (fun q => assign' q.1 (xorVec x' (shift_out idx q.1)) q.2.2))))) ∧
                (∀ idx : Fin numH,
                  (X_out idx : ℝ) ≤
                    (44 * C_rot * (y : ℝ) ^ ζ + 88 * ((h_row + 2 : ℕ) : ℝ) + 1) * (M_real + σ) +
                    (W_det : ℝ) * ((badLoadNat idx : ℝ) / (S_scale : ℝ))) ∧
                ((∑ idx : Fin numH, (X_out idx : ℝ)) / (numH : ℝ) ≤
                  200 * (1 + C_rot * (y : ℝ) ^ ζ + (h_row : ℝ)) * (M_real + σ)) := by
  intro xorVec natToBits polyMulLoop polyMulBits polyRemLoop polyRemBits polyMulModBits
    isIrredPolyBits irredPoly bitParity polyMulTransBits polyPowModBits mixTheta
    explMixRhoPrime explMixL explMixNumH mixThetaIdx K_rc const0Tab const1Tab idWireTab
    Δ hΔ s_c K_1 y Y w₀ h_row h_rc h_bad W_det m_f fExp F c_res
  have hy1 : 1 ≤ HalvingReset.yOf Δ := by
    by_contra h0
    have hze : HalvingReset.yOf Δ = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) (16 * HalvingReset.K1Of Δ + 2)
    change 16 * HalvingReset.K1Of Δ + 2 ≤ 2 ^ HalvingReset.yOf Δ at hle
    rw [hze] at hle; omega
  have hw01 : 1 ≤ HalvingReset.w0Of a Δ := Nat.one_le_pow a _ hy1
  obtain ⟨ℛ₀, hTriv₀, hEval₀, hSize₀, hPerm₀⟩ := hRotor (HalvingReset.yOf Δ) (HalvingReset.w0Of a Δ) hy1 le_rfl
  obtain ⟨ℛ, hTriv, hEval, hSizeRaw, hPos, hTouch, hPerm⟩ :=
    HalvingReset.pruneRotor ℛ₀ hTriv₀ hEval₀ hSize₀
      (HalvingReset.rotor_numVerts_pos_and_payload_unique hw01 ℛ₀ hEval₀).1 hPerm₀
  have hSize : (ℛ.size : ℝ) ≤ C_rot * (HalvingReset.YOf Δ : ℝ) * (HalvingReset.w0Of a Δ : ℝ) * (HalvingReset.yOf Δ : ℝ) ^ ζ := by
    simpa [HalvingReset.YOf] using hSizeRaw
  refine ⟨ℛ, hTriv, hEval, hSize, hPos, ?_, ?_⟩
  · intro u hu t
    exact HalvingReset.auxTab_bounds ℛ hTriv u hu t
  · intro H E μ ϱ D_full B u S_scale σ hϱ1 hϱμ hΔD hu1 huB hS1 hc_res hσ
      isFrozen src dst shift width loadNat actInc tethInc
      r μ_out numH s_teth isActEdge isTether stepOf outWidth inWidth M_real θVal
      baseExpInitNat baseExpStepNat eV jV subLoadNat baseMarkTableNat baseMarkNat
      eMinEdge sumWEdge numCap denCap contactLoadNat contactOverNat isBadNat badLoadNat
      originPos isFrozen_out adj1 FrozenOcc
      hNoFF hActInc hActInj hTethInc hTethInj hDiv hLoadCap hActLoad
    have hPrep := SimpleOmega94.halving_reset_prep a Δ ha hΔ H E μ ϱ D_full B u S_scale σ
      hϱ1 hϱμ hΔD hu1 huB hS1 hc_res hσ isFrozen src dst shift width loadNat actInc tethInc
      hNoFF hActInc hActInj hTethInc hTethInj hDiv hLoadCap hActLoad
    exact HalvingReset.assemble_from_prep k ζ a C_rot ha hC_rot Δ hΔ
      ℛ hTriv hEval hSize hPos hTouch hPerm
      H E μ ϱ D_full B u S_scale σ
      hϱ1 hϱμ hΔD hu1 huB hS1 hc_res hσ
      isFrozen src dst shift width loadNat actInc tethInc
      hNoFF hActInc hActInj hTethInc hTethInj hDiv hLoadCap hActLoad
      hPrep.1
      hPrep.2.1
      hPrep.2.2.1.1
      hPrep.2.2.1.2.1
      hPrep.2.2.1.2.2
      hPrep.2.2.2.1
      hPrep.2.2.2.2.1
      hPrep.2.2.2.2.2.1
      hPrep.2.2.2.2.2.2.1
      hPrep.2.2.2.2.2.2.2
      (fun _ _ _ _ => HalvingReset.isBadNat_congr isFrozen src dst shift width loadNat actInc rfl rfl rfl rfl rfl rfl)
      (fun _ _ _ _ => HalvingReset.isBadNat_congr isFrozen src dst shift width loadNat actInc rfl rfl rfl rfl rfl rfl)
      (fun _ _ _ => HalvingReset.isBadNat_congr isFrozen src dst shift width loadNat actInc rfl rfl rfl rfl rfl rfl)
      (fun _ _ _ => HalvingReset.isBadNat_congr isFrozen src dst shift width loadNat actInc rfl rfl rfl rfl rfl rfl)
      (fun _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl)
      (fun _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        if_congr (Eq.to_iff (congrArg (· = true) (HalvingReset.isBadNat_congr isFrozen src dst shift width loadNat actInc rfl rfl rfl rfl rfl rfl)))
          (Finset.sum_congr rfl fun _ _ => rfl) rfl)
      θVal badLoadNat rfl
      (funext fun _ =>
        HalvingReset.badLoadNat_congr isFrozen src dst shift width loadNat actInc
          rfl rfl rfl rfl rfl)
