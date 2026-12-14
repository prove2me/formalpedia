-- Prove2me | solution 1 for SimpleOmega94.sorting_and_batched_lookup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T13:25:55.978521+00:00
-- url     : https://prove2.me/submissions/7a0b2484-69bf-4344-82ee-2650321fb709

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.SortingAndBatchedLookup

/-! ## Section 1: Basic `TensorNet` base-change and `bitsToNat` utilities -/

/-- Base-change a `TensorNet` along a ring homomorphism `ι : k →+* K`. -/
private def mapHom {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) : TensorNet K nExt where
  numVerts := N.numVerts
  numIntEdges := N.numIntEdges
  deg := N.deg
  wire := N.wire
  int_deg_le_two := N.int_deg_le_two
  ext_deg_le_one := N.ext_deg_le_one
  table v a := ι (N.table v a)

private lemma mapHom_isTrivalent {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) (h : N.isTrivalent) :
    (mapHom ι N).isTrivalent := h

private lemma mapHom_size {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) :
    (mapHom ι N).size = N.size := rfl

private lemma mapHom_eval {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) (x : Fin nExt → Bool) :
    (mapHom ι N).eval x = ι (N.eval x) := by
  unfold TensorNet.eval mapHom
  rw [map_sum]
  refine Finset.sum_congr rfl fun assign _ => ?_
  rw [map_prod]

private lemma mapHom_sortFun {k K : Type} [Field k] [Field K]
    (ι : k →+* K) (h lkey v : ℕ) (x : Fin (2 ^ h * (2 * (lkey + v))) → Bool) :
    ι (sortFun k h lkey v x) = sortFun K h lkey v x := by
  unfold sortFun
  dsimp only
  split_ifs <;> simp

private lemma netVol_le_of_exists {K : Type} [Field K] {nExt : ℕ}
    {U : (Fin nExt → Bool) → K} (N : TensorNet K nExt)
    (htriv : N.isTrivalent) (heval : N.eval = U) :
    netVol K U ≤ N.size :=
  Nat.sInf_le ⟨N, htriv, heval, rfl⟩

private lemma netVol_exists_optimal {K : Type} [Field K] {nExt : ℕ}
    {U : (Fin nExt → Bool) → K}
    (hne : ∃ N : TensorNet K nExt, N.isTrivalent ∧ N.eval = U) :
    ∃ N : TensorNet K nExt, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U := by
  have hS : { s : ℕ | ∃ N : TensorNet K nExt, N.isTrivalent ∧ N.eval = U ∧ N.size = s }.Nonempty := by
    obtain ⟨N, ht, he⟩ := hne
    exact ⟨N.size, N, ht, he, rfl⟩
  exact Nat.sInf_mem hS

/-- Convert a natural number to its `m`-bit little-endian Boolean vector. -/
private def natToBits (m x : ℕ) : Fin m → Bool :=
  fun i => x.testBit i.1

private lemma bitsToNat_zero (b : Fin 0 → Bool) : bitsToNat b = 0 := by
  simp [bitsToNat]

private lemma bitsToNat_succ {m : ℕ} (b : Fin (m + 1) → Bool) :
    bitsToNat b = (if b 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin m => b i.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma bitsToNat_castSucc_add {m : ℕ} (b : Fin (m + 1) → Bool) :
    bitsToNat b = bitsToNat (fun i : Fin m => b i.castSucc) +
      (if b (Fin.last m) then 2 ^ m else 0) := by
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  simp

private lemma bitsToNat_natToBits {m x : ℕ} (hx : x < 2 ^ m) :
    bitsToNat (natToBits m x) = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; simp [bitsToNat]
  | succ m ih =>
    rw [bitsToNat_succ]
    have hdiv : x / 2 < 2 ^ m := by
      rw [pow_succ'] at hx; omega
    have hshift : (fun i : Fin m => natToBits (m + 1) x i.succ) = natToBits m (x / 2) := by
      funext i
      simp [natToBits, Nat.testBit_succ]
    rw [hshift, ih hdiv]
    simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
    have hmod := Nat.div_add_mod x 2
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · simp [h]; omega
    · simp [h]; omega

private lemma natToBits_bitsToNat {m : ℕ} (b : Fin m → Bool) :
    natToBits m (bitsToNat b) = b := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    rw [bitsToNat_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
      cases b 0 <;> simp
    | succ j =>
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m => b k.succ)) / 2 =
          bitsToNat (fun k : Fin m => b k.succ) := by
        cases b 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (fun k : Fin m => b k.succ)) j

private lemma bitsToNat_injective {m : ℕ} : Function.Injective (@bitsToNat m) := by
  intro a b h
  have ha := natToBits_bitsToNat a
  have hb := natToBits_bitsToNat b
  rw [← ha, ← hb, h]

private def bitsToNatEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  invFun n := natToBits m n.1
  left_inv b := natToBits_bitsToNat b
  right_inv n := Fin.ext (bitsToNat_natToBits n.2)

private lemma bitsToNat_append {m n : ℕ} (lo : Fin m → Bool) (hi : Fin n → Bool) :
    bitsToNat (Fin.append lo hi) = bitsToNat lo + 2 ^ m * bitsToNat hi := by
  unfold bitsToNat
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma bitsToNat_append_lt_iff {m n : ℕ}
    (lo₁ lo₂ : Fin m → Bool) (hi₁ hi₂ : Fin n → Bool) :
    bitsToNat (Fin.append lo₁ hi₁) < bitsToNat (Fin.append lo₂ hi₂) ↔
      bitsToNat hi₁ < bitsToNat hi₂ ∨
        (bitsToNat hi₁ = bitsToNat hi₂ ∧ bitsToNat lo₁ < bitsToNat lo₂) := by
  rw [bitsToNat_append, bitsToNat_append]
  have h1 := bitsToNat_lt lo₁
  have h2 := bitsToNat_lt lo₂
  constructor
  · intro h
    by_cases hlt : bitsToNat hi₁ < bitsToNat hi₂
    · exact Or.inl hlt
    · by_cases heq : bitsToNat hi₁ = bitsToNat hi₂
      · exact Or.inr ⟨heq, by rw [heq] at h; omega⟩
      · have hgt : bitsToNat hi₂ + 1 ≤ bitsToNat hi₁ := by omega
        have hmul : 2 ^ m * (bitsToNat hi₂ + 1) ≤ 2 ^ m * bitsToNat hi₁ :=
          Nat.mul_le_mul_left _ hgt
        rw [mul_add, mul_one] at hmul
        omega
  · rintro (hlt | ⟨heq, hlo⟩)
    · have hle : bitsToNat hi₁ + 1 ≤ bitsToNat hi₂ := hlt
      have hmul : 2 ^ m * (bitsToNat hi₁ + 1) ≤ 2 ^ m * bitsToNat hi₂ :=
        Nat.mul_le_mul_left _ hle
      rw [mul_add, mul_one] at hmul
      omega
    · rw [heq]; omega

private lemma bitsToNat_const_false (m : ℕ) : bitsToNat (fun _ : Fin m => false) = 0 := by
  simp [bitsToNat]

private lemma bitsToNat_eq_zero_iff {m : ℕ} (b : Fin m → Bool) :
    bitsToNat b = 0 ↔ b = fun _ => false := by
  constructor
  · intro h
    exact bitsToNat_injective (by rw [h, bitsToNat_const_false])
  · rintro rfl; exact bitsToNat_const_false m

private lemma bitsToNat_lt_step {m : ℕ} (a b : Fin (m + 1) → Bool) :
    decide (bitsToNat a < bitsToNat b) =
      ((!a (Fin.last m) && b (Fin.last m)) ||
        ((a (Fin.last m) == b (Fin.last m)) &&
          decide (bitsToNat (fun i : Fin m => a i.castSucc) <
            bitsToNat (fun i : Fin m => b i.castSucc)))) := by
  rw [bitsToNat_castSucc_add a, bitsToNat_castSucc_add b]
  have ha := bitsToNat_lt (fun i : Fin m => a i.castSucc)
  have hb := bitsToNat_lt (fun i : Fin m => b i.castSucc)
  cases h1 : a (Fin.last m) <;> cases h2 : b (Fin.last m) <;> simp
  · omega
  · omega

private lemma bitsToNat_add_one_mod {m : ℕ} (a : Fin m → Bool) :
    natToBits m ((bitsToNat a + 1) % 2 ^ m) =
      fun i : Fin m =>
        let carry : Bool := ∀ j : Fin m, j.1 < i.1 → a j = true
        xor (a i) carry := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    rw [bitsToNat_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero, Fin.val_zero]
      have hc : (decide (∀ j : Fin (m + 1), j.1 < 0 → a j = true)) = true := by simp
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have hmod2 : (((if a 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m => a k.succ) + 1) %
          (2 * 2 ^ m)) % 2 =
          ((if a 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m => a k.succ) + 1) % 2 := by
        exact Nat.mod_mod_of_dvd _ ⟨2 ^ m, rfl⟩
      rw [hpow, hmod2]
      cases ha0 : a 0
      · simp
      · simp only [↓reduceIte, Bool.true_xor]
        have hrem : (1 + 2 * bitsToNat (fun k : Fin m => a k.succ) + 1) % 2 = 0 := by omega
        simp [hrem]
    | succ j =>
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      rw [hpow]
      cases ha0 : a 0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hlt : 2 * bitsToNat (fun k : Fin m => a k.succ) + 1 < 2 * 2 ^ m := by
          have := bitsToNat_lt (fun k : Fin m => a k.succ); omega
        rw [Nat.mod_eq_of_lt hlt]
        have hdiv : (2 * bitsToNat (fun k : Fin m => a k.succ) + 1) / 2 =
            bitsToNat (fun k : Fin m => a k.succ) := by omega
        rw [hdiv]
        have hnt : (bitsToNat (fun k : Fin m => a k.succ)).testBit j.1 = a j.succ :=
          congrFun (natToBits_bitsToNat (fun k : Fin m => a k.succ)) j
        rw [hnt]
        have hc : (decide (∀ k : Fin (m + 1), k.1 ≤ j.1 → a k = true)) = false := by
          simp only [decide_eq_false_iff_not]
          intro h
          have := h 0 (by simp)
          rw [ha0] at this; exact Bool.noConfusion this
        simpa [Nat.lt_succ_iff] using (by rw [hc]; simp : a j.succ = xor (a j.succ) (decide (∀ k : Fin (m + 1), k.1 ≤ j.1 → a k = true)))
      | true =>
        simp only [↓reduceIte]
        have hdiv : ((1 + 2 * bitsToNat (fun k : Fin m => a k.succ) + 1) % (2 * 2 ^ m)) / 2 =
            (bitsToNat (fun k : Fin m => a k.succ) + 1) % 2 ^ m := by
          have h1 : 1 + 2 * bitsToNat (fun k : Fin m => a k.succ) + 1 =
              2 * (bitsToNat (fun k : Fin m => a k.succ) + 1) := by ring
          rw [h1, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by omega)]
        rw [hdiv]
        have hrec := congrFun (ih (fun k : Fin m => a k.succ)) j
        simp only [natToBits] at hrec
        rw [hrec]
        congr 1
        simp only [decide_eq_decide]
        constructor
        · intro h k hk
          cases k using Fin.cases with
          | zero => exact ha0
          | succ k' => exact h k' (by simp at hk; omega)
        · intro h k' hk'
          exact h k'.succ (by simp; omega)

/-! ## Section 2: `AbstractNet` and `AbstractModNet` universal trivalent compiler -/

/-- A tensor network indexed by arbitrary finite vertex and internal-edge types. -/
private structure AbstractNet (K : Type) [Field K] (nExt : ℕ) where
  V : Type
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  deg : V → ℕ
  wire : ∀ v : V, Fin (deg v) → E ⊕ Fin nExt
  int_deg_le_two : ∀ e : E,
    (Finset.univ.filter fun vp : Σ v : V, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e).card ≤ 2
  ext_deg_le_one : ∀ b : Fin nExt,
    (Finset.univ.filter fun vp : Σ v : V, Fin (deg v) => wire vp.1 vp.2 = Sum.inr b).card ≤ 1
  table : ∀ v : V, (Fin (deg v) → Bool) → K

attribute [instance] AbstractNet.fV AbstractNet.fE AbstractNet.dV AbstractNet.dE

private def AbstractNet.eval {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) (x : Fin nExt → Bool) : K :=
  ∑ assign : A.E → Bool, ∏ v : A.V, A.table v (fun p => Sum.elim assign x (A.wire v p))

private def AbstractNet.isTrivalent {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) : Prop :=
  ∀ v : A.V, A.deg v ≤ 3

private lemma AbstractNet.toTensorNet_exists {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) (htriv : A.isTrivalent) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      N.eval = A.eval ∧
      N.size = Fintype.card A.V + Fintype.card A.E + nExt := by
  let eV : A.V ≃ Fin (Fintype.card A.V) := Fintype.equivFin A.V
  let eE : A.E ≃ Fin (Fintype.card A.E) := Fintype.equivFin A.E
  let eVP : (Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v))) ≃
      (Σ v : A.V, Fin (A.deg v)) :=
    { toFun := fun ⟨v, p⟩ => ⟨eV.symm v, p⟩
      invFun := fun ⟨v, p⟩ => ⟨eV v, Fin.cast (congrArg A.deg (eV.symm_apply_apply v).symm) p⟩
      left_inv := fun ⟨v, p⟩ => by
        refine Sigma.ext (eV.apply_symm_apply v) ?_
        apply (Fin.heq_ext_iff (congrArg (fun u => A.deg (eV.symm u)) (eV.apply_symm_apply v))).mpr
        rfl
      right_inv := fun ⟨v, p⟩ => by
        refine Sigma.ext (eV.symm_apply_apply v) ?_
        apply (Fin.heq_ext_iff (congrArg A.deg (eV.symm_apply_apply v))).mpr
        rfl }
  let N : TensorNet K nExt :=
    { numVerts := Fintype.card A.V
      numIntEdges := Fintype.card A.E
      deg := fun v => A.deg (eV.symm v)
      wire := fun v p => Sum.map eE id (A.wire (eV.symm v) p)
      int_deg_le_two := fun e => by
        have hcard :
            (Finset.univ.filter fun vp : Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v)) =>
              Sum.map eE id (A.wire (eV.symm vp.1) vp.2) = Sum.inl e).card =
            (Finset.univ.filter fun vp : Σ v : A.V, Fin (A.deg v) =>
              A.wire vp.1 vp.2 = Sum.inl (eE.symm e)).card := by
          refine Finset.card_bij (fun vp _ => eVP vp) ?_ ?_ ?_
          · intro vp hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            rcases vp with ⟨v, p⟩
            dsimp only [eVP, Equiv.coe_fn_mk]
            cases hw : A.wire (eV.symm v) p with
            | inl e' =>
              rw [hw] at hvp
              simp only [Sum.map_inl, Sum.inl.injEq] at hvp
              simp [← hvp]
            | inr b => rw [hw] at hvp; simp at hvp
          · intro a _ b _ h; exact eVP.injective h
          · intro vp hvp
            refine ⟨eVP.symm vp, ?_, eVP.apply_symm_apply vp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hrew : A.wire (eV.symm (eVP.symm vp).1) (eVP.symm vp).2 = A.wire vp.1 vp.2 := by
              have h1 : eVP (eVP.symm vp) = vp := eVP.apply_symm_apply vp
              exact congrArg (fun u : Σ v : A.V, Fin (A.deg v) => A.wire u.1 u.2) h1
            rw [hrew, hvp]
            simp
        rw [hcard]
        exact A.int_deg_le_two (eE.symm e)
      ext_deg_le_one := fun b => by
        have hcard :
            (Finset.univ.filter fun vp : Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v)) =>
              Sum.map eE id (A.wire (eV.symm vp.1) vp.2) = Sum.inr b).card =
            (Finset.univ.filter fun vp : Σ v : A.V, Fin (A.deg v) =>
              A.wire vp.1 vp.2 = Sum.inr b).card := by
          refine Finset.card_bij (fun vp _ => eVP vp) ?_ ?_ ?_
          · intro vp hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            rcases vp with ⟨v, p⟩
            dsimp only [eVP, Equiv.coe_fn_mk]
            cases hw : A.wire (eV.symm v) p with
            | inl e' => rw [hw] at hvp; simp at hvp
            | inr b' =>
              rw [hw] at hvp
              simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hvp
              simp [hvp]
          · intro a _ b _ h; exact eVP.injective h
          · intro vp hvp
            refine ⟨eVP.symm vp, ?_, eVP.apply_symm_apply vp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hrew : A.wire (eV.symm (eVP.symm vp).1) (eVP.symm vp).2 = A.wire vp.1 vp.2 := by
              have h1 : eVP (eVP.symm vp) = vp := eVP.apply_symm_apply vp
              exact congrArg (fun u : Σ v : A.V, Fin (A.deg v) => A.wire u.1 u.2) h1
            rw [hrew, hvp]
            simp
        rw [hcard]
        exact A.ext_deg_le_one b
      table := fun v => A.table (eV.symm v) }
  refine ⟨N, fun v => htriv (eV.symm v), ?_, rfl⟩
  funext x
  simp only [TensorNet.eval, AbstractNet.eval, N]
  let eAssign : (Fin (Fintype.card A.E) → Bool) ≃ (A.E → Bool) :=
    Equiv.arrowCongr eE.symm (Equiv.refl Bool)
  rw [← eAssign.sum_comp]
  refine Finset.sum_congr rfl fun assign _ => ?_
  rw [← eV.symm.prod_comp]
  refine Finset.prod_congr rfl fun v _ => ?_
  congr 1
  funext p
  cases hw : A.wire (eV.symm v) p with
  | inl e' => simp [eAssign]
  | inr b => simp

/-- A modular tensor network combining arbitrary trivalent subnetworks on shared Boolean
internal/external variables with unrestricted fan-out (compiled via equality spiders). -/
private structure AbstractModNet (K : Type) [Field K] (nExt : ℕ)
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod] where
  arity : Mod → ℕ
  net : ∀ i : Mod, TensorNet K (arity i)
  triv : ∀ i : Mod, (net i).isTrivalent
  wire : ∀ i : Mod, Fin (arity i) → IntVar ⊕ Fin nExt

private def AbstractModNet.eval {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) (x : Fin nExt → Bool) : K :=
  ∑ assign : IntVar → Bool,
    ∏ i : Mod, (M.net i).eval (fun p => Sum.elim assign x (M.wire i p))

/-- Helper reading the port value of spider vertex `j : Fin d` at port `c`. -/
private def spiderVal {d : ℕ} (val : Bool) (out : Fin d → Bool) (chain : Fin (d - 1) → Bool)
    (j : Fin d) (c : Fin (if j.1 + 1 < d then 3 else 2)) : Bool :=
  if h0 : c.1 = 0 then
    if h : j.1 = 0 then val else chain ⟨j.1 - 1, by omega⟩
  else if h1 : c.1 = 1 then
    out j
  else
    chain ⟨j.1, by have hc := c.2; split_ifs at hc <;> omega⟩

/-- Compile a spider chain on a single variable: product of spider tables forces all
`out` and `chain` wires to match the variable's value `val`. -/
private lemma spider_chain_prod {K : Type} [Field K] {d : ℕ}
    (val : Bool) (out : Fin d → Bool) (chain : Fin (d - 1) → Bool) :
    (∏ j : Fin d,
      (if ∀ a b : Fin (if j.1 + 1 < d then 3 else 2),
        spiderVal val out chain j a = spiderVal val out chain j b then (1 : K) else 0)) =
    if (∀ j : Fin d, out j = val) ∧ (∀ k : Fin (d - 1), chain k = val) then 1 else 0 := by
  by_cases hall : (∀ j : Fin d, out j = val) ∧ (∀ k : Fin (d - 1), chain k = val)
  · rw [if_pos hall]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [if_pos]
    intro a b
    have hval : ∀ c : Fin (if j.1 + 1 < d then 3 else 2), spiderVal val out chain j c = val := by
      intro c
      unfold spiderVal
      by_cases h0 : c.1 = 0
      · simp only [h0, ↓reduceDIte]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceDIte]
          exact hall.2 ⟨j.1 - 1, by omega⟩
      · by_cases h1 : c.1 = 1
        · simp only [h1, ↓reduceDIte]
          exact hall.1 j
        · simp only [h0, h1, ↓reduceDIte]
          exact hall.2 ⟨j.1, by have hc := c.2; split_ifs at hc <;> omega⟩
    rw [hval a, hval b]
  · rw [if_neg hall]
    by_contra hne
    have h1 : ∀ j : Fin d,
        ∀ a b : Fin (if j.1 + 1 < d then 3 else 2),
          spiderVal val out chain j a = spiderVal val out chain j b := by
      intro j
      by_contra hj
      apply hne
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    have hind : ∀ n (hn : n < d),
        out ⟨n, hn⟩ = val ∧ (∀ hlt : n + 1 < d, chain ⟨n, by omega⟩ = val) := by
      intro n
      induction n with
      | zero =>
        intro hn
        have h01 := h1 ⟨0, hn⟩ ⟨0, by split_ifs <;> omega⟩ ⟨1, by split_ifs <;> omega⟩
        simp only [spiderVal, ↓reduceDIte, one_ne_zero] at h01
        refine ⟨h01.symm, fun hlt => ?_⟩
        have h02 := h1 ⟨0, hn⟩ ⟨0, by rw [if_pos hlt]; omega⟩ ⟨2, by rw [if_pos hlt]; omega⟩
        simp only [spiderVal, ↓reduceDIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h02
        exact h02.symm
      | succ n ih =>
        intro hn
        have hprev := (ih (by omega)).2 hn
        have h01 := h1 ⟨n + 1, hn⟩ ⟨0, by split_ifs <;> omega⟩ ⟨1, by split_ifs <;> omega⟩
        simp only [spiderVal, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel] at h01
        rw [hprev] at h01
        refine ⟨h01.symm, fun hlt => ?_⟩
        have h02 := h1 ⟨n + 1, hn⟩ ⟨0, by rw [if_pos hlt]; omega⟩ ⟨2, by rw [if_pos hlt]; omega⟩
        simp only [spiderVal, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h02
        rw [hprev] at h02
        exact h02.symm
    apply hall
    refine ⟨fun j => (hind j.1 j.2).1, fun k => (hind k.1 (by omega)).2 (by omega)⟩

/-- Internal edges of the spider-compiled network for an `AbstractModNet`. -/
private inductive SpiderEdge {Mod IntVar Port Var : Type}
    (modEdge : Mod → ℕ) (d : Var → ℕ) : Type
  | mod (i : Mod) (e : Fin (modEdge i))
  | out (ip : Port)
  | root (iv : IntVar)
  | chain (w : Var) (k : Fin (d w - 1))

private def spiderEdgeEquiv {Mod IntVar Port Var : Type}
    (modEdge : Mod → ℕ) (d : Var → ℕ) :
    SpiderEdge (IntVar := IntVar) (Port := Port) modEdge d ≃
      (Σ i : Mod, Fin (modEdge i)) ⊕ Port ⊕ IntVar ⊕ (Σ w : Var, Fin (d w - 1)) where
  toFun
    | .mod i e => Sum.inl ⟨i, e⟩
    | .out ip => Sum.inr (Sum.inl ip)
    | .root iv => Sum.inr (Sum.inr (Sum.inl iv))
    | .chain w k => Sum.inr (Sum.inr (Sum.inr ⟨w, k⟩))
  invFun
    | Sum.inl ⟨i, e⟩ => .mod i e
    | Sum.inr (Sum.inl ip) => .out ip
    | Sum.inr (Sum.inr (Sum.inl iv)) => .root iv
    | Sum.inr (Sum.inr (Sum.inr ⟨w, k⟩)) => .chain w k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, e⟩ | ip | iv | ⟨w, k⟩ <;> rfl

/-- Universal compiler: every `AbstractModNet` compiles to a trivalent `TensorNet`
with exact evaluation and linear size overhead. -/
private lemma AbstractModNet.compile_exists {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      N.eval = M.eval ∧
      N.size ≤ (∑ i : Mod, ((M.net i).numVerts + (M.net i).numIntEdges + 3 * M.arity i)) +
        Fintype.card IntVar + nExt := by
  let Port := Σ i : Mod, Fin (M.arity i)
  let Var := IntVar ⊕ Fin nExt
  let tgt : Port → Var := fun ip => M.wire ip.1 ip.2
  let fiber (w : Var) := { ip : Port // tgt ip = w }
  let d (w : Var) : ℕ := Fintype.card (fiber w)
  let eFiber (w : Var) : fiber w ≃ Fin (d w) := Fintype.equivFin (fiber w)
  let V := (Σ i : Mod, Fin (M.net i).numVerts) ⊕ (Σ w : Var, Fin (d w))
  let E := SpiderEdge (IntVar := IntVar) (Port := Port) (fun i => (M.net i).numIntEdges) d
  let _ : Fintype E := Fintype.ofEquiv _ (spiderEdgeEquiv (IntVar := IntVar) (Port := Port)
    (fun i => (M.net i).numIntEdges) d).symm
  let degV : V → ℕ
    | Sum.inl ⟨i, v⟩ => (M.net i).deg v
    | Sum.inr ⟨w, j⟩ => if j.1 + 1 < d w then 3 else 2
  let wireV : ∀ v : V, Fin (degV v) → E ⊕ Fin nExt
    | Sum.inl ⟨i, v⟩, q =>
      match (M.net i).wire v q with
      | Sum.inl e => Sum.inl (.mod i e)
      | Sum.inr p => Sum.inl (.out ⟨i, p⟩)
    | Sum.inr ⟨w, j⟩, q =>
      if hq0 : q.1 = 0 then
        if h : j.1 = 0 then
          match w with
          | Sum.inl iv => Sum.inl (.root iv)
          | Sum.inr b => Sum.inr b
        else Sum.inl (.chain w ⟨j.1 - 1, by omega⟩)
      else if hq1 : q.1 = 1 then
        Sum.inl (.out ((eFiber w).symm j).1)
      else
        Sum.inl (.chain w ⟨j.1, by
          have hq2 : q.1 < degV (Sum.inr ⟨w, j⟩) := q.2
          dsimp [degV] at hq2
          split_ifs at hq2 <;> omega⟩)
  let tableV : ∀ v : V, (Fin (degV v) → Bool) → K
    | Sum.inl ⟨i, v⟩, f => (M.net i).table v f
    | Sum.inr ⟨_, _⟩, f => if ∀ a b, f a = f b then 1 else 0
  have hint : ∀ e : E,
      (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) => wireV vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
    intro e
    cases e with
    | mod i₀ e₀ =>
      let S := (Finset.univ.filter fun vp : Σ v : Fin (M.net i₀).numVerts, Fin ((M.net i₀).deg v) =>
        (M.net i₀).wire vp.1 vp.2 = Sum.inl e₀)
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.mod i₀ e₀)) ⊆
          S.image (fun vp => ⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩) := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.net i).wire v q with
          | inl e' =>
            rw [hw] at hvp
            injection hvp with h1
            cases h1
            exact Finset.mem_image.mpr ⟨⟨v, q⟩, by simp [S, hw], rfl⟩
          | inr p' => rw [hw] at hvp; simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
        ((M.net i₀).int_deg_le_two e₀)
    | out ip₀ =>
      rcases ip₀ with ⟨i₀, p₀⟩
      let S := (Finset.univ.filter fun vp : Σ v : Fin (M.net i₀).numVerts, Fin ((M.net i₀).deg v) =>
        (M.net i₀).wire vp.1 vp.2 = Sum.inr p₀)
      let w₀ : Var := tgt ⟨i₀, p₀⟩
      let j₀ : Fin (d w₀) := eFiber w₀ ⟨⟨i₀, p₀⟩, rfl⟩
      let sp : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, j₀⟩, ⟨1, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.out ⟨i₀, p₀⟩)) ⊆
          S.image (fun vp => ⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩) ∪ {sp} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.net i).wire v q with
          | inl e' => rw [hw] at hvp; simp at hvp
          | inr p' =>
            rw [hw] at hvp
            injection hvp with h1
            injection h1 with hsig
            rcases Sigma.mk.inj_iff.mp hsig with ⟨rfl, hp⟩
            cases eq_of_heq hp
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨v, q⟩, by simp [S, hw], rfl⟩)
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp
              injection hvp with h1
              injection h1 with hEq
              have hw : w = w₀ := by
                have h2 := ((eFiber w).symm j).2
                rw [hEq] at h2
                exact h2.symm
              subst hw
              have hj : j = j₀ := by
                apply (eFiber w₀).symm.injective
                exact Subtype.ext (hEq.trans (congrArg Subtype.val
                  ((eFiber w₀).symm_apply_apply ⟨⟨i₀, p₀⟩, rfl⟩).symm))
              subst hj
              have hqeq : q = sp.2 := Fin.ext hq1
              exact Finset.mem_union_right _ (by simp [sp, hqeq])
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      have hle : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
          wireV vp.1 vp.2 = Sum.inl (.out ⟨i₀, p₀⟩)).card ≤
          (S.image (fun vp => (⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩ : Σ v : V, Fin (degV v)))).card +
          ({sp} : Finset (Σ v : V, Fin (degV v))).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 : (S.image (fun vp => (⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩ : Σ v : V, Fin (degV v)))).card ≤ 1 :=
        Finset.card_image_le.trans ((M.net i₀).ext_deg_le_one p₀)
      have h2 : ({sp} : Finset (Σ v : V, Fin (degV v))).card = 1 := Finset.card_singleton sp
      exact hle.trans (by omega)
    | root iv₀ =>
      by_cases hd : 0 < d (Sum.inl iv₀)
      · let sp : Σ v : V, Fin (degV v) :=
          ⟨Sum.inr ⟨Sum.inl iv₀, ⟨0, hd⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
        have hsub :
            (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
              wireV vp.1 vp.2 = Sum.inl (.root iv₀)) ⊆ {sp} := by
          intro vp hvp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
          rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
          · dsimp [wireV] at hvp
            cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
          · dsimp [wireV] at hvp
            by_cases hq0 : q.1 = 0
            · simp only [hq0, ↓reduceDIte] at hvp
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte] at hvp
                cases w with
                | inl iv =>
                  injection hvp with h1; injection h1 with h2; subst h2
                  have hj : j = ⟨0, hd⟩ := Fin.ext hj0
                  subst hj
                  exact Finset.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq (Fin.ext hq0)))
                | inr b => simp at hvp
              · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
            · by_cases hq1 : q.1 = 1
              · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
              · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
        have hcard : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.root iv₀)).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        exact hcard.trans (by omega)
      · have hempty :
            (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
              wireV vp.1 vp.2 = Sum.inl (.root iv₀)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro vp _ hvp
          rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
          · dsimp [wireV] at hvp
            cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
          · dsimp [wireV] at hvp
            by_cases hq0 : q.1 = 0
            · simp only [hq0, ↓reduceDIte] at hvp
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte] at hvp
                cases w with
                | inl iv =>
                  injection hvp with h1; injection h1 with h2; subst h2
                  exact hd (Nat.pos_of_ne_zero (by omega))
                | inr b => simp at hvp
              · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
            · by_cases hq1 : q.1 = 1
              · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
              · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
        rw [hempty]; simp
    | chain w₀ k₀ =>
      have hk1 : k₀.1 + 1 < d w₀ := by omega
      let sp1 : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, ⟨k₀.1, by omega⟩⟩, ⟨2, by dsimp [degV]; rw [if_pos hk1]; omega⟩⟩
      let sp2 : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, ⟨k₀.1 + 1, hk1⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.chain w₀ k₀)) ⊆ {sp1, sp2} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp
              injection hvp with h1
              cases h1
              have hj : j = ⟨j.1 - 1 + 1, hk1⟩ := Fin.ext (show j.1 = j.1 - 1 + 1 by omega)
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
                (Sigma.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj)))
                  (by
                    have hdeg : degV (Sum.inr ⟨w₀, j⟩) = degV (Sum.inr ⟨w₀, ⟨j.1 - 1 + 1, hk1⟩⟩) :=
                      congrArg (fun u => degV (Sum.inr ⟨w₀, u⟩)) hj
                    exact (Fin.heq_ext_iff hdeg).mpr hq0)))
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp
              have hq2 : q.1 < degV (Sum.inr ⟨w, j⟩) := q.2
              dsimp [degV] at hq2
              have hqeq : q.1 = 2 := by split_ifs at hq2 <;> omega
              injection hvp with h1
              cases h1
              exact Finset.mem_insert_self sp1 _ |> fun h => by
                convert h using 1
                exact Sigma.ext rfl (heq_of_eq (Fin.ext hqeq))
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hext : ∀ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) => wireV vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    by_cases hd : 0 < d (Sum.inr b)
    · let sp : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨Sum.inr b, ⟨0, hd⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inr b) ⊆ {sp} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp
              cases w with
              | inl iv => simp at hvp
              | inr b' =>
                simp only [Sum.inr.injEq] at hvp
                subst hvp
                have hj : j = ⟨0, hd⟩ := Fin.ext hj0
                subst hj
                exact Finset.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq (Fin.ext hq0)))
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hempty :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inr b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro vp _ hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.net i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp
              cases w with
              | inl iv => simp at hvp
              | inr b' =>
                simp only [Sum.inr.injEq] at hvp
                subst hvp
                exact hd (Nat.pos_of_ne_zero (by omega))
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      rw [hempty]
      simp
  let A : AbstractNet K nExt :=
    { V := V
      E := E
      deg := degV
      wire := wireV
      int_deg_le_two := hint
      ext_deg_le_one := hext
      table := tableV }
  have htriv : A.isTrivalent := by
    rintro (⟨i, v⟩ | ⟨w, j⟩)
    · exact M.triv i v
    · dsimp [A, degV]; split_ifs <;> omega
  obtain ⟨N, hNtriv, hNeval, hNsize⟩ := A.toTensorNet_exists htriv
  refine ⟨N, hNtriv, ?_, ?_⟩
  · -- Prove N.eval = M.eval
    rw [hNeval]
    funext x
    simp only [AbstractNet.eval, AbstractModNet.eval, A]
    let eAssign : (E → Bool) ≃
        ((i : Mod) → Fin (M.net i).numIntEdges → Bool) ×
        ((Port → Bool) × ((IntVar → Bool) × ((w : Var) → Fin (d w - 1) → Bool))) :=
      { toFun := fun f =>
          (fun i e => f (.mod i e), fun ip => f (.out ip),
            fun iv => f (.root iv), fun w k => f (.chain w k))
        invFun := fun ⟨fMod, fOut, fRoot, fChain⟩ e =>
          match e with
          | .mod i e => fMod i e
          | .out ip => fOut ip
          | .root iv => fRoot iv
          | .chain w k => fChain w k
        left_inv := fun f => by funext e; cases e <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← eAssign.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    trans ∑ assignOut : Port → Bool, ∑ assignRoot : IntVar → Bool,
        ∑ assignChain : (w : Var) → Fin (d w - 1) → Bool,
        ∑ assignMod : (i : Mod) → Fin (M.net i).numIntEdges → Bool,
          (∏ v : V, tableV v (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x (wireV v p)))
    · refine Finset.sum_congr rfl fun assignOut _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun assignRoot _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun assignRoot _ => ?_
    let val : Var → Bool := Sum.elim assignRoot x
    have hfact : ∀ assignOut assignChain assignMod,
        (∏ v : V, tableV v (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x (wireV v p))) =
        (∏ i : Mod, ∏ v : Fin (M.net i).numVerts,
          (M.net i).table v (fun q => Sum.elim (assignMod i) (fun p => assignOut ⟨i, p⟩) ((M.net i).wire v q))) *
        (if (∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
            (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0) := by
      intro assignOut assignChain assignMod
      rw [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => ?_
        dsimp only [tableV]
        congr 1
        funext q
        dsimp [wireV]
        cases hw : (M.net i).wire v q <;> rfl
      · have hsp : ∀ w : Var,
            (∏ j : Fin (d w),
              tableV (Sum.inr ⟨w, j⟩)
                (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x
                  (wireV (Sum.inr ⟨w, j⟩) p))) =
            if (∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
               (∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0 := by
          intro w
          have hrew := spider_chain_prod (K := K) (val w)
            (fun j => assignOut ((eFiber w).symm j).1) (assignChain w)
          rw [← hrew]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [tableV]
          have harg : ∀ c : Fin (degV (Sum.inr ⟨w, j⟩)),
              Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x
                (wireV (Sum.inr ⟨w, j⟩) c) =
              spiderVal (val w) (fun j => assignOut ((eFiber w).symm j).1) (assignChain w) j c := by
            intro c
            dsimp [wireV, spiderVal]
            by_cases hq0 : c.1 = 0
            · simp only [hq0, ↓reduceDIte]
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte]
                cases w <;> rfl
              · simp only [hj0, ↓reduceDIte]; rfl
            · by_cases hq1 : c.1 = 1
              · simp only [hq1, ↓reduceDIte]; rfl
              · simp only [hq0, hq1, ↓reduceDIte]; rfl
          simp only [harg]
          rfl
        simp_rw [hsp]
        by_cases hall : (∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
            (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w)
        · rw [if_pos hall]
          exact Finset.prod_eq_one fun w _ => if_pos ⟨hall.1 w, hall.2 w⟩
        · rw [if_neg hall]
          have hex : ∃ w : Var, ¬ ((∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
              (∀ k : Fin (d w - 1), assignChain w k = val w)) := by
            by_contra h
            push Not at h
            exact hall ⟨fun w => (h w).1, fun w => (h w).2⟩
          obtain ⟨w, hw⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ w) (if_neg hw)
    simp_rw [hfact]
    let out₀ : Port → Bool := fun ip => val (tgt ip)
    let chain₀ : (w : Var) → Fin (d w - 1) → Bool := fun w _ => val w
    have hcond : ∀ assignOut assignChain,
        ((∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
         (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w)) ↔
        (assignOut = out₀ ∧ assignChain = chain₀) := by
      intro assignOut assignChain
      constructor
      · rintro ⟨ho, hc⟩
        refine ⟨funext fun ip => ?_, funext fun w => funext fun k => hc w k⟩
        have h := ho (tgt ip) (eFiber (tgt ip) ⟨ip, rfl⟩)
        simpa [out₀] using h
      · rintro ⟨rfl, rfl⟩
        refine ⟨fun w j => ?_, fun w k => rfl⟩
        simp only [out₀, ((eFiber w).symm j).2]
    simp_rw [hcond]
    rw [Finset.sum_eq_single out₀]
    · rw [Finset.sum_eq_single chain₀]
      · simp only [true_and, ↓reduceIte, mul_one]
        symm
        simp only [TensorNet.eval]
        rw [Fintype.prod_sum]
      · intro c _ hc
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ chain₀) h
    · intro o _ ho
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun m _ => ?_
      simp [ho]
    · intro h; exact absurd (Finset.mem_univ out₀) h
  · -- Prove size bound
    rw [hNsize]
    have hsum_d : ∑ w : Var, d w = ∑ i : Mod, M.arity i := by
      have h1 : (∑ w : Var, d w) = Fintype.card (Σ w : Var, fiber w) := by
        rw [Fintype.card_sigma]
      have h2 : Fintype.card (Σ w : Var, fiber w) = Fintype.card Port := by
        refine Fintype.card_congr
          { toFun := fun ⟨_, ⟨ip, _⟩⟩ => ip
            invFun := fun ip => ⟨tgt ip, ⟨ip, rfl⟩⟩
            left_inv := fun ⟨w, ⟨ip, hip⟩⟩ => by subst hip; rfl
            right_inv := fun _ => rfl }
      rw [h1, h2, Fintype.card_sigma]
      simp [Fintype.card_fin]
    have hcardV : Fintype.card V = (∑ i : Mod, (M.net i).numVerts) + ∑ i : Mod, M.arity i := by
      simp only [V, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hsum_d]
    have hcardE : Fintype.card E ≤
        (∑ i : Mod, (M.net i).numIntEdges) + 2 * (∑ i : Mod, M.arity i) + Fintype.card IntVar := by
      rw [Fintype.card_congr (spiderEdgeEquiv (IntVar := IntVar) (Port := Port)
        (fun i => (M.net i).numIntEdges) d)]
      simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      have hchain : ∑ w : Var, (d w - 1) ≤ ∑ w : Var, d w :=
        Finset.sum_le_sum fun w _ => Nat.sub_le _ _
      have hport : Fintype.card Port = ∑ i : Mod, M.arity i := by
        simp [Port, Fintype.card_sigma]
      rw [hsum_d] at hchain
      rw [hport]
      omega
    have hsum_split :
        (∑ i : Mod, ((M.net i).numVerts + (M.net i).numIntEdges + 3 * M.arity i)) =
        (∑ i : Mod, (M.net i).numVerts) + (∑ i : Mod, (M.net i).numIntEdges) +
          3 * (∑ i : Mod, M.arity i) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    dsimp only [A]
    rw [hcardV, hsum_split]
    omega

private lemma AbstractModNet.compile_exists_size3 {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      N.eval = M.eval ∧
      N.size ≤ 3 * (∑ i : Mod, (M.net i).size) + Fintype.card IntVar + nExt := by
  obtain ⟨N, ht, he, hs⟩ := M.compile_exists
  refine ⟨N, ht, he, hs.trans ?_⟩
  have hle : (∑ i : Mod, ((M.net i).numVerts + (M.net i).numIntEdges + 3 * M.arity i)) ≤
      3 * (∑ i : Mod, (M.net i).size) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [TensorNet.size]
    omega
  omega

private lemma AbstractModNet.netVol_le {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) {U : (Fin nExt → Bool) → K} (he : M.eval = U) :
    netVol K U ≤ 3 * (∑ i : Mod, (M.net i).size) + Fintype.card IntVar + nExt := by
  obtain ⟨N, ht, hNe, hs⟩ := M.compile_exists_size3
  exact (netVol_le_of_exists N ht (hNe.trans he)).trans hs

/-- Single-vertex trivalent network of arity `k ≤ 3` computing an arbitrary table `f`. -/
private def primNet {K : Type} [Field K] (k : ℕ) (f : (Fin k → Bool) → K) : TensorNet K k where
  numVerts := 1
  numIntEdges := 0
  deg _ := k
  wire _ p := Sum.inr p
  int_deg_le_two e := Fin.elim0 e
  ext_deg_le_one b := by
    have hsub : (Finset.univ.filter fun vp : Σ _ : Fin 1, Fin k =>
        (Sum.inr vp.2 : Fin 0 ⊕ Fin k) = Sum.inr b) ⊆ {⟨0, b⟩} := by
      intro vp hvp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq] at hvp
      rcases vp with ⟨v, p⟩
      fin_cases v
      have hp : p = b := hvp
      subst hp
      simp
    exact (Finset.card_le_card hsub).trans (by simp)
  table _ := f

private lemma primNet_isTrivalent {K : Type} [Field K] (k : ℕ) (hk : k ≤ 3)
    (f : (Fin k → Bool) → K) : (primNet k f).isTrivalent :=
  fun _ => hk

private lemma primNet_size {K : Type} [Field K] (k : ℕ) (f : (Fin k → Bool) → K) :
    (primNet k f).size = 1 + k := by
  simp [TensorNet.size, primNet]

private lemma primNet_eval {K : Type} [Field K] (k : ℕ) (f : (Fin k → Bool) → K)
    (x : Fin k → Bool) : (primNet k f).eval x = f x := by
  unfold TensorNet.eval primNet
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton, Sum.elim_inr]

/-- Chosen trivalent compilation of an `AbstractModNet`. -/
private def AbstractModNet.compile {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) : TensorNet K nExt :=
  M.compile_exists_size3.choose

private lemma AbstractModNet.compile_isTrivalent {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) : M.compile.isTrivalent :=
  M.compile_exists_size3.choose_spec.1

private lemma AbstractModNet.compile_eval {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) : M.compile.eval = M.eval :=
  M.compile_exists_size3.choose_spec.2.1

private lemma AbstractModNet.compile_size {K : Type} [Field K] {nExt : ℕ}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractModNet K nExt IntVar Mod) :
    M.compile.size ≤ 3 * (∑ i : Mod, (M.net i).size) + Fintype.card IntVar + nExt :=
  M.compile_exists_size3.choose_spec.2.2

/-! ## Section 3: Reusable trivalent Boolean circuit gadgets -/

/-- Boolean indicator `true ↦ 1`, `false ↦ 0` with no `Decidable` proof-term overhead. -/
private def boolInd (K : Type) [Field K] : Bool → K
  | true => 1
  | false => 0

private lemma boolInd_eq_ite {K : Type} [Field K] (b : Bool) :
    boolInd K b = if b = true then 1 else 0 := by
  cases b <;> simp [boolInd]

private lemma boolInd_mul {K : Type} [Field K] (a b : Bool) :
    boolInd K a * boolInd K b = boolInd K (a && b) := by
  cases a <;> cases b <;> simp [boolInd]

private lemma prod_boolInd {K : Type} [Field K] {ι : Type*} [Fintype ι] (f : ι → Bool) :
    (∏ i : ι, boolInd K (f i)) = if ∀ i : ι, f i = true then 1 else 0 := by
  by_cases h : ∀ i : ι, f i = true
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => by simp [h i, boolInd]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hf : f i = false := Bool.eq_false_iff.mpr hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hf, boolInd])

private lemma prod_ite_one_zero {K : Type} [Field K] {ι : Type*} [Fintype ι]
    (P : ι → Prop) {dP : ∀ i, Decidable (P i)} :
    (∏ i : ι, @ite K (P i) (dP i) 1 0) = if ∀ i : ι, P i then 1 else 0 := by
  by_cases h : ∀ i : ι, P i
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => if_pos (h i)
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma mul_ite_one_zero {K : Type} [Field K] {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q} :
    (@ite K P dP 1 0) * (@ite K Q dQ 1 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma ite_one_zero_congr {K : Type} [Field K] {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) : (@ite K P dP 1 0) = @ite K Q dQ 1 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.mp hP)]
  · rw [if_neg hP, if_neg (mt h.mpr hP)]

/-- Sum collapses when a single assignment `a₀` is uniquely forced (polymorphic over `Fintype`). -/
private lemma sum_eq_unique_ite {K : Type} [Field K] {α : Type*} {fα : Fintype α}
    {P : Prop} {dP : Decidable P} {f : α → K} (a₀ : α)
    (hf : ∀ a : α, f a = if a = a₀ ∧ P then 1 else 0) :
    (@Finset.sum α K _ (@Finset.univ α fα) f) = @ite K P dP 1 0 := by
  rw [Finset.sum_eq_single a₀]
  · rw [hf a₀]; by_cases hP : P <;> simp [hP]
  · intro a _ ha; rw [hf a]; simp [ha]
  · intro h; exact absurd (@Finset.mem_univ α fα a₀) h

private lemma sum_eq_single_univ {K : Type} [Field K] {α : Type*} {fα : Fintype α}
    {f : α → K} (a₀ : α) (hzero : ∀ a : α, a ≠ a₀ → f a = 0) :
    (@Finset.sum α K _ (@Finset.univ α fα) f) = f a₀ := by
  rw [Finset.sum_eq_single a₀]
  · intro a _ ha; exact hzero a ha
  · intro h; exact absurd (@Finset.mem_univ α fα a₀) h

private lemma sum_reindex_equiv {K : Type} [Field K] {α β : Type*}
    {fα : Fintype α} {fβ : Fintype β} (e : β ≃ α) (g : α → K) :
    (@Finset.sum α K _ (@Finset.univ α fα) g) =
    (@Finset.sum β K _ (@Finset.univ β fβ) (fun b => g (e b))) := by
  symm
  refine Finset.sum_equiv e (fun b => by
    simp only [@Finset.mem_univ β fβ, @Finset.mem_univ α fα]) (fun _ _ => rfl)

private def pinNet (K : Type) [Field K] (b : Bool) : TensorNet K 1 :=
  primNet 1 (fun x => boolInd K (x 0 == b))

private def scalarBitNet (K : Type) [Field K] (c0 c1 : K) : TensorNet K 1 :=
  primNet 1 (fun x => match x 0 with | true => c1 | false => c0)

private def eqBitNet (K : Type) [Field K] : TensorNet K 2 :=
  primNet 2 (fun x => boolInd K (x 0 == x 1))

private def pred2Net (K : Type) [Field K] (p : Bool → Bool → Bool) : TensorNet K 2 :=
  primNet 2 (fun x => boolInd K (p (x 0) (x 1)))

private def gate3Net (K : Type) [Field K] (op : Bool → Bool → Bool) : TensorNet K 3 :=
  primNet 3 (fun x => boolInd K (x 2 == op (x 0) (x 1)))

private def pred3Net (K : Type) [Field K] (p : Bool → Bool → Bool → Bool) : TensorNet K 3 :=
  primNet 3 (fun x => boolInd K (p (x 0) (x 1) (x 2)))

/-- Trivalent 1-bit MUX: `(sel, a, b, out)` enforcing `out = if sel then a else b`. -/
private def muxBitModNet (K : Type) [Field K] : AbstractModNet K 4 (Fin 2) (Fin 3) where
  arity _ := 3
  net
    | ⟨0, _⟩ => gate3Net K (fun s a => s && a)
    | ⟨1, _⟩ => gate3Net K (fun s b => !s && b)
    | ⟨2, _⟩ => gate3Net K (fun t1 t2 => t1 || t2)
  triv i := by fin_cases i <;> exact primNet_isTrivalent 3 (by omega) _
  wire
    | ⟨0, _⟩, ⟨0, _⟩ => Sum.inr ⟨0, by omega⟩
    | ⟨0, _⟩, ⟨1, _⟩ => Sum.inr ⟨1, by omega⟩
    | ⟨0, _⟩, ⟨2, _⟩ => Sum.inl ⟨0, by omega⟩
    | ⟨1, _⟩, ⟨0, _⟩ => Sum.inr ⟨0, by omega⟩
    | ⟨1, _⟩, ⟨1, _⟩ => Sum.inr ⟨2, by omega⟩
    | ⟨1, _⟩, ⟨2, _⟩ => Sum.inl ⟨1, by omega⟩
    | ⟨2, _⟩, ⟨0, _⟩ => Sum.inl ⟨0, by omega⟩
    | ⟨2, _⟩, ⟨1, _⟩ => Sum.inl ⟨1, by omega⟩
    | ⟨2, _⟩, ⟨2, _⟩ => Sum.inr ⟨3, by omega⟩

private def muxBitNet (K : Type) [Field K] : TensorNet K 4 := (muxBitModNet K).compile

private lemma muxBitNet_isTrivalent (K : Type) [Field K] : (muxBitNet K).isTrivalent :=
  (muxBitModNet K).compile_isTrivalent

private lemma muxBitNet_size (K : Type) [Field K] : (muxBitNet K).size ≤ 42 := by
  have h := (muxBitModNet K).compile_size
  have hsum : ∑ i : Fin 3, ((muxBitModNet K).net i).size = 12 := by
    rw [Fin.sum_univ_three]
    simp [muxBitModNet, gate3Net, primNet_size]
  rw [hsum] at h
  simpa [muxBitNet] using h

private lemma muxBitNet_eval (K : Type) [Field K] (x : Fin 4 → Bool) :
    (muxBitNet K).eval x =
      if x 3 = (if x 0 then x 1 else x 2) then 1 else 0 := by
  rw [muxBitNet, AbstractModNet.compile_eval, AbstractModNet.eval]
  let a₀ : Fin 2 → Bool := fun i => if i.1 = 0 then x 0 && x 1 else !x 0 && x 2
  refine sum_eq_unique_ite a₀ fun a => ?_
  rw [Fin.prod_univ_three]
  simp only [muxBitModNet, gate3Net, primNet_eval, Sum.elim_inl, Sum.elim_inr]
  rw [boolInd_mul, boolInd_mul, boolInd_eq_ite]
  refine ite_one_zero_congr ?_
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨funext fun i => ?_, ?_⟩
    · fin_cases i
      · simpa [a₀] using h0
      · simpa [a₀] using h1
    · change x 3 = (a 0 || a 1) at h2
      change a 0 = (x 0 && x 1) at h0
      change a 1 = (!x 0 && x 2) at h1
      rw [h2, h0, h1]; cases x 0 <;> simp
  · rintro ⟨rfl, h3⟩
    refine ⟨⟨by simp [a₀], by simp [a₀]⟩, ?_⟩
    simp only [a₀]; cases hx : x 0 <;> simp [hx] at h3 ⊢ <;> exact h3

private lemma muxBitNet_eval_boolInd (K : Type) [Field K] (x : Fin 4 → Bool) :
    (muxBitNet K).eval x = boolInd K (x 3 == if x 0 then x 1 else x 2) := by
  rw [muxBitNet_eval, boolInd_eq_ite]; simp [beq_iff_eq]

/-- Trivalent equality-gate network on `2 * m + 1` bits `(a, b, res)` computing
`[res = decide (a = b)]`. -/
private def eqGateModNet (K : Type) [Field K] (m : ℕ) :
    AbstractModNet K (2 * m + 1) (Fin (m + 1) ⊕ Fin m) (Unit ⊕ Fin m ⊕ Fin m ⊕ Unit) where
  arity
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr (Sum.inl _)) => 3
    | Sum.inr (Sum.inr (Sum.inr ())) => 2
  net
    | Sum.inl () => pinNet K true
    | Sum.inr (Sum.inl _) => gate3Net K (· == ·)
    | Sum.inr (Sum.inr (Sum.inl _)) => gate3Net K (· && ·)
    | Sum.inr (Sum.inr (Sum.inr ())) => eqBitNet K
  triv i := by
    rcases i with ⟨⟩ | i | i | ⟨⟩
    · exact primNet_isTrivalent 1 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 2 (by omega) _
  wire
    | Sum.inl (), _ => Sum.inl (Sum.inl 0)
    | Sum.inr (Sum.inl i), ⟨0, _⟩ => Sum.inr ⟨i.1, by omega⟩
    | Sum.inr (Sum.inl i), ⟨1, _⟩ => Sum.inr ⟨m + i.1, by omega⟩
    | Sum.inr (Sum.inl i), ⟨2, _⟩ => Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨0, _⟩ => Sum.inl (Sum.inl i.castSucc)
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨1, _⟩ => Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨2, _⟩ => Sum.inl (Sum.inl i.succ)
    | Sum.inr (Sum.inr (Sum.inr ())), ⟨0, _⟩ => Sum.inl (Sum.inl (Fin.last m))
    | Sum.inr (Sum.inr (Sum.inr ())), ⟨1, _⟩ => Sum.inr ⟨2 * m, by omega⟩

private def eqGateNet (K : Type) [Field K] (m : ℕ) : TensorNet K (2 * m + 1) :=
  (eqGateModNet K m).compile

private lemma eqGateNet_isTrivalent (K : Type) [Field K] (m : ℕ) :
    (eqGateNet K m).isTrivalent :=
  (eqGateModNet K m).compile_isTrivalent

private lemma eqGateNet_size (K : Type) [Field K] (m : ℕ) :
    (eqGateNet K m).size ≤ 30 * (m + 1) := by
  have h := (eqGateModNet K m).compile_size
  have hsum : ∑ i : Unit ⊕ Fin m ⊕ Fin m ⊕ Unit, ((eqGateModNet K m).net i).size = 5 + 8 * m := by
    simp only [Fintype.sum_sum_type, eqGateModNet, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, Fintype.card_fin, smul_eq_mul, pinNet, gate3Net, eqBitNet, primNet_size]
    omega
  have hcard : Fintype.card (Fin (m + 1) ⊕ Fin m) = 2 * m + 1 := by
    simp; omega
  rw [hsum, hcard] at h
  exact h.trans (by omega)

private lemma eqGateNet_eval (K : Type) [Field K] (m : ℕ) (x : Fin (2 * m + 1) → Bool) :
    (eqGateNet K m).eval x =
      if x ⟨2 * m, by omega⟩ =
        decide ((fun i : Fin m => x ⟨i.1, by omega⟩) =
                (fun i : Fin m => x ⟨m + i.1, by omega⟩)) then 1 else 0 := by
  rw [eqGateNet, AbstractModNet.compile_eval, AbstractModNet.eval]
  let aVec : Fin m → Bool := fun i => x ⟨i.1, by omega⟩
  let bVec : Fin m → Bool := fun i => x ⟨m + i.1, by omega⟩
  let st₀ : Fin (m + 1) → Bool := fun j => decide (∀ i : Fin m, i.1 < j.1 → aVec i = bVec i)
  let eq₀ : Fin m → Bool := fun i => aVec i == bVec i
  let assign₀ : (Fin (m + 1) ⊕ Fin m) → Bool := Sum.elim st₀ eq₀
  refine sum_eq_unique_ite assign₀ fun assign => ?_
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, eqGateModNet,
    pinNet, gate3Net, eqBitNet, primNet_eval, Sum.elim_inl, Sum.elim_inr]
  simp only [prod_boolInd]
  simp only [boolInd_eq_ite]
  rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
  refine ite_one_zero_congr ?_
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨h0, heq, hstep, hfin⟩
    have heq' : ∀ i : Fin m, assign (Sum.inr i) = eq₀ i := heq
    have hst : ∀ j : Fin (m + 1), assign (Sum.inl j) = st₀ j := by
      intro j
      rcases j with ⟨n, hn⟩
      induction n with
      | zero => simpa [st₀] using h0
      | succ n ih =>
        have hprev := ih (by omega)
        have hs := hstep ⟨n, by omega⟩
        change assign (Sum.inl ⟨n + 1, hn⟩) =
          (assign (Sum.inl ⟨n, by omega⟩) && assign (Sum.inr ⟨n, by omega⟩)) at hs
        rw [hs, hprev, heq' ⟨n, by omega⟩]
        apply Bool.eq_iff_iff.mpr
        simp only [st₀, eq₀, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro ⟨h1, h2⟩ i hi
          by_cases hlt : i.1 < n
          · exact h1 i hlt
          · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext (show i.1 = n by omega)
            rw [hi_eq]; exact h2
        · intro hall
          exact ⟨fun i hi => hall i (by omega), hall ⟨n, by omega⟩ (show n < n + 1 by omega)⟩
    refine ⟨funext fun v => ?_, ?_⟩
    · cases v with
      | inl j => exact hst j
      | inr i => exact heq' i
    · have hlast := hst (Fin.last m)
      rw [← hfin, hlast]
      simp only [st₀, Fin.val_last, decide_eq_decide]
      constructor
      · intro h; funext i; exact h i i.2
      · intro h i _; exact congrFun h i
  · rintro ⟨rfl, hres⟩
    refine ⟨by simp [assign₀, st₀], fun i => rfl, fun i => ?_, ?_⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [assign₀, st₀, eq₀, Sum.elim_inl, Sum.elim_inr, Fin.val_succ, Fin.val_castSucc,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · intro hall
        exact ⟨fun j hj => hall j (by omega), hall i (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hlt : j.1 < i.1
        · exact h1 j hlt
        · have hjeq : j = i := Fin.ext (by omega)
          rw [hjeq]; exact h2
    · simp only [assign₀, st₀, Sum.elim_inl, Fin.val_last]
      rw [hres]
      simp only [decide_eq_decide]
      constructor
      · intro h; funext i; exact h i i.2
      · intro h i _; exact congrFun h i

/-- Trivalent strict-less-than network on `2 * m + 1` bits `(a, b, res)` computing
`[res = decide (bitsToNat a < bitsToNat b)]`. -/
private def ltGateModNet (K : Type) [Field K] (m : ℕ) :
    AbstractModNet K (2 * m + 1) (Fin (m + 1) ⊕ (Fin m × Fin 3))
      (Unit ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Unit) where
  arity
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr (Sum.inl _)) => 3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => 2
  net
    | Sum.inl () => pinNet K false
    | Sum.inr (Sum.inl _) => gate3Net K (fun a b => !a && b)
    | Sum.inr (Sum.inr (Sum.inl _)) => gate3Net K (· == ·)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => gate3Net K (· && ·)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => gate3Net K (· || ·)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => eqBitNet K
  triv i := by
    rcases i with ⟨⟩ | i | i | i | i | ⟨⟩
    · exact primNet_isTrivalent 1 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 2 (by omega) _
  wire
    | Sum.inl (), _ => Sum.inl (Sum.inl 0)
    | Sum.inr (Sum.inl i), ⟨0, _⟩ => Sum.inr ⟨i.1, by omega⟩
    | Sum.inr (Sum.inl i), ⟨1, _⟩ => Sum.inr ⟨m + i.1, by omega⟩
    | Sum.inr (Sum.inl i), ⟨2, _⟩ => Sum.inl (Sum.inr (i, ⟨0, by omega⟩))
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨0, _⟩ => Sum.inr ⟨i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨1, _⟩ => Sum.inr ⟨m + i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨2, _⟩ => Sum.inl (Sum.inr (i, ⟨1, by omega⟩))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), ⟨0, _⟩ => Sum.inl (Sum.inr (i, ⟨1, by omega⟩))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), ⟨1, _⟩ => Sum.inl (Sum.inl i.castSucc)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), ⟨2, _⟩ => Sum.inl (Sum.inr (i, ⟨2, by omega⟩))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))), ⟨0, _⟩ =>
        Sum.inl (Sum.inr (i, ⟨0, by omega⟩))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))), ⟨1, _⟩ =>
        Sum.inl (Sum.inr (i, ⟨2, by omega⟩))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))), ⟨2, _⟩ => Sum.inl (Sum.inl i.succ)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))), ⟨0, _⟩ => Sum.inl (Sum.inl (Fin.last m))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))), ⟨1, _⟩ => Sum.inr ⟨2 * m, by omega⟩

private def ltGateNet (K : Type) [Field K] (m : ℕ) : TensorNet K (2 * m + 1) :=
  (ltGateModNet K m).compile

private lemma ltGateNet_isTrivalent (K : Type) [Field K] (m : ℕ) :
    (ltGateNet K m).isTrivalent :=
  (ltGateModNet K m).compile_isTrivalent

private lemma ltGateNet_size (K : Type) [Field K] (m : ℕ) :
    (ltGateNet K m).size ≤ 60 * (m + 1) := by
  have h := (ltGateModNet K m).compile_size
  have hsum : ∑ i : Unit ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Unit,
      ((ltGateModNet K m).net i).size = 5 + 16 * m := by
    simp only [Fintype.sum_sum_type, ltGateModNet, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, Fintype.card_fin, smul_eq_mul, pinNet, gate3Net, eqBitNet, primNet_size]
    omega
  have hcard : Fintype.card (Fin (m + 1) ⊕ (Fin m × Fin 3)) = 4 * m + 1 := by
    simp; omega
  rw [hsum, hcard] at h
  exact h.trans (by omega)

private lemma ltGateNet_eval (K : Type) [Field K] (m : ℕ) (x : Fin (2 * m + 1) → Bool) :
    (ltGateNet K m).eval x =
      if x ⟨2 * m, by omega⟩ =
        decide (bitsToNat (fun i : Fin m => x ⟨i.1, by omega⟩) <
                bitsToNat (fun i : Fin m => x ⟨m + i.1, by omega⟩)) then 1 else 0 := by
  rw [ltGateNet, AbstractModNet.compile_eval, AbstractModNet.eval]
  let aVec : Fin m → Bool := fun i => x ⟨i.1, by omega⟩
  let bVec : Fin m → Bool := fun i => x ⟨m + i.1, by omega⟩
  let prefA (j : Fin (m + 1)) : Fin j.1 → Bool := fun i => aVec ⟨i.1, by omega⟩
  let prefB (j : Fin (m + 1)) : Fin j.1 → Bool := fun i => bVec ⟨i.1, by omega⟩
  let st₀ : Fin (m + 1) → Bool := fun j => decide (bitsToNat (prefA j) < bitsToNat (prefB j))
  let aux₀ : Fin m × Fin 3 → Bool := fun ⟨i, k⟩ =>
    match k.1 with
    | 0 => !aVec i && bVec i
    | 1 => aVec i == bVec i
    | _ => (aVec i == bVec i) && st₀ i.castSucc
  let assign₀ : (Fin (m + 1) ⊕ (Fin m × Fin 3)) → Bool := Sum.elim st₀ aux₀
  have hstep₀ : ∀ i : Fin m,
      st₀ i.succ = ((!aVec i && bVec i) || ((aVec i == bVec i) && st₀ i.castSucc)) := by
    intro i
    have h := bitsToNat_lt_step (prefA i.succ) (prefB i.succ)
    simpa [st₀, prefA, prefB] using h
  refine sum_eq_unique_ite assign₀ fun assign => ?_
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, ltGateModNet,
    pinNet, gate3Net, eqBitNet, primNet_eval, Sum.elim_inl, Sum.elim_inr]
  simp only [prod_boolInd]
  simp only [boolInd_eq_ite]
  rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
  refine ite_one_zero_congr ?_
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨h0, ht, hs, hu, hnext, hfin⟩
    have hst : ∀ j : Fin (m + 1), assign (Sum.inl j) = st₀ j := by
      intro j
      rcases j with ⟨n, hn⟩
      induction n with
      | zero =>
        simp only [st₀, bitsToNat_zero, lt_self_iff_false, decide_false]
        exact h0
      | succ n ih =>
        have hprev := ih (by omega)
        let i : Fin m := ⟨n, by omega⟩
        have hni := hnext i
        have hti := ht i
        have hsi := hs i
        have hui := hu i
        change assign (Sum.inl i.succ) = st₀ i.succ
        rw [hni, hti, hui, hsi, hstep₀ i]
        change (!aVec i && bVec i || (aVec i == bVec i) && assign (Sum.inl ⟨n, by omega⟩)) = _
        rw [hprev]
        rfl
    refine ⟨funext fun v => ?_, ?_⟩
    · rcases v with j | ⟨i, k⟩
      · exact hst j
      · fin_cases k
        · exact ht i
        · exact hs i
        · simp only [assign₀, aux₀, Sum.elim_inr]
          rw [hu i, hs i, hst i.castSucc]
    · rw [← hfin, hst (Fin.last m)]
      simp [st₀, prefA, prefB, aVec, bVec]
  · rintro ⟨rfl, hres⟩
    have hst0 : st₀ 0 = false := by
      simp only [st₀, decide_eq_false_iff_not, not_lt]
      have hA : bitsToNat (prefA 0) = 0 := by
        unfold bitsToNat; refine Finset.sum_eq_zero fun i _ => absurd i.2 (by simp)
      have hB : bitsToNat (prefB 0) = 0 := by
        unfold bitsToNat; refine Finset.sum_eq_zero fun i _ => absurd i.2 (by simp)
      rw [hA, hB]
    refine ⟨by simpa [assign₀] using hst0, fun i => rfl, fun i => rfl,
      fun i => rfl, fun i => hstep₀ i, ?_⟩
    simpa [assign₀, st₀, prefA, prefB, aVec, bVec] using hres.symm

/-- Trivalent ripple-carry increment-or-reset network on `1 + 2 * m` bits `(isReset, a, out)`:
enforces `out = if isReset then 0 else (a + 1) mod 2^m`. -/
private def incOrResetModNet (K : Type) [Field K] (m : ℕ) :
    AbstractModNet K (1 + 2 * m) (Fin (m + 1) ⊕ Fin m) (Unit ⊕ Fin m ⊕ Fin m ⊕ Fin m) where
  arity
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr (Sum.inl _)) => 3
    | Sum.inr (Sum.inr (Sum.inr _)) => 3
  net
    | Sum.inl () => pinNet K true
    | Sum.inr (Sum.inl _) => gate3Net K xor
    | Sum.inr (Sum.inr (Sum.inl _)) => gate3Net K (· && ·)
    | Sum.inr (Sum.inr (Sum.inr _)) => gate3Net K (fun r v => !r && v)
  triv i := by
    rcases i with ⟨⟩ | i | i | i
    · exact primNet_isTrivalent 1 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
  wire
    | Sum.inl (), _ => Sum.inl (Sum.inl 0)
    | Sum.inr (Sum.inl i), ⟨0, _⟩ => Sum.inr ⟨1 + i.1, by omega⟩
    | Sum.inr (Sum.inl i), ⟨1, _⟩ => Sum.inl (Sum.inl i.castSucc)
    | Sum.inr (Sum.inl i), ⟨2, _⟩ => Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨0, _⟩ => Sum.inr ⟨1 + i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨1, _⟩ => Sum.inl (Sum.inl i.castSucc)
    | Sum.inr (Sum.inr (Sum.inl i)), ⟨2, _⟩ => Sum.inl (Sum.inl i.succ)
    | Sum.inr (Sum.inr (Sum.inr i)), ⟨0, _⟩ => Sum.inr ⟨0, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr i)), ⟨1, _⟩ => Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr (Sum.inr i)), ⟨2, _⟩ => Sum.inr ⟨1 + m + i.1, by omega⟩

private def incOrResetNet (K : Type) [Field K] (m : ℕ) : TensorNet K (1 + 2 * m) :=
  (incOrResetModNet K m).compile

private lemma incOrResetNet_isTrivalent (K : Type) [Field K] (m : ℕ) :
    (incOrResetNet K m).isTrivalent :=
  (incOrResetModNet K m).compile_isTrivalent

private lemma incOrResetNet_size (K : Type) [Field K] (m : ℕ) :
    (incOrResetNet K m).size ≤ 50 * (m + 1) := by
  have h := (incOrResetModNet K m).compile_size
  have hsum : ∑ i : Unit ⊕ Fin m ⊕ Fin m ⊕ Fin m, ((incOrResetModNet K m).net i).size = 2 + 12 * m := by
    simp only [Fintype.sum_sum_type, incOrResetModNet, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, Fintype.card_fin, smul_eq_mul, pinNet, gate3Net, primNet_size]
    omega
  have hcard : Fintype.card (Fin (m + 1) ⊕ Fin m) = 2 * m + 1 := by
    simp; omega
  rw [hsum, hcard] at h
  exact h.trans (by omega)

private lemma incOrResetNet_eval (K : Type) [Field K] (m : ℕ) (x : Fin (1 + 2 * m) → Bool) :
    (incOrResetNet K m).eval x =
      if (fun i : Fin m => x ⟨1 + m + i.1, by omega⟩) =
        (if x 0 then (fun _ => false)
         else natToBits m ((bitsToNat (fun i : Fin m => x ⟨1 + i.1, by omega⟩) + 1) % 2 ^ m)) then
        1 else 0 := by
  rw [incOrResetNet, AbstractModNet.compile_eval, AbstractModNet.eval]
  let aVec : Fin m → Bool := fun i => x ⟨1 + i.1, by omega⟩
  let outVec : Fin m → Bool := fun i => x ⟨1 + m + i.1, by omega⟩
  let car₀ : Fin (m + 1) → Bool := fun j => decide (∀ i : Fin m, i.1 < j.1 → aVec i = true)
  let inc₀ : Fin m → Bool := fun i => xor (aVec i) (car₀ i.castSucc)
  let assign₀ : (Fin (m + 1) ⊕ Fin m) → Bool := Sum.elim car₀ inc₀
  have hinc_eq : inc₀ = natToBits m ((bitsToNat aVec + 1) % 2 ^ m) := by
    rw [bitsToNat_add_one_mod]
    funext i; rfl
  refine sum_eq_unique_ite assign₀ fun assign => ?_
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, incOrResetModNet,
    pinNet, gate3Net, primNet_eval, Sum.elim_inl, Sum.elim_inr]
  simp only [prod_boolInd]
  simp only [boolInd_eq_ite]
  rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
  refine ite_one_zero_congr ?_
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨h0, hinc, hcar, hout⟩
    have hcar' : ∀ j : Fin (m + 1), assign (Sum.inl j) = car₀ j := by
      intro j
      rcases j with ⟨n, hn⟩
      induction n with
      | zero => simpa [car₀] using h0
      | succ n ih =>
        have hprev := ih (by omega)
        have hc := hcar ⟨n, by omega⟩
        change assign (Sum.inl ⟨n + 1, hn⟩) = (aVec ⟨n, by omega⟩ && assign (Sum.inl ⟨n, by omega⟩)) at hc
        rw [hc, hprev]
        apply Bool.eq_iff_iff.mpr
        simp only [car₀, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩ i hi
          by_cases hlt : i.1 < n
          · exact h2 i hlt
          · have : i = ⟨n, by omega⟩ := Fin.ext (show i.1 = n by omega)
            rw [this]; exact h1
        · intro hall
          exact ⟨hall ⟨n, by omega⟩ (show n < n + 1 by omega), fun i hi => hall i (by omega)⟩
    have hinc' : ∀ i : Fin m, assign (Sum.inr i) = inc₀ i := by
      intro i
      rw [hinc i, hcar' i.castSucc]
    refine ⟨funext fun v => ?_, ?_⟩
    · cases v with
      | inl j => exact hcar' j
      | inr i => exact hinc' i
    · rw [← hinc_eq]
      funext i
      have hi := hout i
      rw [hinc' i] at hi
      cases hx0 : x 0 <;> simpa [outVec, hx0] using hi
  · rintro ⟨rfl, hout⟩
    refine ⟨by simp [assign₀, car₀], fun i => rfl, fun i => ?_, fun i => ?_⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [assign₀, car₀, Sum.elim_inl, Fin.val_succ, Fin.val_castSucc,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro hall
        exact ⟨hall i (by omega), fun j hj => hall j (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hlt : j.1 < i.1
        · exact h2 j hlt
        · have : j = i := Fin.ext (by omega)
          rw [this]; exact h1
    · have hi := congrFun hout i
      rw [← hinc_eq] at hi
      cases hx0 : x 0 <;> simpa [outVec, assign₀, hx0] using hi

/-- Trivalent ripple-carry increment-or-keep network on `1 + 2 * m` bits `(en, a, out)`:
enforces `out = if en then (a + 1) mod 2^m else a`. -/
private def incOrKeepModNet (K : Type) [Field K] (m : ℕ) :
    AbstractModNet K (1 + 2 * m) (Fin (m + 1)) (Unit ⊕ Fin m ⊕ Fin m) where
  arity
    | Sum.inl () => 2
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr _) => 3
  net
    | Sum.inl () => eqBitNet K
    | Sum.inr (Sum.inl _) => gate3Net K xor
    | Sum.inr (Sum.inr _) => gate3Net K (· && ·)
  triv i := by
    rcases i with ⟨⟩ | i | i
    · exact primNet_isTrivalent 2 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
  wire
    | Sum.inl (), ⟨0, _⟩ => Sum.inl 0
    | Sum.inl (), ⟨1, _⟩ => Sum.inr ⟨0, by omega⟩
    | Sum.inr (Sum.inl i), ⟨0, _⟩ => Sum.inr ⟨1 + i.1, by omega⟩
    | Sum.inr (Sum.inl i), ⟨1, _⟩ => Sum.inl i.castSucc
    | Sum.inr (Sum.inl i), ⟨2, _⟩ => Sum.inr ⟨1 + m + i.1, by omega⟩
    | Sum.inr (Sum.inr i), ⟨0, _⟩ => Sum.inr ⟨1 + i.1, by omega⟩
    | Sum.inr (Sum.inr i), ⟨1, _⟩ => Sum.inl i.castSucc
    | Sum.inr (Sum.inr i), ⟨2, _⟩ => Sum.inl i.succ

private def incOrKeepNet (K : Type) [Field K] (m : ℕ) : TensorNet K (1 + 2 * m) :=
  (incOrKeepModNet K m).compile

private lemma incOrKeepNet_isTrivalent (K : Type) [Field K] (m : ℕ) :
    (incOrKeepNet K m).isTrivalent :=
  (incOrKeepModNet K m).compile_isTrivalent

private lemma incOrKeepNet_size (K : Type) [Field K] (m : ℕ) :
    (incOrKeepNet K m).size ≤ 40 * (m + 1) := by
  have h := (incOrKeepModNet K m).compile_size
  have hsum : ∑ i : Unit ⊕ Fin m ⊕ Fin m, ((incOrKeepModNet K m).net i).size = 3 + 8 * m := by
    simp only [Fintype.sum_sum_type, incOrKeepModNet, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, Fintype.card_fin, smul_eq_mul, eqBitNet, gate3Net, primNet_size]
    omega
  have hcard : Fintype.card (Fin (m + 1)) = m + 1 := by simp
  rw [hsum, hcard] at h
  exact h.trans (by omega)

private lemma incOrKeepNet_eval (K : Type) [Field K] (m : ℕ) (x : Fin (1 + 2 * m) → Bool) :
    (incOrKeepNet K m).eval x =
      if (fun i : Fin m => x ⟨1 + m + i.1, by omega⟩) =
        (if x 0 then natToBits m ((bitsToNat (fun i : Fin m => x ⟨1 + i.1, by omega⟩) + 1) % 2 ^ m)
         else (fun i : Fin m => x ⟨1 + i.1, by omega⟩)) then
        1 else 0 := by
  rw [incOrKeepNet, AbstractModNet.compile_eval, AbstractModNet.eval]
  let aVec : Fin m → Bool := fun i => x ⟨1 + i.1, by omega⟩
  let outVec : Fin m → Bool := fun i => x ⟨1 + m + i.1, by omega⟩
  let car₀ : Fin (m + 1) → Bool := fun j =>
    x 0 && decide (∀ i : Fin m, i.1 < j.1 → aVec i = true)
  refine sum_eq_unique_ite car₀ fun car => ?_
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, incOrKeepModNet,
    eqBitNet, gate3Net, primNet_eval, Sum.elim_inl, Sum.elim_inr]
  simp only [prod_boolInd]
  simp only [boolInd_eq_ite]
  rw [mul_ite_one_zero, mul_ite_one_zero]
  refine ite_one_zero_congr ?_
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨h0, hout, hcar⟩
    have hcar' : ∀ j : Fin (m + 1), car j = car₀ j := by
      intro j
      rcases j with ⟨n, hn⟩
      induction n with
      | zero => simpa [car₀] using h0
      | succ n ih =>
        have hprev := ih (by omega)
        have hc := hcar ⟨n, by omega⟩
        change car ⟨n + 1, hn⟩ = (aVec ⟨n, by omega⟩ && car ⟨n, by omega⟩) at hc
        rw [hc, hprev]
        cases hx0 : x 0
        · simp [car₀, hx0]
        · apply Bool.eq_iff_iff.mpr
          simp only [car₀, hx0, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩ i hi
            by_cases hlt : i.1 < n
            · exact h2 i hlt
            · have : i = ⟨n, by omega⟩ := Fin.ext (show i.1 = n by omega)
              rw [this]; exact h1
          · intro hall
            exact ⟨hall ⟨n, by omega⟩ (show n < n + 1 by omega), fun i hi => hall i (by omega)⟩
    refine ⟨funext hcar', ?_⟩
    funext i
    have hi := hout i
    rw [hcar' i.castSucc] at hi
    cases hx0 : x 0
    · simpa [outVec, car₀, hx0] using hi
    · rw [bitsToNat_add_one_mod]
      simpa [outVec, car₀, hx0] using hi
  · rintro ⟨rfl, hout⟩
    refine ⟨by simp [car₀], fun i => ?_, fun i => ?_⟩
    · have hi := congrFun hout i
      cases hx0 : x 0
      · simpa [outVec, car₀, hx0] using hi
      · rw [bitsToNat_add_one_mod] at hi
        simpa [outVec, car₀, hx0] using hi
    · cases hx0 : x 0
      · simp [car₀, hx0]
      · apply Bool.eq_iff_iff.mpr
        simp only [car₀, hx0, Bool.true_and, Fin.val_succ, Fin.val_castSucc,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro hall
          exact ⟨hall i (by omega), fun j hj => hall j (by omega)⟩
        · rintro ⟨h1, h2⟩ j hj
          by_cases hlt : j.1 < i.1
          · exact h2 j hlt
          · have : j = i := Fin.ext (by omega)
            rw [this]; exact h1

/-! ## Section 4: `Tag` nonemptiness, padding, and `Sort`-from-`Tag` reduction -/

/-- Wire helpers for `tagNaiveModNet`. -/
private def tagNaiveWireEq (h w : ℕ) (p : Fin (2 ^ h) × Fin (2 ^ h)) (q : Fin (2 * h + 1)) :
    ((Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin h) ⊕
      (Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin (2 ^ h))) ⊕
      Fin (2 ^ h * (h + 2 * w)) :=
  if hq : q.1 < h then
    Sum.inr (finProdFinEquiv (p.1, ⟨q.1, by omega⟩))
  else if hq2 : q.1 < 2 * h then
    Sum.inr (finProdFinEquiv (p.2, ⟨q.1 - h, by omega⟩))
  else Sum.inl (Sum.inl p)

private def tagNaiveWireIsTag (h w : ℕ) (p : Fin (2 ^ h) × Fin (2 ^ h)) (q : Fin (2 * h + 1)) :
    ((Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin h) ⊕
      (Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin (2 ^ h))) ⊕
      Fin (2 ^ h * (h + 2 * w)) :=
  if hq : q.1 < h then
    Sum.inr (finProdFinEquiv (p.1, ⟨q.1, by omega⟩))
  else if hq2 : q.1 < 2 * h then
    Sum.inl (Sum.inr (Sum.inl (p.2, ⟨q.1 - h, by omega⟩)))
  else Sum.inl (Sum.inr (Sum.inr (Sum.inl p)))

private def tagNaiveWirePay (h w : ℕ) (p : Fin (2 ^ h) × Fin (2 ^ h)) (q : Fin (2 * w + 1)) :
    ((Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin h) ⊕
      (Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin (2 ^ h))) ⊕
      Fin (2 ^ h * (h + 2 * w)) :=
  if hq : q.1 < w then
    Sum.inr (finProdFinEquiv (p.1, ⟨h + q.1, by omega⟩))
  else if hq2 : q.1 < 2 * w then
    Sum.inr (finProdFinEquiv (p.2, ⟨h + w + (q.1 - w), by omega⟩))
  else Sum.inl (Sum.inr (Sum.inr (Sum.inr p)))

/-- Explicit (naive) trivalent network for `tagFun k h w`, proving `netVol`'s set is nonempty. -/
private def tagNaiveModNet (k : Type) [Field k] (h w : ℕ) :
    AbstractModNet k (2 ^ h * (h + 2 * w))
      ((Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin h) ⊕
        (Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin (2 ^ h)))
      ((Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin (2 ^ h)) ⊕
        (Fin (2 ^ h) × Fin h) ⊕ (Fin (2 ^ h) × Fin (2 ^ h)) ⊕
        (Fin (2 ^ h) × Fin (2 ^ h)) ⊕ (Fin (2 ^ h) × Fin (2 ^ h))) where
  arity
    | Sum.inl _ => 2 * h + 1
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2 * h + 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 2 * w + 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 2
  net
    | Sum.inl _ => eqGateNet k h
    | Sum.inr (Sum.inl ⟨i, i'⟩) => pinNet k (decide (i = i'))
    | Sum.inr (Sum.inr (Sum.inl ⟨j, b⟩)) => pinNet k (natToBits h j.1 b)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => eqGateNet k h
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => eqGateNet k w
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => pred2Net k (fun a b => !a || b)
  triv m := by
    rcases m with _ | _ | _ | _ | _ | _
    · exact eqGateNet_isTrivalent k h
    · exact primNet_isTrivalent 1 (by omega) _
    · exact primNet_isTrivalent 1 (by omega) _
    · exact eqGateNet_isTrivalent k h
    · exact eqGateNet_isTrivalent k w
    · exact primNet_isTrivalent 2 (by omega) _
  wire
    | Sum.inl p, q => tagNaiveWireEq h w p q
    | Sum.inr (Sum.inl p), _ => Sum.inl (Sum.inl p)
    | Sum.inr (Sum.inr (Sum.inl p)), _ => Sum.inl (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), q => tagNaiveWireIsTag h w p q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))), q => tagNaiveWirePay h w p q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))), ⟨0, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl p)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))), ⟨1, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inr p)))

private lemma tagFun_nonempty (k : Type) [Field k] (h w : ℕ) :
    ∃ N : TensorNet k (2 ^ h * (h + 2 * w)), N.isTrivalent ∧ N.eval = tagFun k h w := by
  refine ⟨(tagNaiveModNet k h w).compile, (tagNaiveModNet k h w).compile_isTrivalent, ?_⟩
  rw [AbstractModNet.compile_eval]
  funext input
  rw [AbstractModNet.eval]
  let tagBits (i : Fin (2 ^ h)) : Fin h → Bool :=
    fun b => input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
  let tag (i : Fin (2 ^ h)) : Fin (2 ^ h) := ⟨bitsToNat (tagBits i), bitsToNat_lt _⟩
  let srcPay (i : Fin (2 ^ h)) : Fin w → Bool :=
    fun b => input (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))
  let dstPay (j : Fin (2 ^ h)) : Fin w → Bool :=
    fun b => input (finProdFinEquiv (j, ⟨h + w + b.1, by omega⟩))
  let eqTag₀ : Fin (2 ^ h) × Fin (2 ^ h) → Bool := fun p => decide (tagBits p.1 = tagBits p.2)
  let const₀ : Fin (2 ^ h) × Fin h → Bool := fun p => natToBits h p.1.1 p.2
  let isTag₀ : Fin (2 ^ h) × Fin (2 ^ h) → Bool :=
    fun p => decide (tagBits p.1 = natToBits h p.2.1)
  let samePay₀ : Fin (2 ^ h) × Fin (2 ^ h) → Bool := fun p => decide (srcPay p.1 = dstPay p.2)
  let assign₀ := Sum.elim eqTag₀ (Sum.elim const₀ (Sum.elim isTag₀ samePay₀))
  unfold tagFun
  dsimp only
  refine sum_eq_unique_ite assign₀ fun assign => ?_
  have h1 : ∀ p : Fin (2 ^ h) × Fin (2 ^ h),
      (eqGateNet k h).eval (fun q => Sum.elim assign input (tagNaiveWireEq h w p q)) =
      if assign (Sum.inl p) = eqTag₀ p then 1 else 0 := by
    intro p
    rw [eqGateNet_eval]
    refine ite_one_zero_congr ?_
    have hRes : Sum.elim assign input (tagNaiveWireEq h w p ⟨2 * h, by omega⟩) =
        assign (Sum.inl p) := by
      simp [tagNaiveWireEq, show ¬ (2 * h < h) by omega]
    have hL : (fun b : Fin h => Sum.elim assign input
        (tagNaiveWireEq h w p ⟨b.1, by omega⟩)) = tagBits p.1 := by
      funext b; simp [tagNaiveWireEq, b.2, tagBits]
    have hR : (fun b : Fin h => Sum.elim assign input
        (tagNaiveWireEq h w p ⟨h + b.1, by omega⟩)) = tagBits p.2 := by
      funext b
      simp [tagNaiveWireEq, show ¬ (h + b.1 < h) by omega, show h + b.1 < 2 * h by omega, tagBits]
    rw [hRes, hL, hR]
  have h4 : ∀ p : Fin (2 ^ h) × Fin (2 ^ h),
      (eqGateNet k h).eval (fun q => Sum.elim assign input (tagNaiveWireIsTag h w p q)) =
      if assign (Sum.inr (Sum.inr (Sum.inl p))) =
          decide (tagBits p.1 = fun b : Fin h => assign (Sum.inr (Sum.inl (p.2, b)))) then 1 else 0 := by
    intro p
    rw [eqGateNet_eval]
    refine ite_one_zero_congr ?_
    have hRes : Sum.elim assign input (tagNaiveWireIsTag h w p ⟨2 * h, by omega⟩) =
        assign (Sum.inr (Sum.inr (Sum.inl p))) := by
      simp [tagNaiveWireIsTag, show ¬ (2 * h < h) by omega]
    have hL : (fun b : Fin h => Sum.elim assign input
        (tagNaiveWireIsTag h w p ⟨b.1, by omega⟩)) = tagBits p.1 := by
      funext b; simp [tagNaiveWireIsTag, b.2, tagBits]
    have hR : (fun b : Fin h => Sum.elim assign input
        (tagNaiveWireIsTag h w p ⟨h + b.1, by omega⟩)) =
        fun b : Fin h => assign (Sum.inr (Sum.inl (p.2, b))) := by
      funext b
      simp [tagNaiveWireIsTag, show ¬ (h + b.1 < h) by omega, show h + b.1 < 2 * h by omega]
    rw [hRes, hL, hR]
  have h5 : ∀ p : Fin (2 ^ h) × Fin (2 ^ h),
      (eqGateNet k w).eval (fun q => Sum.elim assign input (tagNaiveWirePay h w p q)) =
      if assign (Sum.inr (Sum.inr (Sum.inr p))) = samePay₀ p then 1 else 0 := by
    intro p
    rw [eqGateNet_eval]
    refine ite_one_zero_congr ?_
    have hRes : Sum.elim assign input (tagNaiveWirePay h w p ⟨2 * w, by omega⟩) =
        assign (Sum.inr (Sum.inr (Sum.inr p))) := by
      simp [tagNaiveWirePay, show ¬ (2 * w < w) by omega]
    have hL : (fun b : Fin w => Sum.elim assign input
        (tagNaiveWirePay h w p ⟨b.1, by omega⟩)) = srcPay p.1 := by
      funext b; simp [tagNaiveWirePay, b.2, srcPay]
    have hR : (fun b : Fin w => Sum.elim assign input
        (tagNaiveWirePay h w p ⟨w + b.1, by omega⟩)) = dstPay p.2 := by
      funext b
      simp [tagNaiveWirePay, show ¬ (w + b.1 < w) by omega, show w + b.1 < 2 * w by omega, dstPay]
    rw [hRes, hL, hR]
  simp only [Fintype.prod_sum_type, tagNaiveModNet]
  simp_rw [h1, h4, h5]
  simp only [pinNet, pred2Net, primNet_eval, Sum.elim_inl]
  simp only [prod_boolInd, prod_ite_one_zero]
  rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
  refine ite_one_zero_congr ?_
  simp only [beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hEq, hInj, hConst, hIsTag, hPay, hImp⟩
    have hC : ∀ p : Fin (2 ^ h) × Fin h, assign (Sum.inr (Sum.inl p)) = const₀ p := hConst
    have hIT : ∀ p : Fin (2 ^ h) × Fin (2 ^ h), assign (Sum.inr (Sum.inr (Sum.inl p))) = isTag₀ p := by
      intro p; rw [hIsTag p]; congr 2; funext b; exact hC (p.2, b)
    have hAss : assign = assign₀ := by
      funext v
      rcases v with p | p | p | p
      · exact hEq p
      · exact hC p
      · exact hIT p
      · exact hPay p
    refine ⟨hAss, ?_, ?_⟩
    · refine (Finite.injective_iff_bijective).mp fun i i' hii' => ?_
      have htb : tagBits i = tagBits i' := bitsToNat_injective (congrArg Fin.val hii')
      have hpin := hInj (i, i')
      rw [hEq (i, i')] at hpin
      simp only [eqTag₀, htb, decide_true] at hpin
      exact of_decide_eq_true hpin.symm
    · intro i
      have hpi := hImp (i, tag i)
      rw [hIT (i, tag i), hPay (i, tag i)] at hpi
      have htrue : isTag₀ (i, tag i) = true := by
        simp only [isTag₀, tag, decide_eq_true_eq]
        exact (natToBits_bitsToNat (tagBits i)).symm
      rw [htrue] at hpi
      rcases hpi with hbad | hgood
      · exact Bool.noConfusion hbad
      · exact (of_decide_eq_true hgood).symm
  · rintro ⟨rfl, hbij, hdst⟩
    refine ⟨fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    · intro ⟨i, i'⟩
      simp only [assign₀, eqTag₀, Sum.elim_inl, decide_eq_decide]
      constructor
      · intro htb
        exact hbij.injective (Fin.ext (congrArg bitsToNat htb))
      · rintro rfl; rfl
    · intro ⟨i, j⟩
      simp only [assign₀, isTag₀, samePay₀, Sum.elim_inr, Sum.elim_inl]
      by_cases hij : tag i = j
      · right
        rw [decide_eq_true_eq, ← hij]
        exact (hdst i).symm
      · left
        rw [decide_eq_false_iff_not]
        intro htb
        apply hij
        apply Fin.ext
        have := congrArg bitsToNat htb
        rw [bitsToNat_natToBits j.2] at this
        exact this

private lemma tagFun_optimal (k : Type) [Field k] (h w : ℕ) :
    ∃ N : TensorNet k (2 ^ h * (h + 2 * w)),
      N.isTrivalent ∧ N.eval = tagFun k h w ∧ N.size = netVol k (tagFun k h w) :=
  netVol_exists_optimal (tagFun_nonempty k h w)

/-- Padding `Tag(h, w)` up to `w₁ ≥ w` costs at most `3 * vol(Tag(h, w₁)) + O(2^h * (h + w₁))`. -/
private lemma tagFun_pad_le (k : Type) [Field k] (h w w₁ : ℕ) (hw : w ≤ w₁) :
    netVol k (tagFun k h w) ≤ 3 * netVol k (tagFun k h w₁) + 20 * 2 ^ h * (h + w₁ + 1) := by
  obtain ⟨N₁, hN₁triv, hN₁eval, hN₁size⟩ := tagFun_optimal k h w₁
  let wirePadAux (i : Fin (2 ^ h)) (b : Fin (h + 2 * w₁)) :
      (Fin (2 ^ h) × Fin (w₁ - w) × Fin 2) ⊕ Fin (2 ^ h * (h + 2 * w)) :=
    if hb1 : b.1 < h then
      Sum.inr (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    else if hb2 : b.1 < h + w then
      Sum.inr (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    else if hb3 : b.1 < h + w₁ then
      Sum.inl (i, ⟨b.1 - (h + w), by omega⟩, ⟨0, by omega⟩)
    else if hb4 : b.1 < h + w₁ + w then
      Sum.inr (finProdFinEquiv (i, ⟨h + w + (b.1 - (h + w₁)), by omega⟩))
    else
      Sum.inl (i, ⟨b.1 - (h + w₁ + w), by omega⟩, ⟨1, by omega⟩)
  let M : AbstractModNet k (2 ^ h * (h + 2 * w))
      (Fin (2 ^ h) × Fin (w₁ - w) × Fin 2)
      (Unit ⊕ (Fin (2 ^ h) × Fin (w₁ - w) × Fin 2)) :=
    { arity
        | Sum.inl () => 2 ^ h * (h + 2 * w₁)
        | Sum.inr _ => 1
      net
        | Sum.inl () => N₁
        | Sum.inr _ => pinNet k false
      triv
        | Sum.inl () => hN₁triv
        | Sum.inr _ => primNet_isTrivalent 1 (by omega) _
      wire
        | Sum.inl (), q =>
          let ij := finProdFinEquiv.symm q
          wirePadAux ij.1 ij.2
        | Sum.inr p, _ => Sum.inl p }
  have heval : M.eval = tagFun k h w := by
    funext input
    let assign₀ : Fin (2 ^ h) × Fin (w₁ - w) × Fin 2 → Bool := fun _ => false
    have hsum : M.eval input =
        N₁.eval (fun q => Sum.elim assign₀ input (M.wire (Sum.inl ()) q)) := by
      rw [AbstractModNet.eval]
      rw [sum_eq_single_univ assign₀]
      · simp only [Fintype.prod_sum_type, Fintype.prod_unique, M, pinNet, primNet_eval,
          Sum.elim_inl, assign₀, beq_self_eq_true, boolInd, Finset.prod_const_one, mul_one]
      · intro assign hne
        simp only [Fintype.prod_sum_type, Fintype.prod_unique, M, pinNet, primNet_eval,
          Sum.elim_inl, prod_boolInd]
        have hnot : ¬ (∀ x : Fin (2 ^ h) × Fin (w₁ - w) × Fin 2, (assign x == false) = true) := by
          intro hall
          apply hne
          funext x
          exact beq_iff_eq.mp (hall x)
        rw [if_neg hnot, mul_zero]
    rw [hsum, hN₁eval]
    unfold tagFun
    dsimp only
    refine ite_one_zero_congr ?_
    have htag : ∀ i : Fin (2 ^ h),
        (fun b : Fin h => Sum.elim assign₀ input
          (M.wire (Sum.inl ()) (finProdFinEquiv (i, ⟨b.1, by omega⟩)))) =
        fun b : Fin h => input (finProdFinEquiv (i, ⟨b.1, by omega⟩)) := by
      intro i; funext b
      dsimp only [M]
      rw [Equiv.symm_apply_apply]
      simp [wirePadAux, b.2]
    have hsrc : ∀ i : Fin (2 ^ h), ∀ b : Fin w₁,
        Sum.elim assign₀ input
          (M.wire (Sum.inl ()) (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))) =
        if hb : b.1 < w then input (finProdFinEquiv (i, ⟨h + b.1, by omega⟩)) else false := by
      intro i b
      dsimp only [M]
      rw [Equiv.symm_apply_apply]
      simp only [wirePadAux, show ¬ (h + b.1 < h) by omega, ↓reduceDIte]
      by_cases hb : b.1 < w
      · simp [hb, show h + b.1 < h + w by omega]
      · simp [hb, show ¬ (h + b.1 < h + w) by omega, show h + b.1 < h + w₁ by omega, assign₀]
    have hdst : ∀ j : Fin (2 ^ h), ∀ b : Fin w₁,
        Sum.elim assign₀ input
          (M.wire (Sum.inl ()) (finProdFinEquiv (j, ⟨h + w₁ + b.1, by omega⟩))) =
        if hb : b.1 < w then input (finProdFinEquiv (j, ⟨h + w + b.1, by omega⟩)) else false := by
      intro j b
      dsimp only [M]
      rw [Equiv.symm_apply_apply]
      simp only [wirePadAux, show ¬ (h + w₁ + b.1 < h) by omega,
        show ¬ (h + w₁ + b.1 < h + w) by omega, show ¬ (h + w₁ + b.1 < h + w₁) by omega, ↓reduceDIte]
      by_cases hb : b.1 < w
      · have hsub : h + w₁ + b.1 - (h + w₁) = b.1 := by omega
        simp [hb, show h + w₁ + b.1 < h + w₁ + w by omega, hsub]
      · simp [hb, show ¬ (h + w₁ + b.1 < h + w₁ + w) by omega, assign₀]
    simp_rw [htag]
    constructor
    · rintro ⟨hbij, hpay⟩
      refine ⟨hbij, fun i => funext fun b => ?_⟩
      have hb := congrFun (hpay i) ⟨b.1, by omega⟩
      rw [hdst, hsrc] at hb
      simpa [b.2] using hb
    · rintro ⟨hbij, hpay⟩
      refine ⟨hbij, fun i => funext fun b => ?_⟩
      rw [hdst, hsrc]
      by_cases hb : b.1 < w
      · simp only [hb, ↓reduceDIte]
        exact congrFun (hpay i) ⟨b.1, hb⟩
      · simp [hb]
  have hvol := M.netVol_le heval
  have hsum : ∑ m : Unit ⊕ (Fin (2 ^ h) × Fin (w₁ - w) × Fin 2), (M.net m).size =
      N₁.size + 4 * 2 ^ h * (w₁ - w) := by
    simp only [Fintype.sum_sum_type, M, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, pinNet, primNet_size]
    ring
  have hcard : Fintype.card (Fin (2 ^ h) × Fin (w₁ - w) × Fin 2) = 2 * 2 ^ h * (w₁ - w) := by
    simp; ring
  rw [hsum, hcard, hN₁size] at hvol
  have h1 : 2 ^ h * (w₁ - w) ≤ 2 ^ h * w₁ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : 2 ^ h * (h + 2 * w) ≤ 2 ^ h * (h + 2 * w₁) := Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 ^ h * (h + 2 * w₁) ≤ 2 * (2 ^ h * (h + w₁ + 1)) := by
    calc 2 ^ h * (h + 2 * w₁) ≤ 2 ^ h * (2 * (h + w₁ + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2 ^ h * (h + w₁ + 1)) := by ring
  have h4 : 2 ^ h * w₁ ≤ 2 ^ h * (h + w₁ + 1) := Nat.mul_le_mul_left _ (by omega)
  calc netVol k (tagFun k h w)
      ≤ 3 * (netVol k (tagFun k h w₁) + 4 * 2 ^ h * (w₁ - w)) +
          2 * 2 ^ h * (w₁ - w) + 2 ^ h * (h + 2 * w) := hvol
    _ = 3 * netVol k (tagFun k h w₁) + 14 * (2 ^ h * (w₁ - w)) + 2 ^ h * (h + 2 * w) := by ring
    _ ≤ 3 * netVol k (tagFun k h w₁) + 14 * (2 ^ h * w₁) + 2 ^ h * (h + 2 * w₁) := by omega
    _ ≤ 3 * netVol k (tagFun k h w₁) + 14 * (2 ^ h * (h + w₁ + 1)) + 2 * (2 ^ h * (h + w₁ + 1)) := by omega
    _ ≤ 3 * netVol k (tagFun k h w₁) + 20 * 2 ^ h * (h + w₁ + 1) := by
        have : 14 * (2 ^ h * (h + w₁ + 1)) + 2 * (2 ^ h * (h + w₁ + 1)) =
            16 * 2 ^ h * (h + w₁ + 1) := by ring
        have hle : 16 * 2 ^ h * (h + w₁ + 1) ≤ 20 * 2 ^ h * (h + w₁ + 1) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        omega

/-- Uniqueness of a strictly increasing bijection from `Fin n` to a set of `ℕ × Fin n` keys. -/
private lemma strictMono_range_unique {n : ℕ} (key : Fin n → ℕ)
    (π₁ π₂ : Fin n ≃ Fin n)
    (h1 : ∀ i j : Fin n, i < j →
      key (π₁ i) < key (π₁ j) ∨ (key (π₁ i) = key (π₁ j) ∧ π₁ i < π₁ j))
    (h2 : ∀ i j : Fin n, i < j →
      key (π₂ i) < key (π₂ j) ∨ (key (π₂ i) = key (π₂ j) ∧ π₂ i < π₂ j)) :
    π₁ = π₂ := by
  let ltKey (x y : Fin n) : Prop := key x < key y ∨ (key x = key y ∧ x < y)
  have hlt_irrefl : ∀ x, ¬ ltKey x x := fun x h => by
    rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hlt_asym : ∀ x y, ltKey x y → ¬ ltKey y x := fun x y hxy hyx => by
    rcases hxy with h1' | ⟨e1, h1'⟩ <;> rcases hyx with h2' | ⟨e2, h2'⟩ <;> omega
  have hstep : ∀ m (hm : m < n), π₁ ⟨m, hm⟩ = π₂ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      let i : Fin n := ⟨m, hm⟩
      by_contra hne
      let j₁ : Fin n := π₁.symm (π₂ i)
      let j₂ : Fin n := π₂.symm (π₁ i)
      have hj1_ge : i.1 < j₁.1 := by
        by_contra hle
        have hle' : j₁.1 ≤ i.1 := Nat.not_lt.mp hle
        rcases eq_or_lt_of_le hle' with heq | hlt
        · have : j₁ = i := Fin.ext heq
          apply hne
          calc π₁ i = π₁ j₁ := by rw [this]
            _ = π₂ i := π₁.apply_symm_apply (π₂ i)
        · have hprev := ih j₁.1 hlt j₁.2
          have h1' : π₁ j₁ = π₂ i := π₁.apply_symm_apply (π₂ i)
          rw [hprev] at h1'
          have := π₂.injective h1'
          exact absurd (congrArg Fin.val this) (ne_of_lt hlt)
      have hj2_ge : i.1 < j₂.1 := by
        by_contra hle
        have hle' : j₂.1 ≤ i.1 := Nat.not_lt.mp hle
        rcases eq_or_lt_of_le hle' with heq | hlt
        · have : j₂ = i := Fin.ext heq
          apply hne
          calc π₁ i = π₂ j₂ := (π₂.apply_symm_apply (π₁ i)).symm
            _ = π₂ i := by rw [this]
        · have hprev := ih j₂.1 hlt j₂.2
          have h2' : π₂ j₂ = π₁ i := π₂.apply_symm_apply (π₁ i)
          rw [← hprev] at h2'
          have := π₁.injective h2'
          exact absurd (congrArg Fin.val this) (ne_of_lt hlt)
      have hlt1 : ltKey (π₁ i) (π₂ i) := by
        have := h1 i j₁ hj1_ge
        simpa [j₁, ltKey] using this
      have hlt2 : ltKey (π₂ i) (π₁ i) := by
        have := h2 i j₂ hj2_ge
        simpa [j₂, ltKey] using this
      exact hlt_asym _ _ hlt1 hlt2
  ext i
  exact congrArg Fin.val (hstep i.1 i.2)

/-- Stable sorting `Sort(h, lkey, v)` reduces to `Tag(h, lkey + v)` plus a linear scan. -/
private lemma sortFun_le_tagFun (k : Type) [Field k] (h lkey v : ℕ) :
    ∃ N : TensorNet k (2 ^ h * (2 * (lkey + v))),
      N.isTrivalent ∧
      N.eval = sortFun k h lkey v ∧
      N.size ≤ 3 * netVol k (tagFun k h (lkey + v)) + 200 * 2 ^ h * (h + lkey + v + 1) := by
  obtain ⟨N_tag, hTtriv, hTeval, hTsize⟩ := tagFun_optimal k h (lkey + v)
  let N := 2 ^ h
  have hNpos : 0 < N := Nat.two_pow_pos h
  let w := lkey + v
  let wireTagAux (i : Fin N) (b : Fin (h + 2 * w)) :
      ((Fin N × Fin h) ⊕ Fin (N - 1)) ⊕ Fin (N * (2 * w)) :=
    if hb1 : b.1 < h then
      Sum.inl (Sum.inl (i, ⟨b.1, hb1⟩))
    else if hb2 : b.1 < h + w then
      Sum.inr (finProdFinEquiv (i, ⟨w + (b.1 - h), by omega⟩))
    else
      Sum.inr (finProdFinEquiv (i, ⟨b.1 - (h + w), by omega⟩))
  let wireTag (q : Fin (N * (h + 2 * w))) : ((Fin N × Fin h) ⊕ Fin (N - 1)) ⊕ Fin (N * (2 * w)) :=
    let ij := finProdFinEquiv.symm q
    wireTagAux ij.1 ij.2
  let wireLt (i : Fin (N - 1)) (p : Fin (2 * (h + lkey) + 1)) :
      ((Fin N × Fin h) ⊕ Fin (N - 1)) ⊕ Fin (N * (2 * w)) :=
    let i0 : Fin N := ⟨i.1, by omega⟩
    let i1 : Fin N := ⟨i.1 + 1, by omega⟩
    if hp1 : p.1 < h then
      Sum.inl (Sum.inl (i0, ⟨p.1, hp1⟩))
    else if hp2 : p.1 < h + lkey then
      Sum.inr (finProdFinEquiv (i0, ⟨w + (p.1 - h), by omega⟩))
    else if hp3 : p.1 < h + lkey + h then
      Sum.inl (Sum.inl (i1, ⟨p.1 - (h + lkey), by omega⟩))
    else if hp4 : p.1 < 2 * (h + lkey) then
      Sum.inr (finProdFinEquiv (i1, ⟨w + (p.1 - (h + lkey + h)), by omega⟩))
    else
      Sum.inl (Sum.inr i)
  let M : AbstractModNet k (N * (2 * w))
      ((Fin N × Fin h) ⊕ Fin (N - 1))
      (Unit ⊕ Fin (N - 1) ⊕ Fin (N - 1)) :=
    { arity
        | Sum.inl () => N * (h + 2 * w)
        | Sum.inr (Sum.inl _) => 2 * (h + lkey) + 1
        | Sum.inr (Sum.inr _) => 1
      net
        | Sum.inl () => N_tag
        | Sum.inr (Sum.inl _) => ltGateNet k (h + lkey)
        | Sum.inr (Sum.inr _) => pinNet k true
      triv
        | Sum.inl () => hTtriv
        | Sum.inr (Sum.inl _) => ltGateNet_isTrivalent k (h + lkey)
        | Sum.inr (Sum.inr _) => primNet_isTrivalent 1 (by omega) _
      wire
        | Sum.inl (), q => wireTag q
        | Sum.inr (Sum.inl i), p => wireLt i p
        | Sum.inr (Sum.inr i), _ => Sum.inl (Sum.inr i) }
  obtain ⟨Net, hNetTriv, hNetEval, hNetSize⟩ := M.compile_exists_size3
  refine ⟨Net, hNetTriv, ?_, ?_⟩
  · rw [hNetEval]
    funext input
    rw [AbstractModNet.eval]
    unfold sortFun
    dsimp only
    let inRec (i : Fin N) (b : Fin w) : Bool :=
      input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    let outRec (i : Fin N) (b : Fin w) : Bool :=
      input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
    let outKeyBits (i : Fin N) (b : Fin lkey) : Bool := outRec i ⟨b.1, by omega⟩
    let outKey (i : Fin N) : ℕ := bitsToNat (outKeyBits i)
    let inKey (i : Fin N) : ℕ := bitsToNat (fun b : Fin lkey => inRec i ⟨b.1, by omega⟩)
    let valid (assign : ((Fin N × Fin h) ⊕ Fin (N - 1)) → Bool) : Prop :=
      let g (i : Fin N) : Fin h → Bool := fun b => assign (Sum.inl (i, b))
      let tag (i : Fin N) : Fin N := ⟨bitsToNat (g i), bitsToNat_lt _⟩
      (Function.Bijective tag ∧ ∀ i : Fin N, inRec (tag i) = outRec i) ∧
      (∀ i : Fin (N - 1),
        let i0 : Fin N := ⟨i.1, by omega⟩
        let i1 : Fin N := ⟨i.1 + 1, by omega⟩
        assign (Sum.inr i) = true ∧
        (outKey i0 < outKey i1 ∨ (outKey i0 = outKey i1 ∧ tag i0 < tag i1)))
    have hprod : ∀ assign : ((Fin N × Fin h) ⊕ Fin (N - 1)) → Bool,
        (∏ m : Unit ⊕ Fin (N - 1) ⊕ Fin (N - 1),
          (M.net m).eval (fun q => Sum.elim assign input (M.wire m q))) =
        if valid assign then 1 else 0 := by
      intro assign
      simp only [Fintype.prod_sum_type, Fintype.prod_unique, M, hTeval, ltGateNet_eval,
        pinNet, primNet_eval, Sum.elim_inl]
      have htagPart :
          tagFun k h w (fun q => Sum.elim assign input (wireTag q)) =
          if Function.Bijective (fun i : Fin N =>
              (⟨bitsToNat (fun b : Fin h => assign (Sum.inl (i, b))), bitsToNat_lt _⟩ : Fin N)) ∧
            ∀ i : Fin N,
              inRec ⟨bitsToNat (fun b : Fin h => assign (Sum.inl (i, b))), bitsToNat_lt _⟩ = outRec i
          then 1 else 0 := by
        unfold tagFun
        dsimp only
        refine ite_one_zero_congr ?_
        have h1 : ∀ i : Fin N, (fun b : Fin h => Sum.elim assign input
            (wireTag (finProdFinEquiv (i, ⟨b.1, by omega⟩)))) =
            fun b : Fin h => assign (Sum.inl (i, b)) := by
          intro i; funext b
          dsimp only [wireTag]; rw [Equiv.symm_apply_apply]; simp [wireTagAux, b.2]
        have h2 : ∀ i : Fin N, (fun b : Fin w => Sum.elim assign input
            (wireTag (finProdFinEquiv (i, ⟨h + b.1, by omega⟩)))) = outRec i := by
          intro i; funext b
          dsimp only [wireTag]; rw [Equiv.symm_apply_apply]
          simp [wireTagAux, show ¬ (h + b.1 < h) by omega, show h + b.1 < h + w by omega, outRec]
        have h3 : ∀ j : Fin N, (fun b : Fin w => Sum.elim assign input
            (wireTag (finProdFinEquiv (j, ⟨h + w + b.1, by omega⟩)))) = inRec j := by
          intro j; funext b
          dsimp only [wireTag]; rw [Equiv.symm_apply_apply]
          simp [wireTagAux, show ¬ (h + w + b.1 < h) by omega, show ¬ (h + w + b.1 < h + w) by omega, inRec]
        simp_rw [h1, h2, h3]
        rfl
      have hltPart : ∀ i : Fin (N - 1),
          (if Sum.elim assign input (wireLt i ⟨2 * (h + lkey), by omega⟩) =
              decide (bitsToNat (fun p : Fin (h + lkey) =>
                  Sum.elim assign input (wireLt i ⟨p.1, by omega⟩)) <
                bitsToNat (fun p : Fin (h + lkey) =>
                  Sum.elim assign input (wireLt i ⟨h + lkey + p.1, by omega⟩)))
           then (1 : k) else 0) =
          if assign (Sum.inr i) =
            decide (outKey ⟨i.1, by omega⟩ < outKey ⟨i.1 + 1, by omega⟩ ∨
              (outKey ⟨i.1, by omega⟩ = outKey ⟨i.1 + 1, by omega⟩ ∧
                bitsToNat (fun b : Fin h => assign (Sum.inl (⟨i.1, by omega⟩, b))) <
                bitsToNat (fun b : Fin h => assign (Sum.inl (⟨i.1 + 1, by omega⟩, b)))))
          then 1 else 0 := by
        intro i
        refine ite_one_zero_congr ?_
        have hR : Sum.elim assign input (wireLt i ⟨2 * (h + lkey), by omega⟩) =
            assign (Sum.inr i) := by
          simp [wireLt, show ¬ (2 * (h + lkey) < h) by omega,
            show ¬ (2 * (h + lkey) < h + lkey) by omega,
            show ¬ (2 * (h + lkey) < h + lkey + h) by omega]
        have hA : (fun p : Fin (h + lkey) =>
            Sum.elim assign input (wireLt i ⟨p.1, by omega⟩)) =
            Fin.append (fun b : Fin h => assign (Sum.inl (⟨i.1, by omega⟩, b)))
              (outKeyBits ⟨i.1, by omega⟩) := by
          funext p
          by_cases hp : p.1 < h
          · simp [wireLt, hp, Fin.append, Fin.addCases]; rfl
          · simp [wireLt, hp, p.2, Fin.append, Fin.addCases, outKeyBits, outRec]
        have hB : (fun p : Fin (h + lkey) =>
            Sum.elim assign input (wireLt i ⟨h + lkey + p.1, by omega⟩)) =
            Fin.append (fun b : Fin h => assign (Sum.inl (⟨i.1 + 1, by omega⟩, b)))
              (outKeyBits ⟨i.1 + 1, by omega⟩) := by
          funext p
          by_cases hp : p.1 < h
          · simp [wireLt, show ¬ (h + lkey + p.1 < h) by omega,
              show ¬ (h + lkey + p.1 < h + lkey) by omega,
              show h + lkey + p.1 < h + lkey + h by omega, hp, Fin.append, Fin.addCases]
            rfl
          · have hsub : h + lkey + p.1 - (h + lkey + h) = p.1 - h := by omega
            simp [wireLt, show ¬ (h + lkey + p.1 < h) by omega,
              show ¬ (h + lkey + p.1 < h + lkey) by omega,
              show ¬ (h + lkey + p.1 < h + lkey + h) by omega,
              show h + lkey + p.1 < 2 * (h + lkey) by omega, hp, hsub, Fin.append, Fin.addCases,
              outKeyBits, outRec]
        rw [hR, hA, hB]
        simp only [bitsToNat_append_lt_iff, outKey]
      rw [htagPart]
      simp_rw [hltPart]
      simp only [prod_boolInd, prod_ite_one_zero]
      rw [mul_ite_one_zero, mul_ite_one_zero]
      refine ite_one_zero_congr ?_
      simp only [valid, beq_iff_eq]
      constructor
      · rintro ⟨ht, hlt, hpin⟩
        refine ⟨ht, fun i => ⟨hpin i, ?_⟩⟩
        have hli := hlt i
        rw [hpin i] at hli
        exact of_decide_eq_true hli.symm
      · rintro ⟨ht, hall⟩
        refine ⟨ht, fun i => ?_, fun i => (hall i).1⟩
        rw [(hall i).1]
        exact (decide_eq_true_eq.mpr (hall i).2).symm
    simp_rw [hprod]
    by_cases hex : ∃ π : Fin N ≃ Fin N,
        (∀ i, outRec i = inRec (π i)) ∧
        (∀ i j : Fin N, i < j → outKey i < outKey j ∨ (outKey i = outKey j ∧ π i < π j))
    · rw [if_pos hex]
      obtain ⟨π, hπrec, hπord⟩ := hex
      let assign₀ : ((Fin N × Fin h) ⊕ Fin (N - 1)) → Bool :=
        Sum.elim (fun p => natToBits h (π p.1).1 p.2) (fun _ => true)
      have huniq : ∀ assign, valid assign ↔ assign = assign₀ := by
        intro assign
        constructor
        · intro hv
          rcases hv with ⟨⟨hbij, hrec⟩, hadj⟩
          let tag (i : Fin N) : Fin N := ⟨bitsToNat (fun b => assign (Sum.inl (i, b))), bitsToNat_lt _⟩
          let π' : Fin N ≃ Fin N := Equiv.ofBijective tag hbij
          have hord' : ∀ i j : Fin N, i < j →
              inKey (π' i) < inKey (π' j) ∨ (inKey (π' i) = inKey (π' j) ∧ π' i < π' j) := by
            intro i j hij
            have hstep : ∀ d, ∀ a : Fin N, ∀ ha : a.1 + d + 1 < N,
                outKey a < outKey ⟨a.1 + d + 1, ha⟩ ∨
                  (outKey a = outKey ⟨a.1 + d + 1, ha⟩ ∧
                    tag a < tag ⟨a.1 + d + 1, ha⟩) := by
              intro d
              induction d with
              | zero =>
                intro a ha
                exact (hadj ⟨a.1, by omega⟩).2
              | succ d ih =>
                intro a ha
                have ha1 : a.1 + d + 1 < N := by omega
                have ha2 : a.1 + d + 1 < N - 1 := by omega
                have h1 := ih a ha1
                have h2 := (hadj ⟨a.1 + d + 1, ha2⟩).2
                have h2' : outKey ⟨a.1 + d + 1, ha1⟩ < outKey ⟨a.1 + (d + 1) + 1, ha⟩ ∨
                    (outKey ⟨a.1 + d + 1, ha1⟩ = outKey ⟨a.1 + (d + 1) + 1, ha⟩ ∧
                      tag ⟨a.1 + d + 1, ha1⟩ < tag ⟨a.1 + (d + 1) + 1, ha⟩) := by
                  have hidx : (⟨(⟨a.1 + d + 1, ha2⟩ : Fin (N - 1)).1 + 1, by omega⟩ : Fin N) =
                      ⟨a.1 + (d + 1) + 1, ha⟩ := Fin.ext (by dsimp; omega)
                  simpa only [hidx] using h2
                rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2' with h2' | ⟨e2, h2'⟩
                · left; exact lt_trans h1 h2'
                · left; rw [← e2]; exact h1
                · left; rw [e1]; exact h2'
                · right; exact ⟨e1.trans e2, lt_trans h1 h2'⟩
            have hij' : i.1 < j.1 := hij
            have hrel := hstep (j.1 - i.1 - 1) i (by omega)
            have hjeq : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin N) = j :=
        Fin.ext (show i.1 + (j.1 - i.1 - 1) + 1 = j.1 by omega)
            rw [hjeq] at hrel
            have hki : outKey i = inKey (π' i) := by
              simp only [outKey, inKey, outKeyBits, π', Equiv.ofBijective_apply]
              congr 1; funext b; exact (congrFun (hrec i) ⟨b.1, by omega⟩).symm
            have hkj : outKey j = inKey (π' j) := by
              simp only [outKey, inKey, outKeyBits, π', Equiv.ofBijective_apply]
              congr 1; funext b; exact (congrFun (hrec j) ⟨b.1, by omega⟩).symm
            rw [← hki, ← hkj]
            exact hrel
          have hordπ : ∀ i j : Fin N, i < j →
              inKey (π i) < inKey (π j) ∨ (inKey (π i) = inKey (π j) ∧ π i < π j) := by
            intro i j hij
            have hki : outKey i = inKey (π i) := by
              simp only [outKey, inKey, outKeyBits]
              congr 1; funext b; exact congrFun (hπrec i) ⟨b.1, by omega⟩
            have hkj : outKey j = inKey (π j) := by
              simp only [outKey, inKey, outKeyBits]
              congr 1; funext b; exact congrFun (hπrec j) ⟨b.1, by omega⟩
            rw [← hki, ← hkj]
            exact hπord i j hij
          have hπeq : π' = π := strictMono_range_unique inKey π' π hord' hordπ
          funext v
          rcases v with ⟨i, b⟩ | i
          · have hti : tag i = π i := by
              have := congrArg (fun e : Fin N ≃ Fin N => e i) hπeq
              simpa [π'] using this
            have hbits : (fun b : Fin h => assign (Sum.inl (i, b))) = natToBits h (π i).1 := by
              apply bitsToNat_injective
              rw [bitsToNat_natToBits (π i).2]
              exact congrArg Fin.val hti
            exact congrFun hbits b
          · exact (hadj i).1
        · rintro rfl
          have htag₀ : ∀ i : Fin N,
              (⟨bitsToNat (fun b : Fin h => assign₀ (Sum.inl (i, b))), bitsToNat_lt _⟩ : Fin N) = π i := by
            intro i; exact Fin.ext (bitsToNat_natToBits (π i).2)
          refine ⟨⟨?_, ?_⟩, fun i => ⟨rfl, ?_⟩⟩
          · simp_rw [htag₀]; exact π.bijective
          · intro i; dsimp only; rw [htag₀ i]; exact (hπrec i).symm
          · dsimp only; rw [htag₀, htag₀]
            exact hπord ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by simp [Fin.lt_def])
      rw [sum_eq_single_univ assign₀]
      · rw [if_pos ((huniq assign₀).mpr rfl)]
      · intro a ha; rw [if_neg (mt (huniq a).mp ha)]
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun assign _ => ?_
      rw [if_neg]
      intro hv
      apply hex
      rcases hv with ⟨⟨hbij, hrec⟩, hadj⟩
      let tag (i : Fin N) : Fin N := ⟨bitsToNat (fun b => assign (Sum.inl (i, b))), bitsToNat_lt _⟩
      let π : Fin N ≃ Fin N := Equiv.ofBijective tag hbij
      refine ⟨π, fun i => (hrec i).symm, fun i j hij => ?_⟩
      have hstep : ∀ d, ∀ a : Fin N, ∀ ha : a.1 + d + 1 < N,
          outKey a < outKey ⟨a.1 + d + 1, ha⟩ ∨
            (outKey a = outKey ⟨a.1 + d + 1, ha⟩ ∧
              tag a < tag ⟨a.1 + d + 1, ha⟩) := by
        intro d
        induction d with
        | zero => intro a ha; exact (hadj ⟨a.1, by omega⟩).2
        | succ d ih =>
          intro a ha
          have ha1 : a.1 + d + 1 < N := by omega
          have ha2 : a.1 + d + 1 < N - 1 := by omega
          have h1 := ih a ha1
          have h2 := (hadj ⟨a.1 + d + 1, ha2⟩).2
          have h2' : outKey ⟨a.1 + d + 1, ha1⟩ < outKey ⟨a.1 + (d + 1) + 1, ha⟩ ∨
              (outKey ⟨a.1 + d + 1, ha1⟩ = outKey ⟨a.1 + (d + 1) + 1, ha⟩ ∧
                tag ⟨a.1 + d + 1, ha1⟩ < tag ⟨a.1 + (d + 1) + 1, ha⟩) := by
            have hidx : (⟨(⟨a.1 + d + 1, ha2⟩ : Fin (N - 1)).1 + 1, by omega⟩ : Fin N) =
                ⟨a.1 + (d + 1) + 1, ha⟩ := Fin.ext (by dsimp; omega)
            simpa only [hidx] using h2
          rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2' with h2' | ⟨e2, h2'⟩
          · left; exact lt_trans h1 h2'
          · left; rw [← e2]; exact h1
          · left; rw [e1]; exact h2'
          · right; exact ⟨e1.trans e2, lt_trans h1 h2'⟩
      have hij' : i.1 < j.1 := hij
      have hjlt : j.1 < N := j.2
      have hrel := hstep (j.1 - i.1 - 1) i (by omega)
      have hjeq : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin N) = j :=
        Fin.ext (show i.1 + (j.1 - i.1 - 1) + 1 = j.1 by omega)
      rw [hjeq] at hrel
      exact hrel
  · -- Size bound
    have hsum : ∑ m : Unit ⊕ Fin (N - 1) ⊕ Fin (N - 1), (M.net m).size ≤
        N_tag.size + 62 * N * (h + lkey + 1) := by
      simp only [Fintype.sum_sum_type, M, Finset.sum_const, Finset.card_univ,
        Fintype.card_unique, Fintype.card_fin, smul_eq_mul, one_mul, pinNet, primNet_size]
      have hltSz := ltGateNet_size k (h + lkey)
      have hN1 : N - 1 ≤ N := Nat.sub_le _ _
      calc N_tag.size + ((N - 1) * (ltGateNet k (h + lkey)).size + (N - 1) * (1 + 1))
          ≤ N_tag.size + (N * (60 * (h + lkey + 1)) + N * 2) := by
            have ha := Nat.mul_le_mul hN1 hltSz
            have hb := Nat.mul_le_mul_right 2 hN1
            omega
        _ ≤ N_tag.size + 62 * N * (h + lkey + 1) := by
            have : N * (60 * (h + lkey + 1)) + N * 2 = 60 * N * (h + lkey + 1) + 2 * N := by ring
            have h2 : 2 * N ≤ 2 * N * (h + lkey + 1) := Nat.le_mul_of_pos_right _ (by omega)
            have h3 : 60 * N * (h + lkey + 1) + 2 * N * (h + lkey + 1) =
                62 * N * (h + lkey + 1) := by ring
            omega
    have hcard : Fintype.card ((Fin N × Fin h) ⊕ Fin (N - 1)) ≤ N * (h + 1) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have : N - 1 ≤ N := Nat.sub_le _ _
      have : N * (h + 1) = N * h + N := by ring
      omega
    have hext : N * (2 * w) ≤ 2 * N * (h + lkey + v + 1) := by
      calc N * (2 * w) = 2 * N * (lkey + v) := by ring
        _ ≤ 2 * N * (h + lkey + v + 1) := Nat.mul_le_mul_left _ (by omega)
    have h1 : 62 * N * (h + lkey + 1) ≤ 62 * N * (h + lkey + v + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : N * (h + 1) ≤ N * (h + lkey + v + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [hTsize] at hsum
    calc Net.size
        ≤ 3 * (∑ m : Unit ⊕ Fin (N - 1) ⊕ Fin (N - 1), (M.net m).size) +
            Fintype.card ((Fin N × Fin h) ⊕ Fin (N - 1)) + N * (2 * w) := hNetSize
      _ ≤ 3 * (netVol k (tagFun k h (lkey + v)) + 62 * N * (h + lkey + 1)) +
            N * (h + 1) + 2 * N * (h + lkey + v + 1) := by omega
      _ ≤ 3 * netVol k (tagFun k h (lkey + v)) +
            (3 * 62 + 1 + 2) * N * (h + lkey + v + 1) := by
          have : 3 * (netVol k (tagFun k h (lkey + v)) + 62 * N * (h + lkey + 1)) ≤
              3 * netVol k (tagFun k h (lkey + v)) + 186 * N * (h + lkey + v + 1) := by
            have := Nat.mul_le_mul_left 3 h1
            linarith
          have : (3 * 62 + 1 + 2) * N * (h + lkey + v + 1) =
              186 * N * (h + lkey + v + 1) + N * (h + lkey + v + 1) +
              2 * N * (h + lkey + v + 1) := by ring
          omega
      _ ≤ 3 * netVol k (tagFun k h (lkey + v)) + 200 * N * (h + lkey + v + 1) := by
          have := Nat.mul_le_mul_right (h + lkey + v + 1)
            (Nat.mul_le_mul_right N (show 3 * 62 + 1 + 2 ≤ 200 by omega))
          omega

private lemma sortFun_optimal (k : Type) [Field k] (h lkey v : ℕ) :
    ∃ N : TensorNet k (2 ^ h * (2 * (lkey + v))),
      N.isTrivalent ∧ N.eval = sortFun k h lkey v ∧ N.size = netVol k (sortFun k h lkey v) := by
  obtain ⟨N, ht, he, _⟩ := sortFun_le_tagFun k h lkey v
  exact netVol_exists_optimal ⟨N, ht, he⟩

private lemma sortFun_baseChange_exists {k K : Type} [Field k] [Field K]
    (ι : k →+* K) (h lkey v : ℕ) :
    ∃ N : TensorNet K (2 ^ h * (2 * (lkey + v))),
      N.isTrivalent ∧ N.eval = sortFun K h lkey v ∧ N.size = netVol k (sortFun k h lkey v) := by
  obtain ⟨N, ht, he, hs⟩ := sortFun_optimal k h lkey v
  refine ⟨mapHom ι N, mapHom_isTrivalent ι N ht, ?_, hs⟩
  funext x
  rw [mapHom_eval, he, mapHom_sortFun]

/-! ## Section 5: Step 3 — Batched lookup over any extension field `K` -/

/-- Binary exponentiation via bit product: `∏ j, (match b j with | true => a^(2^j) | false => 1) = a^(bitsToNat b)`.
Holds even when `a = 0` (`0^0 = 1`, `0^(m+1) = 0`). -/
private lemma prod_bit_pow {K : Type} [Field K] {m : ℕ} (a : K) (b : Fin m → Bool) :
    (∏ j : Fin m, match b j with | true => a ^ (2 ^ j.1) | false => 1) = a ^ bitsToNat b := by
  unfold bitsToNat
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases b j <;> simp

/-- Existence of a unique stable-sorting bijection `Fin n ≃ Fin n` for any `key : Fin n → ℕ`. -/
private lemma exists_stableSort_perm {n : ℕ} (key : Fin n → ℕ) :
    ∃ π : Fin n ≃ Fin n, ∀ i j : Fin n, i < j →
      key (π i) < key (π j) ∨ (key (π i) = key (π j) ∧ π i < π j) := by
  let rank (a : Fin n) : ℕ :=
    (Finset.univ.filter fun b : Fin n =>
      key b < key a ∨ (key b = key a ∧ b < a)).card
  have hlt_trans : ∀ a b c : Fin n,
      (key a < key b ∨ (key a = key b ∧ a < b)) →
      (key b < key c ∨ (key b = key c ∧ b < c)) →
      (key a < key c ∨ (key a = key c ∧ a < c)) := by
    intro a b c h1 h2
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · left; exact lt_trans h1 h2
    · left; rw [← e2]; exact h1
    · left; rw [e1]; exact h2
    · right; exact ⟨e1.trans e2, lt_trans h1 h2⟩
  have hrank_lt : ∀ a : Fin n, rank a < n := by
    intro a
    have hss : (Finset.univ.filter fun b : Fin n =>
        key b < key a ∨ (key b = key a ∧ b < a)) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hmem : a ∈ Finset.univ.filter (fun b : Fin n =>
          key b < key a ∨ (key b = key a ∧ b < a)) := by rw [heq]; exact Finset.mem_univ a
      simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, and_false,
        or_self] at hmem
    calc rank a < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hss
      _ = n := by simp
  have hrank_mono : ∀ a b : Fin n,
      (key a < key b ∨ (key a = key b ∧ a < b)) → rank a < rank b := by
    intro a b hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun c hc => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hlt_trans c a b hc hab
    · have ha : a ∈ Finset.univ.filter (fun c : Fin n =>
          key c < key b ∨ (key c = key b ∧ c < b)) := by simp [hab]
      rw [← heq] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, and_false,
        or_self] at ha
  let f : Fin n → Fin n := fun a => ⟨rank a, hrank_lt a⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have htri : (key a < key b ∨ (key a = key b ∧ a < b)) ∨
        (key b < key a ∨ (key b = key a ∧ b < a)) := by
      rcases lt_trichotomy (key a) (key b) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases lt_trichotomy a b with h' | h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact absurd h' hne
        · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
      · exact Or.inr (Or.inl h)
    rcases htri with h | h
    · exact ne_of_lt (hrank_mono a b h) (congrArg Fin.val hab)
    · exact ne_of_lt (hrank_mono b a h) (congrArg Fin.val hab.symm)
  let e : Fin n ≃ Fin n := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
  refine ⟨e.symm, fun i j hij => ?_⟩
  by_contra hnot
  have hne : e.symm i ≠ e.symm j := fun h => ne_of_lt hij (e.symm.injective h)
  have hrev : key (e.symm j) < key (e.symm i) ∨
      (key (e.symm j) = key (e.symm i) ∧ e.symm j < e.symm i) := by
    rcases lt_trichotomy (key (e.symm i)) (key (e.symm j)) with h | h | h
    · exact absurd (Or.inl h) hnot
    · rcases lt_trichotomy (e.symm i) (e.symm j) with h' | h' | h'
      · exact absurd (Or.inr ⟨h, h'⟩) hnot
      · exact absurd h' hne
      · exact Or.inr ⟨h.symm, h'⟩
    · exact Or.inl h
  have hlt := hrank_mono (e.symm j) (e.symm i) hrev
  have hj : rank (e.symm j) = j.1 := congrArg Fin.val (e.apply_symm_apply j)
  have hi : rank (e.symm i) = i.1 := congrArg Fin.val (e.apply_symm_apply i)
  omega

/-- Batched lookup gadget for a single `t`-bit table `f : (Fin t → Bool) → K` (`t ≥ 1`)
evaluated on `2^t` queries via base-changed `Sort(t + 1, t + 1, t + 1)` and a ripple-carry
counter scan. -/
private lemma batchedTableNet_exists {k K : Type} [Field k] [Field K]
    (ι : k →+* K) (t : ℕ) (ht : 1 ≤ t) (f : (Fin t → Bool) → K) :
    ∃ N : TensorNet K (2 ^ t * t),
      N.isTrivalent ∧
      (∀ x : Fin (2 ^ t * t) → Bool,
        N.eval x = ∏ i : Fin (2 ^ t), f (fun b : Fin t => x (finProdFinEquiv (i, b)))) ∧
      N.size ≤ 3 * netVol k (sortFun k (t + 1) (t + 1) (t + 1)) + 800 * 2 ^ t * (t + 1) := by
  obtain ⟨N_sort, hStriv, hSeval, hSsize⟩ := sortFun_baseChange_exists ι (t + 1) (t + 1) (t + 1)
  let w := t + 1
  let M2 := 2 ^ (t + 1)
  have hM2 : M2 = 2 * 2 ^ t := by dsimp [M2]; rw [pow_succ']
  let IntV := (Fin (2 ^ t) × Fin w) ⊕ (Fin M2 × Fin (2 * w)) ⊕ (Fin (M2 + 1) × Fin w) ⊕ Fin 2
  let ModT := Unit ⊕ Fin 2 ⊕ Fin w ⊕ Fin M2 ⊕ (Fin M2 × Fin w) ⊕ (Fin (2 ^ t) × Fin w)
  let wireSortAux (r : Fin M2) (p : Fin (2 * (w + w))) : IntV ⊕ Fin (2 ^ t * t) :=
    if hp : p.1 < w + w then
      if hr : r.1 < 2 ^ t then
        -- query row r: key = (false, q r), val = 0
        if hp0 : p.1 = 0 then Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩)))
        else if hp1 : p.1 < w then
          Sum.inr (finProdFinEquiv (⟨r.1, hr⟩, ⟨p.1 - 1, by omega⟩))
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩)))
      else
        -- dictionary row z = r - 2^t: key = (true, natToBits t z), val = gamma z
        let z : Fin (2 ^ t) := ⟨r.1 - 2 ^ t, by omega⟩
        if hp0 : p.1 = 0 then Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩)))
        else if hp1 : p.1 < w then
          if natToBits t z.1 ⟨p.1 - 1, by omega⟩ then
            Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩)))
          else Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩)))
        else Sum.inl (Sum.inl (z, ⟨p.1 - w, by omega⟩))
    else
      Sum.inl (Sum.inr (Sum.inl (r, ⟨p.1 - (w + w), by omega⟩)))
  let wireSort (q : Fin (M2 * (2 * (w + w)))) : IntV ⊕ Fin (2 ^ t * t) :=
    let rp := finProdFinEquiv.symm q
    wireSortAux rp.1 rp.2
  let wireInc (r : Fin M2) (p : Fin (1 + 2 * w)) : IntV ⊕ Fin (2 ^ t * t) :=
    if hp0 : p.1 = 0 then
      Sum.inl (Sum.inr (Sum.inl (r, ⟨0, by omega⟩)))
    else if hp1 : p.1 < 1 + w then
      Sum.inl (Sum.inr (Sum.inr (Sum.inl (r.castSucc, ⟨p.1 - 1, by omega⟩))))
    else
      Sum.inl (Sum.inr (Sum.inr (Sum.inl (r.succ, ⟨p.1 - (1 + w), by omega⟩))))
  let M : AbstractModNet K (2 ^ t * t) IntV ModT :=
    { arity
        | Sum.inl () => M2 * (2 * (w + w))
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1 + 2 * w
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 3
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 1
      net
        | Sum.inl () => N_sort
        | Sum.inr (Sum.inl b) => pinNet K (b.1 == 1)
        | Sum.inr (Sum.inr (Sum.inl _)) => pinNet K false
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => incOrResetNet K w
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) =>
            pred3Net K (fun isD v c => !isD || (v == c))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨z, j⟩)))) =>
            scalarBitNet K 1 ((f (natToBits t z.1)) ^ (2 ^ j.1))
      triv m := by
        rcases m with ⟨⟩ | b | j | r | ⟨r, j⟩ | ⟨z, j⟩
        · exact hStriv
        · exact primNet_isTrivalent 1 (by omega) _
        · exact primNet_isTrivalent 1 (by omega) _
        · exact incOrResetNet_isTrivalent K w
        · exact primNet_isTrivalent 3 (by omega) _
        · exact primNet_isTrivalent 1 (by omega) _
      wire
        | Sum.inl (), q => wireSort q
        | Sum.inr (Sum.inl b), _ => Sum.inl (Sum.inr (Sum.inr (Sum.inr b)))
        | Sum.inr (Sum.inr (Sum.inl j)), _ => Sum.inl (Sum.inr (Sum.inr (Sum.inl (0, j))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))), p => wireInc r p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨r, j⟩)))), ⟨0, _⟩ =>
            Sum.inl (Sum.inr (Sum.inl (r, ⟨0, by omega⟩)))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨r, j⟩)))), ⟨1, _⟩ =>
            Sum.inl (Sum.inr (Sum.inl (r, ⟨w + j.1, by omega⟩)))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨r, j⟩)))), ⟨2, _⟩ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inl (r.castSucc, j))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨z, j⟩)))), _ =>
            Sum.inl (Sum.inl (z, j)) }
  obtain ⟨Net, hNetTriv, hNetEval, hNetSize⟩ := M.compile_exists_size3
  refine ⟨Net, hNetTriv, ?_, ?_⟩
  · -- Prove exact evaluation of batched table lookup
    intro input
    rw [hNetEval, AbstractModNet.eval]
    let qry (i : Fin (2 ^ t)) : Fin t → Bool := fun b => input (finProdFinEquiv (i, b))
    let mult (z : Fin (2 ^ t)) : ℕ :=
      (Finset.univ.filter fun i : Fin (2 ^ t) => bitsToNat (qry i) = z.1).card
    have hmult_le : ∀ z : Fin (2 ^ t), mult z ≤ 2 ^ t := fun z =>
      (Finset.card_filter_le _ _).trans (by simp)
    -- Define the input key function (independent of gamma!)
    let inKeyBits (r : Fin M2) : Fin w → Bool :=
      if hr : r.1 < 2 ^ t then
        fun b => if hb : b.1 = 0 then false else qry ⟨r.1, hr⟩ ⟨b.1 - 1, by omega⟩
      else
        let z : Fin (2 ^ t) := ⟨r.1 - 2 ^ t, by omega⟩
        fun b => if hb : b.1 = 0 then true else natToBits t z.1 ⟨b.1 - 1, by omega⟩
    let inKey (r : Fin M2) : ℕ := bitsToNat (inKeyBits r)
    have hinKey_qry : ∀ i : Fin (2 ^ t),
        inKey ⟨i.1, by omega⟩ = 2 * bitsToNat (qry i) := by
      intro i
      unfold inKey
      rw [bitsToNat_succ]
      have h0 : inKeyBits ⟨i.1, by omega⟩ 0 = false := by simp [inKeyBits, i.2]
      have hsucc : (fun b : Fin t => inKeyBits ⟨i.1, by omega⟩ b.succ) = qry i := by
        funext b; simp [inKeyBits, i.2]
      rw [h0, hsucc]; simp
    have hinKey_dict : ∀ z : Fin (2 ^ t),
        inKey ⟨2 ^ t + z.1, by rw [hM2]; omega⟩ = 2 * z.1 + 1 := by
      intro z
      unfold inKey
      rw [bitsToNat_succ]
      have hge : ¬ (2 ^ t + z.1 < 2 ^ t) := by omega
      have hltM : 2 ^ t + z.1 < M2 := by rw [hM2]; omega
      have h0 : inKeyBits ⟨2 ^ t + z.1, hltM⟩ 0 = true := by simp [inKeyBits, hge]
      have hsucc : (fun b : Fin t => inKeyBits ⟨2 ^ t + z.1, hltM⟩ b.succ) =
          natToBits t z.1 := by
        funext b
        have hsub : 2 ^ t + z.1 - 2 ^ t = z.1 := by omega
        simp [inKeyBits, hge, hsub]
      rw [h0, hsucc, bitsToNat_natToBits z.2]; simp only [↓reduceIte]; omega
    obtain ⟨π₀, hπ₀ord⟩ := exists_stableSort_perm inKey
    -- Key monotonicity of π₀
    have hπ₀_mono : ∀ r₁ r₂ : Fin M2, r₁ ≤ r₂ → inKey (π₀ r₁) ≤ inKey (π₀ r₂) := by
      intro r₁ r₂ hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · rcases hπ₀ord r₁ r₂ hlt with h | ⟨h, _⟩ <;> omega
    -- Dictionary row position `posDict z := π₀.symm (2^t + z)`
    let posDict (z : Fin (2 ^ t)) : Fin M2 := π₀.symm ⟨2 ^ t + z.1, by omega⟩
    have hkey_posDict : ∀ z : Fin (2 ^ t), inKey (π₀ (posDict z)) = 2 * z.1 + 1 := by
      intro z; simp only [posDict, Equiv.apply_symm_apply, hinKey_dict]
    -- Unique row with odd key `2 * z + 1` is `posDict z`
    have hkey_odd_uniq : ∀ r : Fin M2, ∀ z : Fin (2 ^ t),
        inKey (π₀ r) = 2 * z.1 + 1 → r = posDict z := by
      intro r z hr
      apply π₀.injective
      simp only [posDict, Equiv.apply_symm_apply]
      by_cases hlt : (π₀ r).1 < 2 ^ t
      · have hq := hinKey_qry ⟨(π₀ r).1, hlt⟩
        have heq : (⟨(π₀ r).1, by omega⟩ : Fin M2) = π₀ r := Fin.ext rfl
        rw [heq] at hq; omega
      · let z' : Fin (2 ^ t) := ⟨(π₀ r).1 - 2 ^ t, by omega⟩
        have hz' : z'.1 = (π₀ r).1 - 2 ^ t := rfl
        have hd := hinKey_dict z'
        have heq : (⟨2 ^ t + z'.1, by omega⟩ : Fin M2) = π₀ r := Fin.ext (show 2 ^ t + z'.1 = (π₀ r).1 by omega)
        rw [heq] at hd
        exact Fin.ext (show (π₀ r).1 = 2 ^ t + z.1 by omega)
    -- `inKeyBits (π₀ r) 0 = true` iff `π₀ r ≥ 2^t`
    have hisDict_iff : ∀ r : Fin M2, inKeyBits (π₀ r) 0 = true ↔ 2 ^ t ≤ (π₀ r).1 := by
      intro r
      by_cases hlt : (π₀ r).1 < 2 ^ t
      · simp [inKeyBits, hlt]
      · simp [inKeyBits, hlt]; omega
    -- Deterministic counter sequence `cnt₀ : Fin (M2 + 1) → ℕ`
    let cntNat : ℕ → ℕ := fun n =>
      Nat.rec 0 (fun r c =>
        if hr : r < M2 then
          if inKeyBits (π₀ ⟨r, hr⟩) 0 then 0 else (c + 1) % M2
        else 0) n
    -- Prove `cntNat (posDict z).1 = mult z` for every `z : Fin (2^t)`!
    have hcnt_step : ∀ r : Fin M2,
        cntNat (r.1 + 1) = if inKeyBits (π₀ r) 0 then 0 else (cntNat r.1 + 1) % M2 := by
      intro r; simp [cntNat, r.2]
    have hcnt_run : ∀ a b : ℕ, a ≤ b → b ≤ M2 →
        (∀ r : Fin M2, a ≤ r.1 → r.1 < b → inKeyBits (π₀ r) 0 = false) →
        cntNat a = 0 → b - a < M2 → cntNat b = b - a := by
      intro a b hab hb hall ha0 hdiff
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simpa using ha0
      | succ d ih =>
        have hprev := ih (by omega) (by omega) (fun r h1 h2 => hall r h1 (by omega)) (by omega)
        have hr : a + d < M2 := by omega
        have hstep := hcnt_step ⟨a + d, hr⟩
        have hfalse := hall ⟨a + d, hr⟩ (show a ≤ a + d by omega) (show a + d < a + (d + 1) by omega)
        rw [hfalse] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        have heq : a + (d + 1) = (a + d) + 1 := by omega
        rw [heq, hstep, hprev]
        have hlt : (a + d - a) + 1 < M2 := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
    have hcnt_posDict : ∀ z : Fin (2 ^ t), cntNat (posDict z).1 = mult z := by
      intro z
      -- Lower bound `a`: `0` if `z = 0`, else `(posDict (z - 1)).1 + 1`
      let a : ℕ := if hz : z.1 = 0 then 0 else (posDict ⟨z.1 - 1, by omega⟩).1 + 1
      have ha_le : a ≤ (posDict z).1 := by
        dsimp only [a]
        split_ifs with hz
        · omega
        · let zp : Fin (2 ^ t) := ⟨z.1 - 1, by omega⟩
          have hzp : zp.1 = z.1 - 1 := rfl
          have hlt_key : inKey (π₀ (posDict zp)) < inKey (π₀ (posDict z)) := by
            rw [hkey_posDict, hkey_posDict]; omega
          have hlt_pos : (posDict zp).1 < (posDict z).1 := by
            by_contra hge
            have hle := hπ₀_mono (posDict z) (posDict zp) (Nat.not_lt.mp hge)
            omega
          exact hlt_pos
      have ha0 : cntNat a = 0 := by
        dsimp only [a]
        split_ifs with hz
        · rfl
        · rw [hcnt_step (posDict ⟨z.1 - 1, by omega⟩)]
          have htr : inKeyBits (π₀ (posDict ⟨z.1 - 1, by omega⟩)) 0 = true := by
            rw [hisDict_iff]; simp [posDict]
          rw [htr]; simp
      have hinterval_iff : ∀ r : Fin M2,
          (a ≤ r.1 ∧ r.1 < (posDict z).1) ↔ inKey (π₀ r) = 2 * z.1 := by
        intro r
        constructor
        · rintro ⟨h1, h2⟩
          have hhi : inKey (π₀ r) < 2 * z.1 + 1 := by
            have hle := hπ₀_mono r (posDict z) (le_of_lt h2)
            rw [hkey_posDict] at hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact absurd (hkey_odd_uniq r z heq) (ne_of_lt h2)
            · exact hlt
          have hlo : 2 * z.1 ≤ inKey (π₀ r) := by
            dsimp only [a] at h1
            split_ifs at h1 with hz
            · omega
            · let zp : Fin (2 ^ t) := ⟨z.1 - 1, by omega⟩
              have hzp : zp.1 = z.1 - 1 := rfl
              have hlt_pos : posDict zp < r := by
                change (posDict zp).1 < r.1; exact h1
              have hle := hπ₀_mono (posDict zp) r (le_of_lt hlt_pos)
              rw [hkey_posDict] at hle
              rcases eq_or_lt_of_le hle with heq | hlt
              · exact absurd (hkey_odd_uniq r zp heq.symm) (ne_of_gt hlt_pos)
              · omega
          omega
        · intro hkey
          have hlt : r.1 < (posDict z).1 := by
            by_contra hge
            have hle := hπ₀_mono (posDict z) r (Nat.not_lt.mp hge)
            rw [hkey_posDict, hkey] at hle; omega
          refine ⟨?_, hlt⟩
          dsimp only [a]
          split_ifs with hz
          · omega
          · let zp : Fin (2 ^ t) := ⟨z.1 - 1, by omega⟩
            have hzp : zp.1 = z.1 - 1 := rfl
            have hgt : (posDict zp).1 < r.1 := by
              by_contra hle'
              have hle := hπ₀_mono r (posDict zp) (Nat.not_lt.mp hle')
              rw [hkey_posDict, hkey] at hle; omega
            exact hgt
      have hall_false : ∀ r : Fin M2, a ≤ r.1 → r.1 < (posDict z).1 →
          inKeyBits (π₀ r) 0 = false := by
        intro r h1 h2
        have hk := (hinterval_iff r).mp ⟨h1, h2⟩
        rw [Bool.eq_false_iff, ne_eq, hisDict_iff]
        intro hge
        let z' : Fin (2 ^ t) := ⟨(π₀ r).1 - 2 ^ t, by omega⟩
        have hd := hinKey_dict z'
        have heq : (⟨2 ^ t + z'.1, by omega⟩ : Fin M2) = π₀ r := Fin.ext (show 2 ^ t + z'.1 = (π₀ r).1 by dsimp [z']; omega)
        rw [heq] at hd; omega
      have hcard_eq : (posDict z).1 - a = mult z := by
        have h1 : (posDict z).1 - a =
            (Finset.univ.filter fun r : Fin M2 => a ≤ r.1 ∧ r.1 < (posDict z).1).card := by
          have hbij : (Finset.univ.filter fun r : Fin M2 => a ≤ r.1 ∧ r.1 < (posDict z).1).card =
              (Finset.Ico a (posDict z).1).card := by
            refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact Finset.mem_Ico.mpr hr
            · intro r₁ _ r₂ _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_Ico] at hm
              exact ⟨⟨m, by omega⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, hm.1, hm.2, and_self], rfl⟩
          rw [hbij, Nat.card_Ico]
        rw [h1]
        have h2 : (Finset.univ.filter fun r : Fin M2 => a ≤ r.1 ∧ r.1 < (posDict z).1).card =
            (Finset.univ.filter fun r : Fin M2 => inKey (π₀ r) = 2 * z.1).card := by
          congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinterval_iff]
        rw [h2]
        refine Finset.card_bij (fun r hr => ⟨(π₀ r).1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            by_contra hge
            let z' : Fin (2 ^ t) := ⟨(π₀ r).1 - 2 ^ t, by omega⟩
            have hd := hinKey_dict z'
            have heq : (⟨2 ^ t + z'.1, by omega⟩ : Fin M2) = π₀ r := Fin.ext (show 2 ^ t + z'.1 = (π₀ r).1 by dsimp [z']; omega)
            rw [heq] at hd; omega⟩) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have hq := hinKey_qry ⟨(π₀ r).1, by
            by_contra hge
            let z' : Fin (2 ^ t) := ⟨(π₀ r).1 - 2 ^ t, by omega⟩
            have hd := hinKey_dict z'
            have heq : (⟨2 ^ t + z'.1, by omega⟩ : Fin M2) = π₀ r := Fin.ext (show 2 ^ t + z'.1 = (π₀ r).1 by dsimp [z']; omega)
            rw [heq] at hd; omega⟩
          have heq : (⟨(π₀ r).1, by omega⟩ : Fin M2) = π₀ r := Fin.ext rfl
          rw [heq] at hq; omega
        · intro r₁ _ r₂ _ h
          exact π₀.injective (Fin.ext (show (π₀ r₁).1 = (π₀ r₂).1 from
            congrArg (Fin.val : Fin (2 ^ t) → ℕ) h))
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨π₀.symm ⟨i.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
            rw [hinKey_qry, hi]
          · apply Fin.ext; simp
      have hdiff_lt : (posDict z).1 - a < M2 := by
        rw [hcard_eq]; have := hmult_le z; omega
      rw [hcnt_run a (posDict z).1 ha_le (le_of_lt (posDict z).2) hall_false ha0 hdiff_lt, hcard_eq]
    -- Define the unique surviving internal assignment `assign₀`
    let gamma₀ : Fin (2 ^ t) × Fin w → Bool := fun ⟨z, j⟩ => natToBits w (mult z) j
    let inRec₀ (r : Fin M2) (p : Fin (2 * w)) : Bool :=
      if hp : p.1 < w then inKeyBits r ⟨p.1, hp⟩
      else if hr : r.1 < 2 ^ t then false
      else gamma₀ (⟨r.1 - 2 ^ t, by omega⟩, ⟨p.1 - w, by omega⟩)
    let outRow₀ : Fin M2 × Fin (2 * w) → Bool := fun ⟨r, p⟩ => inRec₀ (π₀ r) p
    let cnt₀ : Fin (M2 + 1) × Fin w → Bool := fun ⟨r, j⟩ => natToBits w (cntNat r.1) j
    let cBit₀ : Fin 2 → Bool := fun b => b.1 == 1
    let assign₀ : IntV → Bool := Sum.elim gamma₀ (Sum.elim outRow₀ (Sum.elim cnt₀ cBit₀))
    -- Show every term except `assign₀` is 0, and `assign₀` gives the exact product of `f (qry i)`!
    have hcntNat_lt : ∀ r : Fin (M2 + 1), cntNat r.1 < 2 ^ w := by
      intro r
      rcases r with ⟨n, hn⟩
      cases n with
      | zero => simp [cntNat]
      | succ n =>
        simp only [cntNat]
        split_ifs with h1 h2
        · exact Nat.two_pow_pos w
        · exact Nat.mod_lt _ (Nat.two_pow_pos w)
        · exact Nat.two_pow_pos w
    have hprod_split : ∀ assign : IntV → Bool,
        (∏ m : ModT, (M.net m).eval (fun q => Sum.elim assign input (M.wire m q))) =
        (if assign = assign₀ then (1 : K) else 0) *
          ∏ z : Fin (2 ^ t), ∏ j : Fin w,
            match assign (Sum.inl (z, j)) with
            | true => (f (natToBits t z.1)) ^ (2 ^ j.1)
            | false => 1 := by
      intro assign
      simp only [ModT, Fintype.prod_sum_type, Fintype.prod_unique, M, hSeval, pinNet, pred3Net,
        scalarBitNet, incOrResetNet_eval, primNet_eval, Sum.elim_inl]
      have hvalid :
          (sortFun K (t + 1) (t + 1) (t + 1) (fun q => Sum.elim assign input (wireSort q))) *
          ((∏ b : Fin 2, boolInd K (assign (Sum.inr (Sum.inr (Sum.inr b))) == (b.1 == 1))) *
          ((∏ j : Fin w, boolInd K (assign (Sum.inr (Sum.inr (Sum.inl (0, j)))) == false)) *
          ((∏ r : Fin M2,
              if (fun j : Fin w => Sum.elim assign input (wireInc r ⟨1 + w + j.1, by omega⟩)) =
                (if Sum.elim assign input (wireInc r 0) = true then (fun _ => false)
                 else natToBits w ((1 + bitsToNat (fun j : Fin w =>
                   Sum.elim assign input (wireInc r ⟨1 + j.1, by omega⟩))) % 2 ^ w))
              then (1 : K) else 0) *
          (∏ p : Fin M2 × Fin w,
            boolInd K (!assign (Sum.inr (Sum.inl (p.1, ⟨0, by omega⟩))) ||
              (assign (Sum.inr (Sum.inl (p.1, ⟨w + p.2.1, by omega⟩))) ==
               assign (Sum.inr (Sum.inr (Sum.inl (p.1.castSucc, p.2)))))))))) =
          if assign = assign₀ then (1 : K) else 0 := by
        have hincWire : ∀ r : Fin M2,
            (if (fun j : Fin w => Sum.elim assign input (wireInc r ⟨1 + w + j.1, by omega⟩)) =
                (if Sum.elim assign input (wireInc r 0) = true then (fun _ => false)
                 else natToBits w ((1 + bitsToNat (fun j : Fin w =>
                   Sum.elim assign input (wireInc r ⟨1 + j.1, by omega⟩))) % 2 ^ w))
              then (1 : K) else 0) =
            if (fun j : Fin w => assign (Sum.inr (Sum.inr (Sum.inl (r.succ, j))))) =
              (if assign (Sum.inr (Sum.inl (r, ⟨0, by omega⟩))) then (fun _ => false)
               else natToBits w ((bitsToNat (fun j : Fin w =>
                 assign (Sum.inr (Sum.inr (Sum.inl (r.castSucc, j))))) + 1) % 2 ^ w))
            then 1 else 0 := by
          intro r
          refine ite_one_zero_congr ?_
          have h0 : Sum.elim assign input (wireInc r 0) =
              assign (Sum.inr (Sum.inl (r, ⟨0, by omega⟩))) := by simp [wireInc]
          have h1 : (fun j : Fin w => Sum.elim assign input (wireInc r ⟨1 + j.1, by omega⟩)) =
              fun j : Fin w => assign (Sum.inr (Sum.inr (Sum.inl (r.castSucc, j)))) := by
            funext j; simp [wireInc, show 1 + j.1 < 1 + w by omega]
          have h2 : (fun j : Fin w => Sum.elim assign input (wireInc r ⟨1 + w + j.1, by omega⟩)) =
              fun j : Fin w => assign (Sum.inr (Sum.inr (Sum.inl (r.succ, j)))) := by
            funext j
            have hsub : 1 + w + j.1 - (1 + w) = j.1 := by omega
            simp [wireInc, show ¬ (1 + w + j.1 < 1 + w) by omega, hsub]
          rw [h0, h1, h2, Nat.add_comm 1]
        simp_rw [hincWire]
        simp only [prod_boolInd, prod_ite_one_zero]
        unfold sortFun
        dsimp only
        rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
        refine ite_one_zero_congr ?_
        simp only [beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
        have hwireSortIn : ∀ (hc : ∀ b : Fin 2, assign (Sum.inr (Sum.inr (Sum.inr b))) = (b.1 == 1)),
            ∀ (r : Fin M2) (p : Fin (w + w)),
            Sum.elim assign input (wireSort (finProdFinEquiv (r, ⟨p.1, by omega⟩))) =
              if hp : p.1 < w then inKeyBits r ⟨p.1, hp⟩
              else if hr : r.1 < 2 ^ t then false
              else assign (Sum.inl (⟨r.1 - 2 ^ t, by omega⟩, ⟨p.1 - w, by omega⟩)) := by
          intro hc r p
          dsimp only [wireSort]
          rw [Equiv.symm_apply_apply]
          dsimp only [wireSortAux]
          have hlt : p.1 < w + w := p.2
          simp only [hlt, ↓reduceDIte]
          have hc0 : assign (Sum.inr (Sum.inr (Sum.inr 0))) = false := by
            simpa using hc 0
          have hc1 : assign (Sum.inr (Sum.inr (Sum.inr 1))) = true := by
            simpa using hc 1
          by_cases hr : r.1 < 2 ^ t
          · simp only [hr, ↓reduceDIte]
            by_cases hp0 : p.1 = 0
            · simp [hp0, hc0, inKeyBits, hr, show 0 < w by omega]
            · by_cases hp1 : p.1 < w
              · simp [hp0, hp1, inKeyBits, hr, qry]
              · simp [hp0, hp1, hc0]
          · simp only [hr, ↓reduceDIte]
            by_cases hp0 : p.1 = 0
            · simp [hp0, hc1, inKeyBits, hr, show 0 < w by omega]
            · by_cases hp1 : p.1 < w
              · simp only [hp0, hp1, ↓reduceDIte, inKeyBits, hr]
                split_ifs with hbit
                · simp [hbit, hc1]
                · simp [hbit, hc0]
              · simp [hp0, hp1]
        have hwireSortOut : ∀ (r : Fin M2) (p : Fin (w + w)),
            Sum.elim assign input (wireSort (finProdFinEquiv (r, ⟨w + w + p.1, by omega⟩))) =
              assign (Sum.inr (Sum.inl (r, ⟨p.1, by omega⟩))) := by
          intro r p
          dsimp only [wireSort]
          rw [Equiv.symm_apply_apply]
          dsimp only [wireSortAux]
          have hsub : w + w + p.1 - (w + w) = p.1 := by omega
          simp [show ¬ (w + w + p.1 < w + w) by omega, hsub]
        constructor
        · rintro ⟨⟨π, hπrec, hπord⟩, hc, hcnt0, hinc, hchk⟩
          have hkeyEq : ∀ r : Fin M2,
              bitsToNat (fun b : Fin w => Sum.elim assign input
                (wireSort (finProdFinEquiv (r, ⟨w + w + b.1, by omega⟩)))) =
              inKey (π r) := by
            intro r
            unfold inKey
            congr 1; funext b
            have hrb := congrFun (hπrec r) ⟨b.1, by omega⟩
            change Sum.elim assign input (wireSort (finProdFinEquiv (r, ⟨w + w + b.1, by omega⟩))) =
              Sum.elim assign input (wireSort (finProdFinEquiv (π r, ⟨b.1, by omega⟩))) at hrb
            rw [hrb, hwireSortIn hc (π r) ⟨b.1, by omega⟩]
            simp [b.2]
          have hπeq : π = π₀ := by
            refine strictMono_range_unique inKey π π₀ (fun i j hij => ?_) hπ₀ord
            have hord := hπord i j hij
            rwa [hkeyEq i, hkeyEq j] at hord
          subst π
          have houtKey : ∀ r : Fin M2, ∀ b : Fin w,
              assign (Sum.inr (Sum.inl (r, ⟨b.1, by omega⟩))) = inKeyBits (π₀ r) b := by
            intro r b
            have hrb := congrFun (hπrec r) ⟨b.1, by omega⟩
            change Sum.elim assign input (wireSort (finProdFinEquiv (r, ⟨w + w + b.1, by omega⟩))) =
              Sum.elim assign input (wireSort (finProdFinEquiv (π₀ r, ⟨b.1, by omega⟩))) at hrb
            rw [hwireSortOut r ⟨b.1, by omega⟩, hwireSortIn hc (π₀ r) ⟨b.1, by omega⟩] at hrb
            simpa [b.2] using hrb
          have hcntEq : ∀ r : Fin (M2 + 1), ∀ j : Fin w,
              assign (Sum.inr (Sum.inr (Sum.inl (r, j)))) = cnt₀ (r, j) := by
            intro r
            rcases r with ⟨n, hn⟩
            induction n with
            | zero =>
              intro j; simpa [cnt₀, cntNat, natToBits] using hcnt0 j
            | succ n ih =>
              intro j
              have hprev : (fun b : Fin w => assign (Sum.inr (Sum.inr (Sum.inl (⟨n, by omega⟩, b))))) =
                  natToBits w (cntNat n) := funext fun b => ih (by omega) b
              have hi := congrFun (hinc ⟨n, by omega⟩) j
              have hisD := houtKey ⟨n, by omega⟩ 0
              change assign (Sum.inr (Sum.inl (⟨n, by omega⟩, ⟨0, by omega⟩))) =
                inKeyBits (π₀ ⟨n, by omega⟩) 0 at hisD
              rw [hisD] at hi
              have hcast : (⟨n, by omega⟩ : Fin M2).castSucc = ⟨n, by omega⟩ := Fin.ext rfl
              have hsucc : (⟨n, by omega⟩ : Fin M2).succ = ⟨n + 1, hn⟩ := Fin.ext rfl
              rw [hsucc, hcast, hprev] at hi
              rw [hi]
              simp only [cnt₀, hcnt_step ⟨n, by omega⟩]
              have hlt := hcntNat_lt ⟨n, by omega⟩
              rw [bitsToNat_natToBits hlt]
              cases hbit : inKeyBits (π₀ ⟨n, by omega⟩) 0
              · simp [M2, w]
              · simp [natToBits]
          have hgamEq : ∀ z : Fin (2 ^ t), ∀ j : Fin w,
              assign (Sum.inl (z, j)) = gamma₀ (z, j) := by
            intro z j
            let r := posDict z
            have hchk_r := hchk (r, j)
            have hisD : assign (Sum.inr (Sum.inl (r, ⟨0, by omega⟩))) = true := by
              have h0k := houtKey r 0
              change assign (Sum.inr (Sum.inl (r, ⟨0, by omega⟩))) = inKeyBits (π₀ r) 0 at h0k
              rw [h0k, hisDict_iff]; simp [r, posDict]
            rw [hisD] at hchk_r
            rcases hchk_r with hbad | hgood
            · exact Bool.noConfusion hbad
            · have hout_v := congrFun (hπrec r) ⟨w + j.1, by omega⟩
              change Sum.elim assign input (wireSort (finProdFinEquiv (r, ⟨w + w + (w + j.1), by omega⟩))) =
                Sum.elim assign input (wireSort (finProdFinEquiv (π₀ r, ⟨w + j.1, by omega⟩))) at hout_v
              rw [hwireSortOut r ⟨w + j.1, by omega⟩, hwireSortIn hc (π₀ r) ⟨w + j.1, by omega⟩] at hout_v
              have hπr : (π₀ r).1 = 2 ^ t + z.1 := by simp [r, posDict]
              have hge : ¬ ((π₀ r).1 < 2 ^ t) := by omega
              have hsub1 : (π₀ r).1 - 2 ^ t = z.1 := by omega
              have hsub2 : w + j.1 - w = j.1 := by omega
              simp only [show ¬ (w + j.1 < w) by omega, hge, ↓reduceDIte] at hout_v
              have hz_eq : (⟨(π₀ r).1 - 2 ^ t, by omega⟩ : Fin (2 ^ t)) = z := Fin.ext hsub1
              have hj_eq : (⟨w + j.1 - w, by omega⟩ : Fin w) = j := Fin.ext hsub2
              rw [hz_eq, hj_eq] at hout_v
              rw [← hout_v, hgood, hcntEq r.castSucc j]
              simp [cnt₀, gamma₀, r, hcnt_posDict z]
          funext v
          rcases v with ⟨z, j⟩ | ⟨r, p⟩ | ⟨r, j⟩ | b
          · exact hgamEq z j
          · have hrp := congrFun (hπrec r) ⟨p.1, by omega⟩
            change Sum.elim assign input (wireSort (finProdFinEquiv (r, ⟨w + w + p.1, by omega⟩))) =
              Sum.elim assign input (wireSort (finProdFinEquiv (π₀ r, ⟨p.1, by omega⟩))) at hrp
            rw [hwireSortOut r ⟨p.1, by omega⟩, hwireSortIn hc (π₀ r) ⟨p.1, by omega⟩] at hrp
            rw [hrp]
            simp only [assign₀, outRow₀, inRec₀, Sum.elim_inr, Sum.elim_inl]
            split_ifs with hp1 hr1
            · rfl
            · rfl
            · exact hgamEq _ _
          · exact hcntEq r j
          · exact hc b
        · rintro rfl
          have hc₀ : ∀ b : Fin 2, assign₀ (Sum.inr (Sum.inr (Sum.inr b))) = (b.1 == 1) := fun _ => rfl
          refine ⟨⟨π₀, fun r => funext fun p => ?_, fun i j hij => ?_⟩, hc₀,
            fun j => by simp [assign₀, cnt₀, cntNat, natToBits], fun r => funext fun j => ?_,
            fun ⟨r, j⟩ => ?_⟩
          · rw [hwireSortOut r ⟨p.1, p.2⟩, hwireSortIn hc₀ (π₀ r) ⟨p.1, p.2⟩]
            rfl
          · have hk : ∀ r : Fin M2,
                bitsToNat (fun b : Fin w => Sum.elim assign₀ input
                  (wireSort (finProdFinEquiv (r, ⟨w + w + b.1, by omega⟩)))) = inKey (π₀ r) := by
              intro r; unfold inKey; congr 1; funext b
              rw [hwireSortOut r ⟨b.1, by omega⟩]; simp [assign₀, outRow₀, inRec₀, b.2]
            rw [hk i, hk j]
            exact hπ₀ord i j hij
          · have h0r : assign₀ (Sum.inr (Sum.inl (r, ⟨0, by omega⟩))) = inKeyBits (π₀ r) 0 := by
              simp only [assign₀, outRow₀, inRec₀, Sum.elim_inr, Sum.elim_inl]
              rw [dif_pos (show 0 < w by omega)]; rfl
            rw [h0r]
            simp only [assign₀, cnt₀, Sum.elim_inr, Sum.elim_inl, Fin.val_succ, Fin.val_castSucc]
            have hlt : cntNat r.1 < 2 ^ w := hcntNat_lt r.castSucc
            rw [hcnt_step r, bitsToNat_natToBits hlt]
            cases hbit : inKeyBits (π₀ r) 0
            · simp [M2, w]
            · simp [natToBits]
          · have h0r : assign₀ (Sum.inr (Sum.inl (r, ⟨0, by omega⟩))) = inKeyBits (π₀ r) 0 := by
              simp only [assign₀, outRow₀, inRec₀, Sum.elim_inr, Sum.elim_inl]
              rw [dif_pos (show 0 < w by omega)]; rfl
            rw [h0r]
            simp only [assign₀, outRow₀, inRec₀, cnt₀, Sum.elim_inr, Sum.elim_inl,
              show ¬ (w + j.1 < w) by omega, ↓reduceDIte, Fin.val_castSucc]
            by_cases hD : inKeyBits (π₀ r) 0 = true
            · right
              have hge := (hisDict_iff r).mp hD
              let z : Fin (2 ^ t) := ⟨(π₀ r).1 - 2 ^ t, by omega⟩
              have hr_eq : r = posDict z := by
                apply π₀.injective
                simp only [posDict, Equiv.apply_symm_apply]
                exact Fin.ext (show (π₀ r).1 = 2 ^ t + z.1 by dsimp [z]; omega)
              have hcnt_r : cntNat r.1 = mult z := by rw [hr_eq, hcnt_posDict z]
              have hsub : w + j.1 - w = j.1 := by omega
              simp only [show ¬ ((π₀ r).1 < 2 ^ t) by omega, ↓reduceDIte]
              have hj_eq : (⟨w + j.1 - w, by omega⟩ : Fin w) = j := Fin.ext hsub
              rw [hj_eq, hcnt_r]
            · left; exact Bool.eq_false_iff.mpr hD
      rw [← hvalid]
      have hscal :
          (∏ p : Fin (2 ^ t) × Fin w,
            match assign (Sum.inl (p.1, p.2)) with
            | true => (f (natToBits t p.1.1)) ^ (2 ^ p.2.1)
            | false => 1) =
          ∏ z : Fin (2 ^ t), ∏ j : Fin w,
            match assign (Sum.inl (z, j)) with
            | true => (f (natToBits t z.1)) ^ (2 ^ j.1)
            | false => 1 := Fintype.prod_prod_type _
      rw [← hscal]
      simp only [mul_assoc]
      congr 1; congr 1; congr 1; congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      exact ite_one_zero_congr (by rw [Nat.add_comm 1 (bitsToNat _)])
    simp_rw [hprod_split]
    rw [sum_eq_single_univ assign₀]
    · simp only [↓reduceIte, one_mul, assign₀, gamma₀, Sum.elim_inl]
      have hpow : ∀ z : Fin (2 ^ t),
          (∏ j : Fin w, match natToBits w (mult z) j with
            | true => (f (natToBits t z.1)) ^ (2 ^ j.1)
            | false => 1) =
          (f (natToBits t z.1)) ^ (mult z) := by
        intro z
        have hltw : mult z < 2 ^ w := by
          have hm := hmult_le z
          have h2 : 2 ^ w = 2 * 2 ^ t := by dsimp [w]; rw [pow_succ']
          have hpos := Nat.two_pow_pos t
          omega
        rw [prod_bit_pow, bitsToNat_natToBits hltw]
      simp_rw [hpow]
      symm
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin (2 ^ t) =>
          (⟨bitsToNat (qry i), bitsToNat_lt _⟩ : Fin (2 ^ t)))
        (t := (Finset.univ : Finset (Fin (2 ^ t)))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun z _ => ?_
      have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 ^ t) =>
          (⟨bitsToNat (qry i), bitsToNat_lt _⟩ : Fin (2 ^ t)) = z),
          f (qry i) = f (natToBits t z.1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        congr 1
        rw [← natToBits_bitsToNat (qry i), ← congrArg Fin.val hi]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      dsimp only [mult]
      congr 1; ext i; simp [Fin.ext_iff]
    · intro assign hne; simp [hne]
  · -- Size bound
    let B := 2 ^ t * (t + 1)
    have hsum : ∑ m : ModT, (M.net m).size ≤ N_sort.size + 250 * B := by
      simp only [ModT, Fintype.sum_sum_type, M, Finset.sum_const, Finset.card_univ,
        Fintype.card_unique, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, one_mul,
        pinNet, pred3Net, scalarBitNet, primNet_size]
      have hincSz := incOrResetNet_size K w
      have h1 : M2 * (incOrResetNet K w).size ≤ 200 * B := by
        calc M2 * (incOrResetNet K w).size
            ≤ (2 * 2 ^ t) * (50 * (w + 1)) := by rw [hM2]; exact Nat.mul_le_mul le_rfl hincSz
          _ ≤ (2 * 2 ^ t) * (100 * w) := by
              apply Nat.mul_le_mul_left; dsimp [w]; omega
          _ = 200 * B := by dsimp [B, w]; ring
      have h2t : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have h2 : 2 * (1 + 1) ≤ 4 * B := by
        have hB : 1 ≤ B := by dsimp [B]; exact Nat.mul_pos h2t (by omega)
        omega
      have h3 : w * (1 + 1) ≤ 2 * B := by
        calc w * (1 + 1) = 2 * (1 * (t + 1)) := by dsimp [w]; ring
          _ ≤ 2 * (2 ^ t * (t + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h2t)
      have h4 : M2 * w * (1 + 3) = 8 * B := by rw [hM2]; dsimp [B, w]; ring
      have h5 : 2 ^ t * w * (1 + 1) = 2 * B := by dsimp [B, w]; ring
      omega
    have hcard : Fintype.card IntV ≤ 10 * B := by
      simp only [IntV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h2t : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hA : 2 ^ t * w = B := by dsimp [B, w]
      have hB : M2 * (2 * w) = 4 * B := by rw [hM2]; dsimp [B, w]; ring
      have hC : (M2 + 1) * w ≤ 3 * B := by
        rw [hM2]; dsimp [B, w]
        calc (2 * 2 ^ t + 1) * (t + 1) ≤ (3 * 2 ^ t) * (t + 1) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 3 * (2 ^ t * (t + 1)) := by ring
      have hD : 2 ≤ 2 * B := by
        have hB1 : 1 ≤ B := by dsimp [B]; exact Nat.mul_pos h2t (by omega)
        omega
      omega
    have hext : 2 ^ t * t ≤ B := by dsimp [B]; exact Nat.mul_le_mul_left _ (by omega)
    rw [hSsize] at hsum
    have hfin : Net.size ≤ 3 * netVol k (sortFun k (t + 1) (t + 1) (t + 1)) + 800 * B := by omega
    simpa [B, mul_assoc] using hfin

/-- Sum of vertex degrees of any `TensorNet` is at most `2 * T.size`. -/
private lemma tensorNet_sum_deg_le {K : Type} [Field K] {nExt : ℕ} (T : TensorNet K nExt) :
    (∑ v : Fin T.numVerts, T.deg v) ≤ 2 * T.size := by
  have h1 : (∑ v : Fin T.numVerts, T.deg v) =
      (Finset.univ : Finset (Σ v : Fin T.numVerts, Fin (T.deg v))).card := by
    rw [Finset.card_univ, Fintype.card_sigma]
    simp [Fintype.card_fin]
  have h2 : (Finset.univ : Finset (Σ v : Fin T.numVerts, Fin (T.deg v))).card =
      ∑ w : Fin T.numIntEdges ⊕ Fin nExt,
        (Finset.univ.filter fun vp : Σ v : Fin T.numVerts, Fin (T.deg v) =>
          T.wire vp.1 vp.2 = w).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext vp; simp
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro vp h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
      exact hne (h1'.symm.trans h2')
  rw [h1, h2, Fintype.sum_sum_type]
  have hint : (∑ e : Fin T.numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin T.numVerts, Fin (T.deg v) =>
        T.wire vp.1 vp.2 = Sum.inl e).card) ≤ 2 * T.numIntEdges := by
    calc _ ≤ ∑ _ : Fin T.numIntEdges, 2 := Finset.sum_le_sum fun e _ => T.int_deg_le_two e
      _ = 2 * T.numIntEdges := by simp [mul_comm]
  have hext : (∑ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : Fin T.numVerts, Fin (T.deg v) =>
        T.wire vp.1 vp.2 = Sum.inr b).card) ≤ nExt := by
    calc _ ≤ ∑ _ : Fin nExt, 1 := Finset.sum_le_sum fun b _ => T.ext_deg_le_one b
      _ = nExt := by simp
  simp only [TensorNet.size]
  omega

/-- Step 3 (Batched lookup): given a subquadratic sorting bound for `Sort(h, h, h)` over `k`,
any `K`-network `T` (`ι : k →+* K`) of max degree `≤ u` has `vol_K(T^{⊗ 2^u}) ≤ C_lk · 2^u · T.size · (1 + u)^κ`. -/
private lemma batched_lookup_of_sort_bound
    (k : Type) [Field k] (κ C₂ : ℝ) (hκ0 : 0 < κ) (hC₂ : 0 < C₂)
    (hSort : ∀ h : ℕ, 1 ≤ h →
      (netVol k (sortFun k h h h) : ℝ) ≤ C₂ * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) :
    ∃ C_lk : ℝ, 0 < C_lk ∧
      ∀ (K : Type) [Field K], (k →+* K) → ∀ (nExt u : ℕ) (T : TensorNet K nExt),
        (∀ v : Fin T.numVerts, T.deg v ≤ u) →
        (netVol K (tensorPowFun (2 ^ u) T.eval) : ℝ) ≤
          C_lk * (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ) := by
  refine ⟨100 * C₂ + 15000, by linarith, ?_⟩
  intro K _ ι nExt u T hdeg
  -- For each vertex `v`, pick a trivalent gadget of arity `2^(T.deg v) * T.deg v`
  have hgad : ∀ v : Fin T.numVerts,
      ∃ G : TensorNet K (2 ^ T.deg v * T.deg v),
        G.isTrivalent ∧
        (∀ x : Fin (2 ^ T.deg v * T.deg v) → Bool,
          G.eval x = ∏ i : Fin (2 ^ T.deg v),
            T.table v (fun p : Fin (T.deg v) => x (finProdFinEquiv (i, p)))) ∧
        (if T.deg v = 0 then G.size ≤ 1
         else G.size ≤ 3 * netVol k (sortFun k (T.deg v + 1) (T.deg v + 1) (T.deg v + 1)) +
           800 * 2 ^ T.deg v * (T.deg v + 1)) := by
    intro v
    by_cases hv0 : T.deg v = 0
    · refine ⟨primNet (2 ^ T.deg v * T.deg v) (fun _ => T.table v (fun p => Fin.elim0 (hv0 ▸ p))),
        primNet_isTrivalent _ (by simp [hv0]) _, ?_, ?_⟩
      · intro x
        rw [primNet_eval]
        have hpow : 2 ^ T.deg v = 1 := by simp [hv0]
        rw [Finset.prod_eq_single ⟨0, by omega⟩]
        · congr 1; funext p; exact Fin.elim0 (hv0 ▸ p)
        · intro i _ hi; exact absurd (Fin.ext (by omega)) hi
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hv0, primNet_size]
    · have ht1 : 1 ≤ T.deg v := Nat.pos_of_ne_zero hv0
      obtain ⟨G, hGt, hGe, hGs⟩ := batchedTableNet_exists ι (T.deg v) ht1 (T.table v)
      exact ⟨G, hGt, hGe, by simp [hv0, hGs]⟩
  let gad (v : Fin T.numVerts) : TensorNet K (2 ^ T.deg v * T.deg v) := (hgad v).choose
  have hgad_triv : ∀ v, (gad v).isTrivalent := fun v => (hgad v).choose_spec.1
  have hgad_eval : ∀ v x, (gad v).eval x =
      ∏ i : Fin (2 ^ T.deg v), T.table v (fun p => x (finProdFinEquiv (i, p))) :=
    fun v => (hgad v).choose_spec.2.1
  have hgad_size : ∀ v,
      (if T.deg v = 0 then (gad v).size ≤ 1
       else (gad v).size ≤ 3 * netVol k (sortFun k (T.deg v + 1) (T.deg v + 1) (T.deg v + 1)) +
         800 * 2 ^ T.deg v * (T.deg v + 1)) :=
    fun v => (hgad v).choose_spec.2.2
  -- Partition `Fin (2^u)` into `Fin (2^(u - T.deg v)) × Fin (2^(T.deg v))` for each vertex `v`
  let splitEquiv (v : Fin T.numVerts) : Fin (2 ^ (u - T.deg v)) × Fin (2 ^ T.deg v) ≃ Fin (2 ^ u) :=
    finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.sub_add_cancel (hdeg v)]))
  let IntV := Fin (2 ^ u) × Fin T.numIntEdges
  let ModT := Σ v : Fin T.numVerts, Fin (2 ^ (u - T.deg v))
  let wireModAux (v : Fin T.numVerts) (g : Fin (2 ^ (u - T.deg v)))
      (i : Fin (2 ^ T.deg v)) (p : Fin (T.deg v)) : IntV ⊕ Fin (2 ^ u * nExt) :=
    let r : Fin (2 ^ u) := splitEquiv v (g, i)
    match T.wire v p with
    | Sum.inl e => Sum.inl (r, e)
    | Sum.inr b => Sum.inr (finProdFinEquiv (r, b))
  let M : AbstractModNet K (2 ^ u * nExt) IntV ModT :=
    { arity m := 2 ^ T.deg m.1 * T.deg m.1
      net m := gad m.1
      triv m := hgad_triv m.1
      wire m q :=
        let ip := finProdFinEquiv.symm q
        wireModAux m.1 m.2 ip.1 ip.2 }
  have heval : M.eval = tensorPowFun (2 ^ u) T.eval := by
    funext x
    rw [AbstractModNet.eval]
    unfold tensorPowFun
    let eInt : (IntV → Bool) ≃ (Fin (2 ^ u) → Fin T.numIntEdges → Bool) :=
      { toFun := fun f r e => f (r, e)
        invFun := fun g re => g re.1 re.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [sum_reindex_equiv eInt.symm]
    symm
    simp only [TensorNet.eval]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun assign _ => ?_
    symm
    have hvProd : ∀ v : Fin T.numVerts,
        (∏ g : Fin (2 ^ (u - T.deg v)),
          (M.net ⟨v, g⟩).eval (fun q => Sum.elim (eInt.symm assign) x (M.wire ⟨v, g⟩ q))) =
        ∏ r : Fin (2 ^ u),
          T.table v (fun p => Sum.elim (assign r) (fun b => x (finProdFinEquiv (r, b))) (T.wire v p)) := by
      intro v
      dsimp only [M]
      simp_rw [hgad_eval]
      rw [← Fintype.prod_prod_type']
      rw [← (splitEquiv v).prod_comp]
      refine Finset.prod_congr rfl fun gi _ => ?_
      congr 1; funext p
      rw [Equiv.symm_apply_apply]
      dsimp only [wireModAux]
      cases hw : T.wire v p <;> rfl
    calc (∏ m : ModT, (M.net m).eval (fun q => Sum.elim (eInt.symm assign) x (M.wire m q)))
        = ∏ v : Fin T.numVerts, ∏ g : Fin (2 ^ (u - T.deg v)),
            (M.net ⟨v, g⟩).eval (fun q => Sum.elim (eInt.symm assign) x (M.wire ⟨v, g⟩ q)) :=
          Fintype.prod_sigma _
      _ = ∏ v : Fin T.numVerts, ∏ r : Fin (2 ^ u),
            T.table v (fun p => Sum.elim (assign r) (fun b => x (finProdFinEquiv (r, b))) (T.wire v p)) :=
          Finset.prod_congr rfl fun v _ => hvProd v
      _ = ∏ r : Fin (2 ^ u), ∏ v : Fin T.numVerts,
            T.table v (fun p => Sum.elim (assign r) (fun b => x (finProdFinEquiv (r, b))) (T.wire v p)) :=
          Finset.prod_comm
  have hvol := M.netVol_le heval
  -- Cast `hvol` to `ℝ` and bound each term!
  have hpow_ge1 : (1 : ℝ) ≤ (1 + (u : ℝ)) ^ κ := by
    exact Real.one_le_rpow (by linarith) (le_of_lt hκ0)
  have hvolR : (netVol K (tensorPowFun (2 ^ u) T.eval) : ℝ) ≤
      3 * (∑ v : Fin T.numVerts, ((2 ^ (u - T.deg v) : ℕ) : ℝ) * ((gad v).size : ℝ)) +
      (2 ^ u : ℝ) * (T.numIntEdges : ℝ) + (2 ^ u : ℝ) * (nExt : ℝ) := by
    have hsumMod : ∑ m : ModT, (M.net m).size =
        ∑ v : Fin T.numVerts, 2 ^ (u - T.deg v) * (gad v).size := by
      simp only [ModT, Fintype.sum_sigma, M, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hcardInt : Fintype.card IntV = 2 ^ u * T.numIntEdges := by
      simp [IntV]
    rw [hsumMod, hcardInt] at hvol
    exact_mod_cast hvol
  -- Bound per-vertex contribution in `ℝ`
  have hvert : ∀ v : Fin T.numVerts,
      ((2 ^ (u - T.deg v) : ℕ) : ℝ) * ((gad v).size : ℝ) ≤
      (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) *
        (if T.deg v = 0 then (1 : ℝ) else (12 * C₂ + 1600) * (T.deg v : ℝ)) := by
    intro v
    by_cases hv0 : T.deg v = 0
    · rw [if_pos hv0]
      have hs : (gad v).size ≤ 1 := by simpa [hv0] using hgad_size v
      have hsR : ((gad v).size : ℝ) ≤ 1 := by exact_mod_cast hs
      simp only [hv0, Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      have h2u : (0 : ℝ) ≤ (2 ^ u : ℝ) := by positivity
      calc (2 ^ u : ℝ) * ((gad v).size : ℝ)
          ≤ (2 ^ u : ℝ) * 1 := mul_le_mul_of_nonneg_left hsR h2u
        _ ≤ (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) := mul_le_mul_of_nonneg_left hpow_ge1 h2u
    · rw [if_neg hv0]
      have ht1 : 1 ≤ T.deg v := Nat.pos_of_ne_zero hv0
      have htu : T.deg v ≤ u := hdeg v
      have hs : (gad v).size ≤
          3 * netVol k (sortFun k (T.deg v + 1) (T.deg v + 1) (T.deg v + 1)) +
          800 * 2 ^ T.deg v * (T.deg v + 1) := by simpa [hv0] using hgad_size v
      have hsR : ((gad v).size : ℝ) ≤
          3 * (netVol k (sortFun k (T.deg v + 1) (T.deg v + 1) (T.deg v + 1)) : ℝ) +
          800 * (2 ^ T.deg v : ℝ) * ((T.deg v + 1 : ℕ) : ℝ) := by exact_mod_cast hs
      have hsort_v := hSort (T.deg v + 1) (by omega)
      have hpow_split : ((2 ^ (u - T.deg v) : ℕ) : ℝ) * (2 ^ T.deg v : ℝ) = (2 ^ u : ℝ) := by
        norm_cast
        rw [← pow_add, Nat.sub_add_cancel htu]
      have hpow_split1 : ((2 ^ (u - T.deg v) : ℕ) : ℝ) * (2 ^ (T.deg v + 1) : ℝ) =
          2 * (2 ^ u : ℝ) := by
        rw [pow_succ', ← mul_assoc, mul_comm ((2 ^ (u - T.deg v) : ℕ) : ℝ) 2, mul_assoc, hpow_split]
      have ht1R : (1 : ℝ) ≤ (T.deg v : ℝ) := by exact_mod_cast ht1
      have htuR : ((T.deg v + 1 : ℕ) : ℝ) ≤ 1 + (u : ℝ) := by
        have : T.deg v + 1 ≤ 1 + u := by omega
        exact_mod_cast this
      have ht2R : ((T.deg v + 1 : ℕ) : ℝ) ≤ 2 * (T.deg v : ℝ) := by
        push_cast; linarith
      have hrpow_le : (((T.deg v + 1 : ℕ) : ℝ) ^ (1 + κ)) ≤
          2 * (T.deg v : ℝ) * ((1 + (u : ℝ)) ^ κ) := by
        have hpos : (0 : ℝ) < ((T.deg v + 1 : ℕ) : ℝ) := by positivity
        rw [Real.rpow_add hpos, Real.rpow_one]
        have hκle : (((T.deg v + 1 : ℕ) : ℝ) ^ κ) ≤ ((1 + (u : ℝ)) ^ κ) :=
          Real.rpow_le_rpow (le_of_lt hpos) htuR (le_of_lt hκ0)
        exact mul_le_mul ht2R hκle (by positivity) (by positivity)
      have hlin_le : ((T.deg v + 1 : ℕ) : ℝ) ≤ 2 * (T.deg v : ℝ) * ((1 + (u : ℝ)) ^ κ) := by
        calc ((T.deg v + 1 : ℕ) : ℝ) ≤ 2 * (T.deg v : ℝ) := ht2R
          _ = 2 * (T.deg v : ℝ) * 1 := (mul_one _).symm
          _ ≤ 2 * (T.deg v : ℝ) * ((1 + (u : ℝ)) ^ κ) :=
              mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
      have h2sub : (0 : ℝ) ≤ ((2 ^ (u - T.deg v) : ℕ) : ℝ) := by positivity
      calc ((2 ^ (u - T.deg v) : ℕ) : ℝ) * ((gad v).size : ℝ)
          ≤ ((2 ^ (u - T.deg v) : ℕ) : ℝ) *
              (3 * (C₂ * (2 ^ (T.deg v + 1) : ℝ) * (((T.deg v + 1 : ℕ) : ℝ) ^ (1 + κ))) +
               800 * (2 ^ T.deg v : ℝ) * ((T.deg v + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (hsR.trans ?_) h2sub
            linarith [hsort_v]
        _ = 3 * C₂ * (((2 ^ (u - T.deg v) : ℕ) : ℝ) * (2 ^ (T.deg v + 1) : ℝ)) *
              (((T.deg v + 1 : ℕ) : ℝ) ^ (1 + κ)) +
            800 * (((2 ^ (u - T.deg v) : ℕ) : ℝ) * (2 ^ T.deg v : ℝ)) *
              ((T.deg v + 1 : ℕ) : ℝ) := by ring
        _ = 6 * C₂ * (2 ^ u : ℝ) * (((T.deg v + 1 : ℕ) : ℝ) ^ (1 + κ)) +
            800 * (2 ^ u : ℝ) * ((T.deg v + 1 : ℕ) : ℝ) := by
            rw [hpow_split1, hpow_split]; ring
        _ ≤ 6 * C₂ * (2 ^ u : ℝ) * (2 * (T.deg v : ℝ) * ((1 + (u : ℝ)) ^ κ)) +
            800 * (2 ^ u : ℝ) * (2 * (T.deg v : ℝ) * ((1 + (u : ℝ)) ^ κ)) := by
            have hA := mul_le_mul_of_nonneg_left hrpow_le (show 0 ≤ 6 * C₂ * (2 ^ u : ℝ) by positivity)
            have hB := mul_le_mul_of_nonneg_left hlin_le (show 0 ≤ 800 * (2 ^ u : ℝ) by positivity)
            linarith
        _ = (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) * ((12 * C₂ + 1600) * (T.deg v : ℝ)) := by ring
  -- Sum per-vertex bounds over all `v : Fin T.numVerts`
  have hsumVert : (∑ v : Fin T.numVerts, ((2 ^ (u - T.deg v) : ℕ) : ℝ) * ((gad v).size : ℝ)) ≤
      (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) * ((24 * C₂ + 3201) * (T.size : ℝ)) := by
    calc ∑ v : Fin T.numVerts, ((2 ^ (u - T.deg v) : ℕ) : ℝ) * ((gad v).size : ℝ)
        ≤ ∑ v : Fin T.numVerts, (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) *
            (if T.deg v = 0 then (1 : ℝ) else (12 * C₂ + 1600) * (T.deg v : ℝ)) :=
          Finset.sum_le_sum fun v _ => hvert v
      _ = (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) *
            ∑ v : Fin T.numVerts,
              (if T.deg v = 0 then (1 : ℝ) else (12 * C₂ + 1600) * (T.deg v : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) *
            ∑ v : Fin T.numVerts, (1 + (12 * C₂ + 1600) * (T.deg v : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
          split_ifs
          · have : (0 : ℝ) ≤ (12 * C₂ + 1600) * (T.deg v : ℝ) := by positivity
            linarith
          · linarith
      _ = (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) *
            ((T.numVerts : ℝ) + (12 * C₂ + 1600) * (∑ v : Fin T.numVerts, (T.deg v : ℝ))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      _ ≤ (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) * ((24 * C₂ + 3201) * (T.size : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnv : (T.numVerts : ℝ) ≤ (T.size : ℝ) := by
            have : T.numVerts ≤ T.size := by simp [TensorNet.size]; omega
            exact_mod_cast this
          have hdg : (∑ v : Fin T.numVerts, (T.deg v : ℝ)) ≤ 2 * (T.size : ℝ) := by
            have := tensorNet_sum_deg_le T
            exact_mod_cast this
          have hmul : (12 * C₂ + 1600) * (∑ v : Fin T.numVerts, (T.deg v : ℝ)) ≤
              (12 * C₂ + 1600) * (2 * (T.size : ℝ)) :=
            mul_le_mul_of_nonneg_left hdg (by positivity)
          linarith
  have hedge : (2 ^ u : ℝ) * (T.numIntEdges : ℝ) + (2 ^ u : ℝ) * (nExt : ℝ) ≤
      (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) * (T.size : ℝ) := by
    have hle : (T.numIntEdges : ℝ) + (nExt : ℝ) ≤ (T.size : ℝ) := by
      have : T.numIntEdges + nExt ≤ T.size := by simp [TensorNet.size]
      exact_mod_cast this
    calc (2 ^ u : ℝ) * (T.numIntEdges : ℝ) + (2 ^ u : ℝ) * (nExt : ℝ)
        = (2 ^ u : ℝ) * ((T.numIntEdges : ℝ) + (nExt : ℝ)) := by ring
      _ ≤ (2 ^ u : ℝ) * (T.size : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 ^ u : ℝ) * 1 * (T.size : ℝ) := by ring
      _ ≤ (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) * (T.size : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge1 (by positivity))
            (by positivity)
  calc (netVol K (tensorPowFun (2 ^ u) T.eval) : ℝ)
      ≤ 3 * ((2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) * ((24 * C₂ + 3201) * (T.size : ℝ))) +
          (2 ^ u : ℝ) * ((1 + (u : ℝ)) ^ κ) * (T.size : ℝ) := by linarith [hvolR, hsumVert, hedge]
    _ = (72 * C₂ + 9604) * (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ) := by ring
    _ ≤ (100 * C₂ + 15000) * (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ) := by
        have : (0 : ℝ) ≤ (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ) := by positivity
        nlinarith

/-! ## Section 6: Step 2 — Subquadratic Routing & Sorting from Wide Routing -/

/-! ### Section 6.1: Elementary asymptotic parameters and tape-length bounds -/

private lemma sq_le_two_pow (q : ℕ) (hq : 4 ≤ q) : q ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    have h2 : 2 * k ^ 2 ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
    have h3 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    omega

private lemma pow_le_two_pow_eventually (C d : ℕ) :
    ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → C * t ^ d ≤ 2 ^ t := by
  let D := d + 1
  let Q := max (2 * D) 4
  refine ⟨max C (D * Q), fun t ht => ?_⟩
  have hCt : C ≤ t := le_trans (le_max_left _ _) ht
  have hDQ : D * Q ≤ t := le_trans (le_max_right _ _) ht
  have hDpos : 0 < D := Nat.succ_pos d
  let q := t / D
  have hqQ : Q ≤ q := by
    rw [Nat.le_div_iff_mul_le hDpos]
    rwa [mul_comm]
  have hq4 : 4 ≤ q := le_trans (le_max_right _ _) hqQ
  have hq2D : 2 * D ≤ q := le_trans (le_max_left _ _) hqQ
  have hlt : t ≤ D * (q + 1) := by
    have hmod : t % D < D := Nat.mod_lt t hDpos
    have hdiv : D * q + t % D = t := Nat.div_add_mod t D
    have hmul : D * (q + 1) = D * q + D := by ring
    omega
  have hstep : D * (q + 1) ≤ 2 ^ q := by
    calc D * (q + 1) ≤ D * (2 * q) := Nat.mul_le_mul_left D (by omega)
      _ = (2 * D) * q := by ring
      _ ≤ q * q := Nat.mul_le_mul_right q hq2D
      _ = q ^ 2 := (sq q).symm
      _ ≤ 2 ^ q := sq_le_two_pow q hq4
  have htd : t ^ D ≤ 2 ^ t := by
    calc t ^ D ≤ (2 ^ q) ^ D := Nat.pow_le_pow_left (le_trans hlt hstep) D
      _ = 2 ^ (q * D) := (pow_mul 2 q D).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; exact Nat.mul_div_le t D)
  calc C * t ^ d ≤ t * t ^ d := Nat.mul_le_mul_right _ hCt
    _ = t ^ D := by rw [pow_succ']
    _ ≤ 2 ^ t := htd

private lemma one_add_pow_le_two (n : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (h2nx : 2 * (n : ℝ) * x ≤ 1) :
    (1 + x) ^ n ≤ 2 := by
  by_cases hn : n = 0
  · subst hn; norm_num
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hx_le : x ≤ 1 / 2 := by nlinarith
  have hprod : (1 + x) ^ n * (1 - x) ^ n ≤ 1 := by
    rw [← mul_pow]
    have hsq : (1 + x) * (1 - x) ≤ 1 := by nlinarith
    have hnn : 0 ≤ (1 + x) * (1 - x) := by nlinarith
    calc ((1 + x) * (1 - x)) ^ n ≤ (1 : ℝ) ^ n := pow_le_pow_left₀ hnn hsq n
      _ = 1 := one_pow n
  have hbern : 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) n
    simpa [sub_eq_add_neg, mul_neg] using h
  have hhalf : (1 / 2 : ℝ) ≤ (1 - x) ^ n := by linarith
  have hpos1 : (0 : ℝ) ≤ (1 + x) ^ n := by positivity
  nlinarith

/-- Tape length after `p` radix passes starting from `2 * 2^h` slots. -/
private def tapeLen (h σ β : ℕ) : ℕ → ℕ
  | 0 => 2 * 2 ^ h
  | p + 1 =>
    let B₀ := 2 ^ (2 * σ)
    ((tapeLen h σ β p + B₀ - 1) / B₀) * (B₀ + 2 ^ σ * β)

private lemma tapeLen_pos (h σ β p : ℕ) : 1 ≤ tapeLen h σ β p := by
  induction p with
  | zero =>
    simp only [tapeLen]
    have := Nat.two_pow_pos h
    omega
  | succ p ih =>
    simp only [tapeLen]
    have hB : 1 ≤ 2 ^ (2 * σ) := Nat.two_pow_pos _
    have hm : 1 ≤ (tapeLen h σ β p + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ) := by
      rw [Nat.le_div_iff_mul_le hB]; omega
    exact Nat.mul_pos hm (by omega)

private lemma tapeLen_dvd_beta (h σ β p : ℕ) (hβ_dvd : β ∣ 2 ^ (2 * σ)) :
    β ∣ tapeLen h σ β (p + 1) := by
  simp only [tapeLen]
  exact dvd_mul_of_dvd_right (dvd_add hβ_dvd (dvd_mul_left β _)) _

private lemma tapeLen_bound (h σ β n_p : ℕ)
    (h1 : 2 * n_p * β ≤ 2 ^ σ)
    (h2 : n_p * 2 ^ (2 * σ) ≤ 2 ^ h) :
    ∀ p ≤ n_p, tapeLen h σ β p ≤ 6 * 2 ^ h := by
  let B₀ : ℕ := 2 ^ (2 * σ)
  let α : ℝ := 1 + (β : ℝ) / (2 ^ σ : ℝ)
  have hα1 : 1 ≤ α := by
    dsimp only [α]
    have : (0 : ℝ) ≤ (β : ℝ) / (2 ^ σ : ℝ) := by positivity
    linarith
  have hrec : ∀ p : ℕ, (tapeLen h σ β p : ℝ) ≤
      (2 * (2 ^ h : ℝ) + (p : ℝ) * (B₀ : ℝ)) * α ^ p := by
    intro p
    induction p with
    | zero => simp [tapeLen]
    | succ p ih =>
      have hBpos : 1 ≤ B₀ := Nat.two_pow_pos _
      have hmul_le : ((tapeLen h σ β p + B₀ - 1) / B₀) * B₀ ≤ tapeLen h σ β p + B₀ := by
        have h1' : ((tapeLen h σ β p + B₀ - 1) / B₀) * B₀ ≤ tapeLen h σ β p + B₀ - 1 := by
          rw [mul_comm]; exact Nat.mul_div_le _ _
        omega
      have hB_eq : ((B₀ + 2 ^ σ * β : ℕ) : ℝ) = (B₀ : ℝ) * α := by
        dsimp only [B₀, α]
        have h2s : (2 ^ (2 * σ) : ℝ) = (2 ^ σ : ℝ) * (2 ^ σ : ℝ) := by
          rw [two_mul, pow_add]
        have h2ne : (2 ^ σ : ℝ) ≠ 0 := by positivity
        push_cast
        rw [h2s]
        field_simp [h2ne]
      have hstepN : (tapeLen h σ β (p + 1) : ℝ) =
          (((tapeLen h σ β p + B₀ - 1) / B₀ : ℕ) : ℝ) * (B₀ : ℝ) * α := by
        simp only [tapeLen]
        push_cast
        rw [show ((2 ^ (2 * σ) : ℝ) + (2 ^ σ : ℝ) * (β : ℝ)) = (B₀ : ℝ) * α by
          exact_mod_cast hB_eq]
        ring
      have hmulR : (((tapeLen h σ β p + B₀ - 1) / B₀ : ℕ) : ℝ) * (B₀ : ℝ) ≤
          (tapeLen h σ β p : ℝ) + (B₀ : ℝ) := by exact_mod_cast hmul_le
      have hαp : (1 : ℝ) ≤ α ^ p := one_le_pow₀ hα1
      have hα0 : 0 ≤ α := by linarith
      calc (tapeLen h σ β (p + 1) : ℝ)
          = (((tapeLen h σ β p + B₀ - 1) / B₀ : ℕ) : ℝ) * (B₀ : ℝ) * α := hstepN
        _ ≤ ((tapeLen h σ β p : ℝ) + (B₀ : ℝ)) * α := mul_le_mul_of_nonneg_right hmulR hα0
        _ ≤ ((2 * (2 ^ h : ℝ) + (p : ℝ) * (B₀ : ℝ)) * α ^ p + (B₀ : ℝ) * α ^ p) * α := by
            refine mul_le_mul_of_nonneg_right ?_ hα0
            have : (B₀ : ℝ) ≤ (B₀ : ℝ) * α ^ p := by
              calc (B₀ : ℝ) = (B₀ : ℝ) * 1 := (mul_one _).symm
                _ ≤ (B₀ : ℝ) * α ^ p := mul_le_mul_of_nonneg_left hαp (by positivity)
            linarith
        _ = (2 * (2 ^ h : ℝ) + ((p + 1 : ℕ) : ℝ) * (B₀ : ℝ)) * α ^ (p + 1) := by
            push_cast; rw [pow_succ]; ring
  intro p hp
  have hαn : α ^ n_p ≤ 2 := by
    refine one_add_pow_le_two n_p ((β : ℝ) / (2 ^ σ : ℝ)) (by positivity) ?_
    have h1R : 2 * (n_p : ℝ) * (β : ℝ) ≤ (2 ^ σ : ℝ) := by exact_mod_cast h1
    have hpos : (0 : ℝ) < (2 ^ σ : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos, one_mul]
    exact h1R
  have hαp_le : α ^ p ≤ 2 := le_trans (pow_le_pow_right₀ hα1 hp) hαn
  have hpB : (p : ℝ) * (B₀ : ℝ) ≤ (2 ^ h : ℝ) := by
    have : p * B₀ ≤ 2 ^ h := le_trans (Nat.mul_le_mul_right B₀ hp) h2
    exact_mod_cast this
  have hboundR : (tapeLen h σ β p : ℝ) ≤ 6 * (2 ^ h : ℝ) := by
    calc (tapeLen h σ β p : ℝ)
        ≤ (2 * (2 ^ h : ℝ) + (p : ℝ) * (B₀ : ℝ)) * α ^ p := hrec p
      _ ≤ (2 * (2 ^ h : ℝ) + (2 ^ h : ℝ)) * 2 := by
          refine mul_le_mul (by linarith) hαp_le (by positivity) (by positivity)
      _ = 6 * (2 ^ h : ℝ) := by ring
  exact_mod_cast hboundR

/-- Existence of a threshold `h₀` (depending only on `a, B`) such that all radix-sort
    parameter inequalities hold for every `h ≥ h₀`. -/
private lemma exists_radix_params (a B : ℕ) (ha : 2 ≤ a) (hB : 2 ≤ B) :
    ∃ h₀ : ℕ, 16 ≤ h₀ ∧
      ∀ h : ℕ, h₀ ≤ h →
        let σ := Nat.floor ((h : ℝ) ^ ((a : ℝ)⁻¹) / 3)
        let β := 2 ^ (Nat.clog 2 (h ^ (B - 1)))
        let n_p := (h + σ) / σ
        2 ≤ σ ∧
        (2 * σ + 1) ^ a ≤ h ∧
        (h : ℝ) ^ ((a : ℝ)⁻¹) / 6 ≤ (σ : ℝ) ∧
        36 ≤ h ^ (B - 1) ∧
        h ^ (B - 1) ≤ β ∧
        β ≤ 2 * h ^ (B - 1) ∧
        β ≤ 2 ^ σ ∧
        β ∣ 2 ^ (2 * σ) ∧
        2 * n_p * β ≤ 2 ^ σ ∧
        n_p * 2 ^ (2 * σ) ≤ 2 ^ h ∧
        1 ≤ n_p ∧
        h + 1 ≤ n_p * σ ∧
        n_p * σ ≤ h + σ ∧
        (n_p : ℝ) ≤ 12 * (h : ℝ) ^ (1 - 1 / (a : ℝ)) := by
  obtain ⟨T₁, hT₁⟩ := pow_le_two_pow_eventually (8 * 6 ^ (a * B)) (a * B)
  let T := max T₁ 2
  refine ⟨max 36 (max ((3 * (T + 1)) ^ a) (6 ^ a)), by omega, fun h hh => ?_⟩
  have hh36 : 36 ≤ h := le_trans (le_max_left _ _) hh
  have hhT : (3 * (T + 1)) ^ a ≤ h :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hh)
  dsimp only
  set σ := Nat.floor ((h : ℝ) ^ ((a : ℝ)⁻¹) / 3)
  set qβ := Nat.clog 2 (h ^ (B - 1))
  set β := 2 ^ qβ
  set n_p := (h + σ) / σ
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
  have hh_nn : (0 : ℝ) ≤ (h : ℝ) := by positivity
  have hT_le_σ : T + 1 ≤ σ := by
    refine Nat.le_floor ?_
    have hpow : (((3 * (T + 1)) : ℕ) : ℝ) ^ a ≤ (h : ℝ) := by exact_mod_cast hhT
    have hrpow : (((3 * (T + 1)) : ℕ) : ℝ) ≤ (h : ℝ) ^ ((a : ℝ)⁻¹) := by
      have h1 : (((3 * (T + 1)) : ℕ) : ℝ) = ((((3 * (T + 1)) : ℕ) : ℝ) ^ (a : ℝ)) ^ ((a : ℝ)⁻¹) := by
        rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ ha_ne, Real.rpow_one]
      rw [h1]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rwa [Real.rpow_natCast]
    push_cast at hrpow ⊢
    linarith
  have hσ2 : 2 ≤ σ := by omega
  have h3σ_le : (3 * σ) ^ a ≤ h := by
    have hfl : (σ : ℝ) ≤ (h : ℝ) ^ ((a : ℝ)⁻¹) / 3 := Nat.floor_le (by positivity)
    have h3 : ((3 * σ : ℕ) : ℝ) ≤ (h : ℝ) ^ ((a : ℝ)⁻¹) := by push_cast; linarith
    have hpowR : (((3 * σ) ^ a : ℕ) : ℝ) ≤ (h : ℝ) := by
      calc (((3 * σ) ^ a : ℕ) : ℝ)
          = ((3 * σ : ℕ) : ℝ) ^ (a : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ ((h : ℝ) ^ ((a : ℝ)⁻¹)) ^ (a : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by positivity)
        _ = (h : ℝ) := by rw [← Real.rpow_mul hh_nn, inv_mul_cancel₀ ha_ne, Real.rpow_one]
    exact_mod_cast hpowR
  have h2σ1_le : (2 * σ + 1) ^ a ≤ h :=
    le_trans (Nat.pow_le_pow_left (by omega) a) h3σ_le
  have hσ_lower : (h : ℝ) ^ ((a : ℝ)⁻¹) / 6 ≤ (σ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((h : ℝ) ^ ((a : ℝ)⁻¹) / 3)
    have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast (show 1 ≤ σ by omega)
    linarith
  have hB1 : 1 ≤ B - 1 := by omega
  have hhB_36 : 36 ≤ h ^ (B - 1) := by
    calc 36 ≤ h := hh36
      _ = h ^ 1 := (pow_one h).symm
      _ ≤ h ^ (B - 1) := Nat.pow_le_pow_right (by omega) hB1
  have hβ_lo : h ^ (B - 1) ≤ β := Nat.le_pow_clog (by omega) _
  have hβ_hi : β ≤ 2 * h ^ (B - 1) := by
    have hq_pos : 1 ≤ qβ := by
      have : 0 < qβ := Nat.clog_pos (by omega) (by omega)
      omega
    have hpred : 2 ^ (qβ - 1) < h ^ (B - 1) :=
      Nat.pow_pred_clog_lt_self (by omega) (by omega)
    have hEq : β = 2 * 2 ^ (qβ - 1) := by
      dsimp only [β]
      rw [← pow_succ', Nat.sub_add_cancel hq_pos]
    omega
  have hnp_ge1 : 1 ≤ n_p := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < σ)]; omega
  have hnp_lo : h + 1 ≤ n_p * σ := by
    have hmod : (h + σ) % σ < σ := Nat.mod_lt _ (by omega)
    have hdiv : σ * n_p + (h + σ) % σ = h + σ := Nat.div_add_mod (h + σ) σ
    rw [mul_comm] at hdiv; omega
  have hnp_hi : n_p * σ ≤ h + σ := by
    rw [mul_comm]; exact Nat.mul_div_le (h + σ) σ
  have hσh : σ ≤ h := by
    calc σ ≤ 3 * σ := by omega
      _ = (3 * σ) ^ 1 := (pow_one _).symm
      _ ≤ (3 * σ) ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ h := h3σ_le
  have hnp_le_2h : n_p ≤ 2 * h := by
    have : n_p ≤ h + σ := Nat.div_le_self _ _
    omega
  have hh_le_6σ : h ≤ (6 * σ) ^ a := by
    have h1 : (h : ℝ) ^ ((a : ℝ)⁻¹) ≤ ((6 * σ : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (h : ℝ) ≤ (((6 * σ) ^ a : ℕ) : ℝ) := by
      calc (h : ℝ) = ((h : ℝ) ^ ((a : ℝ)⁻¹)) ^ (a : ℝ) := by
            rw [← Real.rpow_mul hh_nn, inv_mul_cancel₀ ha_ne, Real.rpow_one]
        _ ≤ ((6 * σ : ℕ) : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = (((6 * σ) ^ a : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    exact_mod_cast h2
  have h2npβ : 2 * n_p * β ≤ 2 ^ σ := by
    have hstep1 : 2 * n_p * β ≤ 8 * h ^ B := by
      have hpowB : h * h ^ (B - 1) = h ^ B := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc 2 * n_p * β ≤ 2 * (2 * h) * (2 * h ^ (B - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnp_le_2h) hβ_hi
        _ = 8 * (h * h ^ (B - 1)) := by ring
        _ = 8 * h ^ B := by rw [hpowB]
    have hstep2 : 8 * h ^ B ≤ 8 * 6 ^ (a * B) * σ ^ (a * B) := by
      calc 8 * h ^ B ≤ 8 * ((6 * σ) ^ a) ^ B :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hh_le_6σ B)
        _ = 8 * (6 * σ) ^ (a * B) := by rw [← pow_mul]
        _ = 8 * 6 ^ (a * B) * σ ^ (a * B) := by rw [mul_pow]; ring
    exact le_trans (le_trans hstep1 hstep2) (hT₁ σ (by omega))
  have hβ_le_2σ : β ≤ 2 ^ σ := by
    have : 1 * β ≤ 2 * n_p * β := Nat.mul_le_mul_right β (by omega)
    omega
  have hβ_dvd : β ∣ 2 ^ (2 * σ) := by
    have hq_le : qβ ≤ σ := by
      by_contra hgt
      have hlt : σ + 1 ≤ qβ := by omega
      have : 2 ^ (σ + 1) ≤ β := Nat.pow_le_pow_right (by omega) hlt
      have : 2 ^ σ < 2 ^ (σ + 1) := by rw [pow_succ']; have := Nat.two_pow_pos σ; omega
      omega
    exact pow_dvd_pow 2 (by omega)
  have hnp22σ : n_p * 2 ^ (2 * σ) ≤ 2 ^ h := by
    have h9σ2 : 9 * σ ^ 2 ≤ h := by
      calc 9 * σ ^ 2 = (3 * σ) ^ 2 := by ring
        _ ≤ (3 * σ) ^ a := Nat.pow_le_pow_right (by omega) ha
        _ ≤ h := h3σ_le
    have h4σ : 4 * σ ≤ h := by
      have h1 : 4 * σ ≤ 9 * σ ^ 2 := by nlinarith only [hσ2]
      omega
    have h2σ_half : 2 * σ ≤ h / 2 := by omega
    have h2h_pow : 2 * h ≤ 2 ^ (h / 2) := by
      have hh2 : 4 ≤ h / 2 := by omega
      have hsq := sq_le_two_pow (h / 2) hh2
      have hdiv : h ≤ 2 * (h / 2) + 1 := by omega
      have hq : 18 ≤ h / 2 := by omega
      have : 2 * h ≤ (h / 2) ^ 2 := by nlinarith only [hdiv, hq]
      exact le_trans this hsq
    calc n_p * 2 ^ (2 * σ) ≤ (2 * h) * 2 ^ (h / 2) :=
          Nat.mul_le_mul hnp_le_2h (Nat.pow_le_pow_right (by omega) h2σ_half)
      _ ≤ 2 ^ (h / 2) * 2 ^ (h / 2) := Nat.mul_le_mul_right _ h2h_pow
      _ = 2 ^ (h / 2 + h / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
  have hnp_real : (n_p : ℝ) ≤ 12 * (h : ℝ) ^ (1 - 1 / (a : ℝ)) := by
    have hprodR : (n_p : ℝ) * ((h : ℝ) ^ ((a : ℝ)⁻¹) / 6) ≤ 2 * (h : ℝ) := by
      calc (n_p : ℝ) * ((h : ℝ) ^ ((a : ℝ)⁻¹) / 6)
          ≤ (n_p : ℝ) * (σ : ℝ) := mul_le_mul_of_nonneg_left hσ_lower (by positivity)
        _ = ((n_p * σ : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((h + σ : ℕ) : ℝ) := by exact_mod_cast hnp_hi
        _ ≤ 2 * (h : ℝ) := by
            have : h + σ ≤ 2 * h := by omega
            exact_mod_cast this
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (h : ℝ) ^ ((a : ℝ)⁻¹) := Real.rpow_pos_of_pos hh_pos _
    have hsplit : (h : ℝ) = (h : ℝ) ^ (1 - 1 / (a : ℝ)) * (h : ℝ) ^ ((a : ℝ)⁻¹) := by
      rw [← Real.rpow_add hh_pos]
      have : (1 - 1 / (a : ℝ)) + (a : ℝ)⁻¹ = 1 := by rw [one_div]; ring
      rw [this, Real.rpow_one]
    have hmul : (n_p : ℝ) * (h : ℝ) ^ ((a : ℝ)⁻¹) ≤
        (12 * (h : ℝ) ^ (1 - 1 / (a : ℝ))) * (h : ℝ) ^ ((a : ℝ)⁻¹) := by
      calc (n_p : ℝ) * (h : ℝ) ^ ((a : ℝ)⁻¹)
          = 6 * ((n_p : ℝ) * ((h : ℝ) ^ ((a : ℝ)⁻¹) / 6)) := by ring
        _ ≤ 6 * (2 * (h : ℝ)) := by linarith
        _ = 12 * (h : ℝ) := by ring
        _ = (12 * (h : ℝ) ^ (1 - 1 / (a : ℝ))) * (h : ℝ) ^ ((a : ℝ)⁻¹) := by
            conv_lhs => rw [hsplit]
            ring
    exact le_of_mul_le_mul_right hmul hpow_pos
  exact ⟨hσ2, h2σ1_le, hσ_lower, hhB_36, hβ_lo, hβ_hi, hβ_le_2σ, hβ_dvd,
    h2npβ, hnp22σ, hnp_ge1, hnp_lo, hnp_hi, hnp_real⟩

/-! ### Section 6.2: Combinatorics of canonical block radix packing & multi-pass LSD sort -/

private lemma mul_add_lt_mul_of_lt {a b c d : ℕ} (ha : a < b) (hc : c < d) :
    a * d + c < b * d := by
  have h1 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d ha
  have h2 : (a + 1) * d = a * d + d := by ring
  omega

private lemma bitsToNat_congr_len {m n : ℕ} (h : m = n) (f : Fin m → Bool) (g : Fin n → Bool)
    (hfg : ∀ (i : ℕ) (hm : i < m) (hn : i < n), f ⟨i, hm⟩ = g ⟨i, hn⟩) :
    bitsToNat f = bitsToNat g := by
  subst h; congr 1; funext i; exact hfg i.1 i.2 i.2

private lemma bitsToNat_append_ite {m n : ℕ} (f : Fin m → Bool) (g : Fin n → Bool) :
    bitsToNat (fun b : Fin (m + n) =>
      if hb : b.1 < m then f ⟨b.1, hb⟩ else g ⟨b.1 - m, by omega⟩) =
    bitsToNat f + 2 ^ m * bitsToNat g := by
  rw [← bitsToNat_append f g]
  congr 1; funext b
  by_cases hb : b.1 < m
  · have hcast : b = Fin.castAdd n ⟨b.1, hb⟩ := Fin.ext rfl
    rw [dif_pos hb]
    conv_rhs => rw [hcast, Fin.append_left]
  · have hcast : b = Fin.natAdd m ⟨b.1 - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [dif_neg hb]
    conv_rhs => rw [hcast, Fin.append_right]

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma list_getElem_eq_of_eq {α : Type} {L₁ L₂ : List α} (hL : L₁ = L₂)
    {i j : ℕ} (hij : i = j) (hi : i < L₁.length) (hj : j < L₂.length) :
    L₁[i]'hi = L₂[j]'hj := by
  subst hL; subst hij; rfl

private lemma strictMono_fin_range_unique {n : ℕ} (f₁ f₂ : Fin n → ℕ)
    (h1 : StrictMono f₁) (h2 : StrictMono f₂)
    (hrg : Set.range f₁ = Set.range f₂) : f₁ = f₂ := by
  funext ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h12 : f₁ ⟨k, hk⟩ ≤ f₂ ⟨k, hk⟩ := by
      have hmem : f₂ ⟨k, hk⟩ ∈ Set.range f₁ := by rw [hrg]; exact ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      by_cases hlt : j.1 < k
      · have heq := ih j.1 hlt j.2
        have hlt2 : f₂ j < f₂ ⟨k, hk⟩ := h2 hlt
        rw [← heq, hj] at hlt2
        exact absurd hlt2 (lt_irrefl _)
      · have hle : (⟨k, hk⟩ : Fin n) ≤ j := show k ≤ j.1 by omega
        rw [← hj]; exact h1.monotone hle
    have h21 : f₂ ⟨k, hk⟩ ≤ f₁ ⟨k, hk⟩ := by
      have hmem : f₁ ⟨k, hk⟩ ∈ Set.range f₂ := by rw [← hrg]; exact ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      by_cases hlt : j.1 < k
      · have heq := ih j.1 hlt j.2
        have hlt1 : f₁ j < f₁ ⟨k, hk⟩ := h1 hlt
        rw [heq, hj] at hlt1
        exact absurd hlt1 (lt_irrefl _)
      · have hle : (⟨k, hk⟩ : Fin n) ≤ j := show k ≤ j.1 by omega
        rw [← hj]; exact h2.monotone hle
    exact le_antisymm h12 h21

private lemma finset_downward_card_iff {N : ℕ} (S : Finset (Fin N))
    (hdn : ∀ a b : Fin N, a.1 ≤ b.1 → b ∈ S → a ∈ S) (a : Fin N) :
    a ∈ S ↔ a.1 < S.card := by
  constructor
  · intro ha
    have hsub : Finset.univ.filter (fun b : Fin N => b.1 ≤ a.1) ⊆ S :=
      fun b hb => hdn b a (by simpa using hb) ha
    have hc := Finset.card_le_card hsub
    have hce : (Finset.univ.filter (fun b : Fin N => b.1 ≤ a.1)).card = a.1 + 1 := by
      have : (Finset.univ.filter (fun b : Fin N => b.1 ≤ a.1)).card = (Finset.range (a.1 + 1)).card := by
        refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
        · intro b hb; simp at hb ⊢; omega
        · intro b₁ _ b₂ _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact show m ≤ a.1 by omega, rfl⟩
      rw [this, Finset.card_range]
    omega
  · intro halt
    by_contra ha
    have hsub : S ⊆ Finset.univ.filter (fun b : Fin N => b.1 < a.1) := fun b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge; exact ha (hdn a b (by omega) hb)
    have hc := Finset.card_le_card hsub
    have hce : (Finset.univ.filter (fun b : Fin N => b.1 < a.1)).card = a.1 := by
      have : (Finset.univ.filter (fun b : Fin N => b.1 < a.1)).card = (Finset.range a.1).card := by
        refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
        · intro b hb; simp at hb ⊢; exact hb
        · intro b₁ _ b₂ _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp; exact hm, rfl⟩
      rw [this, Finset.card_range]
    omega

/-- A tape slot consists of a validity flag (`true` = real, `false` = dummy) and a `u`-bit record. -/
private abbrev Slot (u : ℕ) := Bool × (Fin u → Bool)

/-- Extract the `p`-th `σ`-bit radix digit of a `u`-bit record (zero-padded past `u`). -/
private def recDigit (p σ u : ℕ) (r : Fin u → Bool) : Fin σ → Bool :=
  fun b => if h : p * σ + b.1 < u then r ⟨p * σ + b.1, h⟩ else false

private def recDigitNat (p σ u : ℕ) (r : Fin u → Bool) : ℕ :=
  bitsToNat (recDigit p σ u r)

private lemma recDigitNat_lt (p σ u : ℕ) (r : Fin u → Bool) :
    recDigitNat p σ u r < 2 ^ σ :=
  bitsToNat_lt _

/-- Low `k` bits of a `u`-bit record as a natural number (zero-padded past `u`). -/
private def lowBitsNat (k u : ℕ) (r : Fin u → Bool) : ℕ :=
  bitsToNat (fun b : Fin k => if h : b.1 < u then r ⟨b.1, h⟩ else false)

private lemma lowBitsNat_lt (k u : ℕ) (r : Fin u → Bool) :
    lowBitsNat k u r < 2 ^ k :=
  bitsToNat_lt _

private lemma lowBitsNat_zero (u : ℕ) (r : Fin u → Bool) :
    lowBitsNat 0 u r = 0 := by
  unfold lowBitsNat; exact bitsToNat_zero _

private lemma lowBitsNat_add_mul (p σ u : ℕ) (r : Fin u → Bool) :
    lowBitsNat ((p + 1) * σ) u r =
      lowBitsNat (p * σ) u r + 2 ^ (p * σ) * recDigitNat p σ u r := by
  unfold lowBitsNat recDigitNat
  rw [← bitsToNat_append_ite]
  refine bitsToNat_congr_len (by ring) _ _ fun i h1 h2 => ?_
  by_cases hi : i < p * σ
  · simp [hi]
  · simp only [hi, ↓reduceDIte, recDigit]
    have hsub : p * σ + (i - p * σ) = i := by omega
    by_cases hu : i < u
    · rw [dif_pos hu, dif_pos (by omega)]
      congr 1; exact Fin.ext hsub.symm
    · rw [dif_neg hu, dif_neg (by omega)]

/-- All dummy slots carry the all-zero record. -/
private def validDummies {L u : ℕ} (tape : Fin L → Slot u) : Prop :=
  ∀ n : Fin L, (tape n).1 = false → (tape n).2 = fun _ => false

/-- Ordered list of real records in a tape. -/
private def realsList {L u : ℕ} (tape : Fin L → Slot u) : List (Fin u → Bool) :=
  ((List.finRange L).filter (fun n => (tape n).1)).map (fun n => (tape n).2)

/-- Stable bucket sort of a list by a key in `[0, D)`. -/
private def bucketSort {α : Type} (D : ℕ) (key : α → ℕ) (L : List α) : List α :=
  (List.range D).flatMap (fun d => L.filter (fun x => decide (key x = d)))

private lemma list_range_mul (A B : ℕ) :
    List.range (A * B) =
      (List.range B).flatMap (fun hi => (List.range A).map (fun lo => lo + A * hi)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, List.range_add, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, ← ih]
    congr 1
    refine List.map_congr_left fun lo _ => ?_
    omega

private lemma bucketSort_one {α : Type} (key : α → ℕ) (L : List α) (h0 : ∀ x ∈ L, key x = 0) :
    bucketSort 1 key L = L := by
  simp only [bucketSort, List.range_one, List.flatMap_singleton]
  exact List.filter_eq_self.mpr fun x hx => by simp [h0 x hx]

private lemma bucketSort_radix_step {α : Type} (A B : ℕ) (lo hi : α → ℕ) (L : List α)
    (hlo : ∀ x ∈ L, lo x < A) :
    bucketSort B hi (bucketSort A lo L) =
      bucketSort (A * B) (fun x => lo x + A * hi x) L := by
  unfold bucketSort
  rw [list_range_mul, List.flatMap_assoc]
  refine List.flatMap_congr fun d _ => ?_
  rw [List.filter_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun r hr => ?_
  rw [List.mem_range] at hr
  rw [List.filter_filter]
  refine List.filter_congr fun x hx => ?_
  have hxl : lo x < A := hlo x hx
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]
  · intro heq
    have hApos : 0 < A := by omega
    have hdiv : (lo x + A * hi x) / A = (r + A * d) / A := congrArg (· / A) heq
    have hmod : (lo x + A * hi x) % A = (r + A * d) % A := congrArg (· % A) heq
    rw [Nat.add_mul_div_left _ _ hApos, Nat.add_mul_div_left _ _ hApos,
      Nat.div_eq_of_lt hxl, Nat.div_eq_of_lt hr, zero_add, zero_add] at hdiv
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hr] at hmod
    exact ⟨hdiv, hmod⟩

private lemma bucketSort_length {α : Type} (D : ℕ) (key : α → ℕ) (L : List α)
    (hkey : ∀ x ∈ L, key x < D) :
    (bucketSort D key L).length = L.length := by
  induction L with
  | nil => simp [bucketSort]
  | cons a t ih =>
    have ha : key a < D := hkey a List.mem_cons_self
    have ht : ∀ x ∈ t, key x < D := fun x hx => hkey x (List.mem_cons_of_mem a hx)
    have hstep : ∀ d : ℕ, ((a :: t).filter (fun x => decide (key x = d))).length =
        (if key a = d then 1 else 0) + (t.filter (fun x => decide (key x = d))).length := by
      intro d
      by_cases heq : key a = d <;> simp [heq, Nat.add_comm]
    simp only [bucketSort, List.length_flatMap, hstep]
    rw [List.sum_map_add]
    have hsum1 : ((List.range D).map (fun d => if key a = d then 1 else 0)).sum = 1 := by
      have hmem : key a ∈ List.range D := List.mem_range.mpr ha
      have hnd : (List.range D).Nodup := List.nodup_range
      generalize List.range D = R at hmem hnd
      induction R with
      | nil => cases hmem
      | cons x xs ihs =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hxs
        · simp only [↓reduceIte]
          have h0 : (xs.map (fun d => if key a = d then 1 else 0)).sum = 0 := by
            refine List.sum_eq_zero_iff.mpr fun y hy => ?_
            rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
            rw [if_neg]; rintro rfl; exact hnd.1 hd
          omega
        · have hne : key a ≠ x := fun h => hnd.1 (h ▸ hxs)
          rw [if_neg hne, zero_add]
          exact ihs hxs hnd.2
    rw [hsum1]
    have hih := ih ht
    simp only [bucketSort, List.length_flatMap] at hih
    simp [hih, Nat.add_comm]

private lemma filter_bucketSort {α : Type} (D : ℕ) (key : α → ℕ) (L : List α)
    (d : ℕ) (hd : d < D) :
    (bucketSort D key L).filter (fun x => decide (key x = d)) =
      L.filter (fun x => decide (key x = d)) := by
  unfold bucketSort
  rw [List.filter_flatMap]
  have hstep : ∀ d' : ℕ, (L.filter (fun x => decide (key x = d'))).filter
      (fun x => decide (key x = d)) =
      if d' = d then L.filter (fun x => decide (key x = d)) else [] := by
    intro d'
    rw [List.filter_filter]
    split_ifs with h
    · subst h
      congr 1; funext x; exact Bool.and_self _
    · rw [List.filter_eq_nil_iff]
      intro x _
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h1 h2; exact h (h2.symm.trans h1)
  simp_rw [hstep]
  have hmem : d ∈ List.range D := List.mem_range.mpr hd
  have hnd : (List.range D).Nodup := List.nodup_range
  generalize List.range D = R at hmem hnd
  induction R with
  | nil => cases hmem
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp hmem with rfl | ht
    · simp only [↓reduceIte]
      have hnil : t.flatMap (fun d' => if d' = d then L.filter (fun x => decide (key x = d)) else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro d' hd'
        rw [if_neg]; rintro rfl; exact hnd.1 hd'
      rw [hnil, List.append_nil]
    · have hne : a ≠ d := fun h => hnd.1 (h ▸ ht)
      rw [if_neg hne, List.nil_append]
      exact ih ht hnd.2

private lemma pairwise_lt_finRange (M : ℕ) : (List.finRange M).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact hij

/-- A stable-sort permutation on `Fin M` produces `bucketSort D key (List.finRange M)`. -/
private lemma stableSort_perm_eq_bucketSort {M D : ℕ} (key : Fin M → ℕ)
    (hkey : ∀ i, key i < D) (π : Fin M ≃ Fin M)
    (hπ : ∀ i j : Fin M, i < j →
      key (π i) < key (π j) ∨ (key (π i) = key (π j) ∧ π i < π j)) :
    (List.finRange M).map π = bucketSort D key (List.finRange M) := by
  let L := bucketSort D key (List.finRange M)
  have hlen : L.length = M := by
    have h := bucketSort_length D key (List.finRange M) (fun x _ => hkey x)
    simpa [L] using h
  have hmem : ∀ x : Fin M, x ∈ L := by
    intro x
    simp only [L, bucketSort, List.mem_flatMap, List.mem_range, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨key x, hkey x, rfl⟩
  let f : Fin M → Fin M := fun i => L[i.1]'(by rw [hlen]; exact i.2)
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.mp (hmem x)
    exact ⟨⟨n, by omega⟩, hget⟩
  have hf_bij : Function.Bijective f :=
    ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
  let π' : Fin M ≃ Fin M := Equiv.ofBijective f hf_bij
  have hL_pw : L.Pairwise (fun x y => key x < key y ∨ (key x = key y ∧ x < y)) := by
    unfold L bucketSort
    rw [List.pairwise_flatMap]
    refine ⟨fun d _ => ?_, ?_⟩
    · have hfil : ((List.finRange M).filter (fun x => decide (key x = d))).Pairwise (· < ·) :=
        (pairwise_lt_finRange M).filter _
      rw [List.pairwise_iff_getElem] at hfil ⊢
      intro i j hi hj hij
      right
      have hmi := List.mem_filter.mp (List.getElem_mem hi)
      have hmj := List.mem_filter.mp (List.getElem_mem hj)
      simp only [decide_eq_true_eq] at hmi hmj
      exact ⟨by omega, hfil i j hi hj hij⟩
    · have hrg : (List.range D).Pairwise (· < ·) := List.pairwise_lt_range
      refine hrg.imp fun {d₁ d₂} hlt x hx y hy => ?_
      rw [List.mem_filter] at hx hy
      simp only [decide_eq_true_eq] at hx hy
      left; omega
  have hπ' : ∀ i j : Fin M, i < j →
      key (π' i) < key (π' j) ∨ (key (π' i) = key (π' j) ∧ π' i < π' j) := fun i j hij =>
    List.pairwise_iff_getElem.mp hL_pw i.1 j.1 (by omega) (by omega) hij
  have hπeq : π = π' := strictMono_range_unique key π π' hπ hπ'
  rw [hπeq]
  change (List.finRange M).map π' = L
  refine List.ext_getElem (by simp only [List.length_map, List.length_finRange]; exact hlen.symm) fun i hi1 hi2 => ?_
  simp [π', f]

private def blkExtIn {σ u : ℕ} (inBlk : Fin (2 ^ (2 * σ)) → Slot u) :
    Fin (2 ^ (2 * σ + 1)) → Slot u :=
  fun i => if hi : i.1 < 2 ^ (2 * σ) then inBlk ⟨i.1, hi⟩ else (false, fun _ => false)

/-- Validity conditions for one block radix pass (Rules 0–5 + `Tag`). -/
private def BlockRadixValid (p σ β u : ℕ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (out : Fin (2 ^ (2 * σ + 1)) → Slot u)
    (g : Fin (2 ^ (2 * σ + 1)) → Fin (2 ^ (2 * σ + 1))) : Prop :=
  let B₀ := 2 ^ (2 * σ)
  let B₂ := 2 ^ (2 * σ + 1)
  let P := B₀ / β + 2 ^ σ
  let b' := B₀ + 2 ^ σ * β
  Function.Bijective g ∧
  (∀ n : Fin B₂, out n = blkExtIn inBlk (g n)) ∧
  (∀ n : Fin B₂, b' ≤ n.1 → out n = (false, fun _ => false)) ∧
  (∀ n₁ n₂ : Fin B₂, n₁ < n₂ → (out n₁).1 = true → (out n₂).1 = true →
    recDigitNat p σ u (out n₁).2 < recDigitNat p σ u (out n₂).2 ∨
    (recDigitNat p σ u (out n₁).2 = recDigitNat p σ u (out n₂).2 ∧ g n₁ < g n₂)) ∧
  (∀ n₁ n₂ : Fin B₂, n₁ < n₂ → (out n₁).1 = false → (out n₂).1 = false → g n₁ < g n₂) ∧
  (∀ (q : Fin P) (j : ℕ), j + 1 < β → ∀ (h1 : q.1 * β + j < B₂) (h2 : q.1 * β + (j + 1) < B₂),
    (out ⟨q.1 * β + (j + 1), h2⟩).1 = true →
    (out ⟨q.1 * β + j, h1⟩).1 = true ∧
    recDigitNat p σ u (out ⟨q.1 * β + j, h1⟩).2 =
      recDigitNat p σ u (out ⟨q.1 * β + (j + 1), h2⟩).2) ∧
  (∀ (q : ℕ), q + 1 < P → ∀ (h1 : q * β < B₂) (h2 : (q + 1) * β < B₂),
    (out ⟨q * β, h1⟩).1 = false → (out ⟨(q + 1) * β, h2⟩).1 = false) ∧
  (∀ (q : ℕ), q + 1 < P →
    ∀ (h1 : q * β < B₂) (hl : q * β + (β - 1) < B₂) (h2 : (q + 1) * β < B₂),
    (out ⟨q * β, h1⟩).1 = true →
    (out ⟨q * β + (β - 1), hl⟩).1 = false →
    (out ⟨(q + 1) * β, h2⟩).1 = true →
    recDigitNat p σ u (out ⟨q * β, h1⟩).2 < recDigitNat p σ u (out ⟨(q + 1) * β, h2⟩).2)

/-- A pack of size `β` (`1 ≤ β`) is well-formed if either all slots are dummy, or slot `0` is real
    and every real slot in the pack has the same digit as slot `0`. -/
private def PackWellFormed (p σ β u : ℕ) (hβ : 1 ≤ β) (pack : Fin β → Slot u) : Prop :=
  (∀ j : Fin β, (pack j).1 = false) ∨
  ((pack ⟨0, by omega⟩).1 = true ∧
    ∀ j : Fin β, (pack j).1 = true →
      recDigitNat p σ u (pack j).2 = recDigitNat p σ u (pack ⟨0, by omega⟩).2)

/-! Modular helpers for canonical block radix construction -/

private def blkRealIdxs (p σ u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (d : ℕ) :
    List (Fin (2 ^ (2 * σ))) :=
  (List.finRange (2 ^ (2 * σ))).filter
    (fun i => (inBlk i).1 && decide (recDigitNat p σ u (inBlk i).2 = d))

private def blkPackCnt (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (d : ℕ) : ℕ :=
  ((blkRealIdxs p σ u inBlk d).length + β - 1) / β

private def blkPackStart (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (d : ℕ) : ℕ :=
  ∑ d' ∈ Finset.range d, blkPackCnt p σ β u inBlk d'

private def blkDigEntries (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (d : ℕ) :
    List (Option (Fin (2 ^ (2 * σ)))) :=
  (blkRealIdxs p σ u inBlk d).map some ++
    List.replicate (blkPackCnt p σ β u inBlk d * β - (blkRealIdxs p σ u inBlk d).length) none

private def blkMainEntries (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u) :
    List (Option (Fin (2 ^ (2 * σ)))) :=
  (List.range (2 ^ σ)).flatMap (blkDigEntries p σ β u inBlk)

private def blkAllEntries (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u) :
    List (Option (Fin (2 ^ (2 * σ)))) :=
  blkMainEntries p σ β u inBlk ++
    List.replicate (2 ^ (2 * σ + 1) - (blkMainEntries p σ β u inBlk).length) none

private lemma blkRealIdxs_le_packCnt (p σ β u : ℕ) (hβ : 1 ≤ β)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (d : ℕ) :
    (blkRealIdxs p σ u inBlk d).length ≤ blkPackCnt p σ β u inBlk d * β := by
  dsimp only [blkPackCnt]
  by_cases h0 : (blkRealIdxs p σ u inBlk d).length = 0
  · simp [h0]
  · have hmod := Nat.mod_lt ((blkRealIdxs p σ u inBlk d).length + β - 1) (show 0 < β by omega)
    have hdiv := Nat.div_add_mod ((blkRealIdxs p σ u inBlk d).length + β - 1) β
    rw [mul_comm] at hdiv; omega

private lemma blkPackCnt_mul_le (p σ β u : ℕ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (d : ℕ) :
    blkPackCnt p σ β u inBlk d * β ≤ (blkRealIdxs p σ u inBlk d).length + β := by
  dsimp only [blkPackCnt]
  have hdiv : (((blkRealIdxs p σ u inBlk d).length + β - 1) / β) * β ≤
      (blkRealIdxs p σ u inBlk d).length + β - 1 := by
    rw [mul_comm]; exact Nat.mul_div_le _ _
  omega

private lemma blkPackCnt_pred_lt (p σ β u : ℕ) (hβ : 1 ≤ β)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (d : ℕ) (hpos : 0 < blkPackCnt p σ β u inBlk d) :
    (blkPackCnt p σ β u inBlk d - 1) * β < (blkRealIdxs p σ u inBlk d).length := by
  have hdiv : blkPackCnt p σ β u inBlk d * β ≤ (blkRealIdxs p σ u inBlk d).length + β - 1 := by
    dsimp only [blkPackCnt]; rw [mul_comm]; exact Nat.mul_div_le _ _
  have h1 : (blkPackCnt p σ β u inBlk d - 1) * β + β = blkPackCnt p σ β u inBlk d * β := by
    have : blkPackCnt p σ β u inBlk d - 1 + 1 = blkPackCnt p σ β u inBlk d := by omega
    calc (blkPackCnt p σ β u inBlk d - 1) * β + β
        = (blkPackCnt p σ β u inBlk d - 1 + 1) * β := by ring
      _ = blkPackCnt p σ β u inBlk d * β := by rw [this]
  omega

private lemma blkDigEntries_length (p σ β u : ℕ) (hβ : 1 ≤ β)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (d : ℕ) :
    (blkDigEntries p σ β u inBlk d).length = blkPackCnt p σ β u inBlk d * β := by
  simp only [blkDigEntries, List.length_append, List.length_map, List.length_replicate]
  have := blkRealIdxs_le_packCnt p σ β u hβ inBlk d
  omega

private lemma blkPackStart_le_P (p σ β u : ℕ) (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ))
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) :
    blkPackStart p σ β u inBlk (2 ^ σ) ≤ 2 ^ (2 * σ) / β + 2 ^ σ := by
  have hsum_ρ : ∑ d ∈ Finset.range (2 ^ σ), (blkRealIdxs p σ u inBlk d).length ≤ 2 ^ (2 * σ) := by
    have hlen := bucketSort_length (2 ^ σ) (fun i : Fin (2 ^ (2 * σ)) => recDigitNat p σ u (inBlk i).2)
      ((List.finRange (2 ^ (2 * σ))).filter (fun i => (inBlk i).1))
      (fun i _ => recDigitNat_lt p σ u (inBlk i).2)
    have heq : ∑ d ∈ Finset.range (2 ^ σ), (blkRealIdxs p σ u inBlk d).length =
        ((List.finRange (2 ^ (2 * σ))).filter (fun i => (inBlk i).1)).length := by
      rw [← hlen]; unfold bucketSort
      rw [List.length_flatMap, list_sum_map_range]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [blkRealIdxs]; rw [List.filter_filter]
      congr 1; refine List.filter_congr fun a _ => Bool.and_comm _ _
    rw [heq]
    calc ((List.finRange (2 ^ (2 * σ))).filter (fun i => (inBlk i).1)).length
        ≤ (List.finRange (2 ^ (2 * σ))).length := List.length_filter_le _ _
      _ = 2 ^ (2 * σ) := List.length_finRange
  have hPb : (2 ^ (2 * σ) / β + 2 ^ σ) * β = 2 ^ (2 * σ) + 2 ^ σ * β := by
    rw [Nat.add_mul, Nat.div_mul_cancel hβ_dvd]
  have hmul : blkPackStart p σ β u inBlk (2 ^ σ) * β ≤ (2 ^ (2 * σ) / β + 2 ^ σ) * β := by
    rw [hPb]; dsimp only [blkPackStart]; rw [Finset.sum_mul]
    calc ∑ d ∈ Finset.range (2 ^ σ), blkPackCnt p σ β u inBlk d * β
        ≤ ∑ d ∈ Finset.range (2 ^ σ), ((blkRealIdxs p σ u inBlk d).length + β) :=
          Finset.sum_le_sum fun d _ => blkPackCnt_mul_le p σ β u inBlk d
      _ = (∑ d ∈ Finset.range (2 ^ σ), (blkRealIdxs p σ u inBlk d).length) + 2 ^ σ * β := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (2 * σ) + 2 ^ σ * β := by omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma blkMainEntries_length (p σ β u : ℕ) (hβ : 1 ≤ β)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) :
    (blkMainEntries p σ β u inBlk).length = blkPackStart p σ β u inBlk (2 ^ σ) * β := by
  dsimp only [blkMainEntries, blkPackStart]
  rw [List.length_flatMap, list_sum_map_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => blkDigEntries_length p σ β u hβ inBlk d

private lemma blkAllEntries_length (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) :
    (blkMainEntries p σ β u inBlk).length ≤ 2 ^ (2 * σ) + 2 ^ σ * β ∧
    2 ^ (2 * σ) + 2 ^ σ * β ≤ 2 ^ (2 * σ + 1) ∧
    (blkAllEntries p σ β u inBlk).length = 2 ^ (2 * σ + 1) := by
  have hPb : (2 ^ (2 * σ) / β + 2 ^ σ) * β = 2 ^ (2 * σ) + 2 ^ σ * β := by
    rw [Nat.add_mul, Nat.div_mul_cancel hβ_dvd]
  have hm : (blkMainEntries p σ β u inBlk).length ≤ 2 ^ (2 * σ) + 2 ^ σ * β := by
    rw [blkMainEntries_length p σ β u hβ inBlk, ← hPb]
    exact Nat.mul_le_mul_right β (blkPackStart_le_P p σ β u hβ hβ_dvd inBlk)
  have hb' : 2 ^ (2 * σ) + 2 ^ σ * β ≤ 2 ^ (2 * σ + 1) := by
    have h1 : 2 ^ σ * β ≤ 2 ^ σ * 2 ^ σ := Nat.mul_le_mul_left _ hβ_le
    have h2 : 2 ^ σ * 2 ^ σ = 2 ^ (2 * σ) := by rw [← pow_add, two_mul]
    have h3 : 2 ^ (2 * σ + 1) = 2 * 2 ^ (2 * σ) := by rw [pow_succ']
    omega
  refine ⟨hm, hb', ?_⟩
  simp only [blkAllEntries, List.length_append, List.length_replicate]; omega

private lemma blkDigEntries_get_lt (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (d off : ℕ) (h1 : off < (blkDigEntries p σ β u inBlk d).length)
    (h2 : off < (blkRealIdxs p σ u inBlk d).length) :
    (blkDigEntries p σ β u inBlk d)[off]'h1 = some ((blkRealIdxs p σ u inBlk d)[off]'h2) := by
  unfold blkDigEntries at h1 ⊢
  rw [List.getElem_append_left (by simp; exact h2), List.getElem_map]

private lemma blkDigEntries_get_ge (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (d off : ℕ) (h1 : off < (blkDigEntries p σ β u inBlk d).length)
    (h2 : (blkRealIdxs p σ u inBlk d).length ≤ off) :
    (blkDigEntries p σ β u inBlk d)[off]'h1 = none := by
  unfold blkDigEntries at h1 ⊢
  rw [List.getElem_append_right (by simp; exact h2), List.getElem_replicate]

private lemma blkAllEntries_get_lt (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (m : ℕ) (h1 : m < (blkAllEntries p σ β u inBlk).length)
    (h2 : m < (blkMainEntries p σ β u inBlk).length) :
    (blkAllEntries p σ β u inBlk)[m]'h1 = (blkMainEntries p σ β u inBlk)[m]'h2 := by
  unfold blkAllEntries at h1 ⊢
  rw [List.getElem_append_left h2]

private lemma blkAllEntries_get_ge (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (m : ℕ) (h1 : m < (blkAllEntries p σ β u inBlk).length)
    (h2 : (blkMainEntries p σ β u inBlk).length ≤ m) :
    (blkAllEntries p σ β u inBlk)[m]'h1 = none := by
  unfold blkAllEntries at h1 ⊢
  rw [List.getElem_append_right h2, List.getElem_replicate]

private lemma blkAllEntries_get_main (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (d : ℕ) (hd : d < 2 ^ σ) (off : ℕ) (hoff : off < blkPackCnt p σ β u inBlk d * β) :
    ∃ hlt : blkPackStart p σ β u inBlk d * β + off < (blkAllEntries p σ β u inBlk).length,
      (blkAllEntries p σ β u inBlk)[blkPackStart p σ β u inBlk d * β + off]'hlt =
      (blkDigEntries p σ β u inBlk d)[off]'(by rw [blkDigEntries_length p σ β u hβ inBlk d]; exact hoff) := by
  have hlen := blkAllEntries_length p σ β u hβ hβ_dvd hβ_le inBlk
  have hps1 : blkPackStart p σ β u inBlk d + blkPackCnt p σ β u inBlk d ≤
      blkPackStart p σ β u inBlk (2 ^ σ) := by
    have : blkPackStart p σ β u inBlk (d + 1) ≤ blkPackStart p σ β u inBlk (2 ^ σ) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    simpa [blkPackStart, Finset.sum_range_succ] using this
  have hlt_main : blkPackStart p σ β u inBlk d * β + off < (blkMainEntries p σ β u inBlk).length := by
    rw [blkMainEntries_length p σ β u hβ inBlk]
    have h1 : (blkPackStart p σ β u inBlk d + blkPackCnt p σ β u inBlk d) * β ≤
        blkPackStart p σ β u inBlk (2 ^ σ) * β := Nat.mul_le_mul_right β hps1
    rw [Nat.add_mul] at h1; omega
  have hlt_all : blkPackStart p σ β u inBlk d * β + off < (blkAllEntries p σ β u inBlk).length := by
    rw [hlen.2.2]; omega
  refine ⟨hlt_all, ?_⟩
  rw [blkAllEntries_get_lt p σ β u inBlk _ hlt_all hlt_main]
  have hsplit : List.range (2 ^ σ) =
      List.range d ++ d :: (List.range (2 ^ σ - (d + 1))).map (· + (d + 1)) := by
    have h1 : 2 ^ σ = (d + 1) + (2 ^ σ - (d + 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ]
    simp [List.append_assoc, Nat.add_comm]
  have hpre_len : ((List.range d).flatMap (blkDigEntries p σ β u inBlk)).length =
      blkPackStart p σ β u inBlk d * β := by
    dsimp only [blkPackStart]
    rw [List.length_flatMap, list_sum_map_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d' _ => blkDigEntries_length p σ β u hβ inBlk d'
  have hmeq : blkMainEntries p σ β u inBlk =
      ((List.range d).flatMap (blkDigEntries p σ β u inBlk)) ++
      (blkDigEntries p σ β u inBlk d ++
        (((List.range (2 ^ σ - (d + 1))).map (· + (d + 1))).flatMap (blkDigEntries p σ β u inBlk))) := by
    dsimp only [blkMainEntries]
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hget : ∀ (A B C : List (Option (Fin (2 ^ (2 * σ))))) (m : ℕ) (hm : m < (A ++ (B ++ C)).length)
      (hA : A.length ≤ m) (hB : m - A.length < B.length),
      (A ++ (B ++ C))[m]'hm = B[m - A.length]'hB := by
    intro A B C m hm hA hB
    rw [List.getElem_append_right hA, List.getElem_append_left hB]
  rw [list_getElem_eq_of_eq hmeq rfl hlt_main (by rw [← hmeq]; exact hlt_main)]
  rw [hget _ _ _ _ _ (by omega) (by rw [blkDigEntries_length p σ β u hβ inBlk d, hpre_len]; omega)]
  exact list_getElem_eq_of_eq rfl (by omega) _ _

private lemma blkPackStart_find_digit (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (q : ℕ) (hq : q < blkPackStart p σ β u inBlk (2 ^ σ)) :
    ∃ d < 2 ^ σ, blkPackStart p σ β u inBlk d ≤ q ∧
      q < blkPackStart p σ β u inBlk d + blkPackCnt p σ β u inBlk d := by
  suffices ∀ D : ℕ, q < blkPackStart p σ β u inBlk D →
      ∃ d < D, blkPackStart p σ β u inBlk d ≤ q ∧
        q < blkPackStart p σ β u inBlk d + blkPackCnt p σ β u inBlk d from
    this (2 ^ σ) hq
  intro D
  induction D with
  | zero => simp [blkPackStart]
  | succ D ih =>
    intro hqD
    have hps : blkPackStart p σ β u inBlk (D + 1) =
        blkPackStart p σ β u inBlk D + blkPackCnt p σ β u inBlk D := by
      simp [blkPackStart, Finset.sum_range_succ]
    rw [hps] at hqD
    by_cases hlt : q < blkPackStart p σ β u inBlk D
    · obtain ⟨d, hd, h1, h2⟩ := ih hlt; exact ⟨d, by omega, h1, h2⟩
    · exact ⟨D, by omega, by omega, hqD⟩

private lemma blkAllEntries_filterMap (p σ β u : ℕ) (inBlk : Fin (2 ^ (2 * σ)) → Slot u) :
    (blkAllEntries p σ β u inBlk).filterMap id =
      (List.range (2 ^ σ)).flatMap (blkRealIdxs p σ u inBlk) ∧
    ((blkAllEntries p σ β u inBlk).filterMap id).Nodup ∧
    (∀ i : Fin (2 ^ (2 * σ)), i ∈ (blkAllEntries p σ β u inBlk).filterMap id ↔ (inBlk i).1 = true) := by
  have hfm : (blkAllEntries p σ β u inBlk).filterMap id =
      (List.range (2 ^ σ)).flatMap (blkRealIdxs p σ u inBlk) := by
    simp only [blkAllEntries, blkMainEntries, List.filterMap_append, List.filterMap_replicate,
      id_eq, List.append_nil, List.filterMap_flatMap]
    refine List.flatMap_congr fun d _ => ?_
    simp [blkDigEntries, List.filterMap_append, List.filterMap_map]
  refine ⟨hfm, ?_, ?_⟩
  · rw [hfm, List.nodup_flatMap]
    refine ⟨fun d _ => (List.nodup_finRange _).filter _, ?_⟩
    have hrg : (List.range (2 ^ σ)).Pairwise (· ≠ ·) := List.nodup_range
    refine hrg.imp fun {d₁ d₂} hne => ?_
    intro x hx1 hx2
    simp only [blkRealIdxs, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)
  · intro i
    rw [hfm]
    simp only [List.mem_flatMap, List.mem_range, blkRealIdxs, List.mem_filter,
      List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, h1, _⟩; exact h1
    · intro h1; exact ⟨recDigitNat p σ u (inBlk i).2, recDigitNat_lt _ _ _ _, h1, rfl⟩

private lemma blkAllEntries_real_loc (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (n : Fin (2 ^ (2 * σ + 1))) (i : Fin (2 ^ (2 * σ)))
    (hn : (blkAllEntries p σ β u inBlk)[n.1]'(by
      rw [(blkAllEntries_length p σ β u hβ hβ_dvd hβ_le inBlk).2.2]; exact n.2) = some i) :
    ∃ (d : ℕ) (_ : d < 2 ^ σ) (off : ℕ) (hoff : off < (blkRealIdxs p σ u inBlk d).length),
      n.1 = blkPackStart p σ β u inBlk d * β + off ∧
      (blkRealIdxs p σ u inBlk d)[off]'hoff = i ∧
      recDigitNat p σ u (inBlk i).2 = d := by
  have hlen := blkAllEntries_length p σ β u hβ hβ_dvd hβ_le inBlk
  have hlt_main : n.1 < (blkMainEntries p σ β u inBlk).length := by
    by_contra hge
    have h1 := blkAllEntries_get_ge p σ β u inBlk n.1 (by rw [hlen.2.2]; exact n.2) (by omega)
    rw [h1] at hn; cases hn
  rw [blkMainEntries_length p σ β u hβ inBlk] at hlt_main
  let q := n.1 / β
  let j := n.1 % β
  have hq_lt : q < blkPackStart p σ β u inBlk (2 ^ σ) :=
    Nat.div_lt_of_lt_mul (mul_comm (blkPackStart p σ β u inBlk (2 ^ σ)) β ▸ hlt_main)
  obtain ⟨d, hd, hqd1, hqd2⟩ := blkPackStart_find_digit p σ β u inBlk q hq_lt
  let off := (q - blkPackStart p σ β u inBlk d) * β + j
  have hoff_kβ : off < blkPackCnt p σ β u inBlk d * β :=
    mul_add_lt_mul_of_lt (by omega) (Nat.mod_lt _ (by omega))
  have hn_eq : n.1 = blkPackStart p σ β u inBlk d * β + off := by
    have hdiv : q * β + j = n.1 := by rw [mul_comm]; exact Nat.div_add_mod n.1 β
    have h1 : blkPackStart p σ β u inBlk d * β + (q - blkPackStart p σ β u inBlk d) * β = q * β := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hqd1]
    dsimp only [off]; omega
  obtain ⟨hlt_all, hget⟩ := blkAllEntries_get_main p σ β u hβ hβ_dvd hβ_le inBlk d hd off hoff_kβ
  have hget_n : (blkAllEntries p σ β u inBlk)[blkPackStart p σ β u inBlk d * β + off]'hlt_all = some i :=
    (list_getElem_eq_of_eq rfl hn_eq.symm hlt_all _).trans hn
  rw [hget_n] at hget
  have hoff_ρ : off < (blkRealIdxs p σ u inBlk d).length := by
    by_contra hge
    have h1 := blkDigEntries_get_ge p σ β u inBlk d off
      (by rw [blkDigEntries_length p σ β u hβ inBlk d]; exact hoff_kβ) (by omega)
    rw [h1] at hget; cases hget
  have hsome := blkDigEntries_get_lt p σ β u inBlk d off
    (by rw [blkDigEntries_length p σ β u hβ inBlk d]; exact hoff_kβ) hoff_ρ
  rw [hsome] at hget
  have hi_eq : (blkRealIdxs p σ u inBlk d)[off]'hoff_ρ = i := Option.some.inj hget.symm
  have hmem_r : i ∈ blkRealIdxs p σ u inBlk d := by rw [← hi_eq]; exact List.getElem_mem _
  simp only [blkRealIdxs, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq] at hmem_r
  exact ⟨d, hd, off, hoff_ρ, hn_eq, hi_eq, hmem_r.2⟩

private lemma list_option_nodup_getElem {α : Type} {L : List (Option α)}
    (hnd : (L.filterMap id).Nodup) {a b : ℕ} (ha : a < L.length) (hb : b < L.length)
    {x : α} (hxa : L[a]'ha = some x) (hxb : L[b]'hb = some x) : a = b := by
  induction L generalizing a b with
  | nil => cases ha
  | cons e t ih =>
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
        simp only [List.getElem_cons_zero] at hxa
        subst hxa
        simp only [List.filterMap_cons, id_eq, List.nodup_cons] at hnd
        exfalso; apply hnd.1
        rw [List.mem_filterMap]
        exact ⟨some x, by rw [← hxb]; exact List.getElem_mem _, rfl⟩
    | succ a' =>
      cases b with
      | zero =>
        simp only [List.getElem_cons_zero] at hxb
        subst hxb
        simp only [List.filterMap_cons, id_eq, List.nodup_cons] at hnd
        exfalso; apply hnd.1
        rw [List.mem_filterMap]
        exact ⟨some x, by rw [← hxa]; exact List.getElem_mem _, rfl⟩
      | succ b' =>
        have hndt : (t.filterMap id).Nodup := by
          cases e with
          | none => simpa using hnd
          | some z => exact (List.nodup_cons.mp (by simpa using hnd)).2
        have := ih hndt (by simpa using ha) (by simpa using hb) (by simpa using hxa) (by simpa using hxb)
        omega

private lemma list_take_split_getElem {α : Type} (L : List α) {n : ℕ} (hn : n < L.length) :
    L = L.take n ++ L[n]'hn :: L.drop (n + 1) := by
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp
  · by_cases hi : i < n
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      have htl : (L.take n).length = n := by simp; omega
      by_cases heq : i = n
      · subst heq
        simp only [show i - (L.take i).length = 0 by omega, List.getElem_cons_zero]
      · have hsub : i - (L.take n).length = (i - n - 1) + 1 := by omega
        rw [list_getElem_eq_of_eq rfl hsub _ (by simp; omega), List.getElem_cons_succ,
          List.getElem_drop]
        exact list_getElem_eq_of_eq rfl (by omega) _ _

private lemma blkAllEntries_none_count (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) :
    ((blkAllEntries p σ β u inBlk).filter Option.isNone).length =
      ((List.finRange (2 ^ (2 * σ + 1))).filter (fun i => !(blkExtIn inBlk i).1)).length := by
  have hlen := (blkAllEntries_length p σ β u hβ hβ_dvd hβ_le inBlk).2.2
  have hfm := blkAllEntries_filterMap p σ β u inBlk
  have hcount_opt : ∀ L : List (Option (Fin (2 ^ (2 * σ)))),
      (L.filterMap id).length + (L.filter Option.isNone).length = L.length := by
    intro L; induction L with
    | nil => simp
    | cons a t ih =>
      cases a with
      | none =>
        have h1 : (none :: t).filterMap id = t.filterMap id := rfl
        have h2 : (none :: t).filter Option.isNone = none :: t.filter Option.isNone := rfl
        rw [h1, h2, List.length_cons, List.length_cons]; omega
      | some x =>
        have h1 : (some x :: t).filterMap id = x :: t.filterMap id := rfl
        have h2 : (some x :: t).filter Option.isNone = t.filter Option.isNone := rfl
        rw [h1, h2, List.length_cons, List.length_cons]; omega
  have hcount_bool : ∀ (L : List (Fin (2 ^ (2 * σ + 1)))) (P : Fin (2 ^ (2 * σ + 1)) → Bool),
      (L.filter P).length + (L.filter (fun x => !P x)).length = L.length := by
    intro L P; induction L with
    | nil => simp
    | cons a t ih => cases hP : P a <;> simp [hP] <;> omega
  have h1 := hcount_opt (blkAllEntries p σ β u inBlk)
  rw [hlen] at h1
  have h2 := hcount_bool (List.finRange (2 ^ (2 * σ + 1))) (fun i => (blkExtIn inBlk i).1)
  rw [List.length_finRange] at h2
  have hB2 : 2 ^ (2 * σ + 1) = 2 * 2 ^ (2 * σ) := by rw [pow_succ']
  have hreal_eq : ((blkAllEntries p σ β u inBlk).filterMap id).length =
      ((List.finRange (2 ^ (2 * σ + 1))).filter (fun i => (blkExtIn inBlk i).1)).length := by
    have hc1 : ((blkAllEntries p σ β u inBlk).filterMap id).length =
        (Finset.univ.filter (fun i : Fin (2 ^ (2 * σ)) => (inBlk i).1 = true)).card := by
      rw [← List.toFinset_card_of_nodup hfm.2.1]
      congr 1; ext i; rw [List.mem_toFinset, hfm.2.2]; simp
    have hc2 : ((List.finRange (2 ^ (2 * σ + 1))).filter (fun i => (blkExtIn inBlk i).1)).length =
        (Finset.univ.filter (fun i : Fin (2 ^ (2 * σ + 1)) => (blkExtIn inBlk i).1 = true)).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    rw [hc1, hc2]
    refine Finset.card_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (2 ^ (2 * σ + 1)))) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simp [blkExtIn, i.2, hi]
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (2 ^ (2 * σ + 1)) → ℕ) h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp only [blkExtIn] at hi
      split_ifs at hi with hlt
      exact ⟨⟨i.1, hlt⟩, by simp [hi], Fin.ext rfl⟩
  omega

private lemma blockRadix_exists (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (hvd : validDummies inBlk) :
    ∃ (out : Fin (2 ^ (2 * σ + 1)) → Slot u)
      (g : Fin (2 ^ (2 * σ + 1)) → Fin (2 ^ (2 * σ + 1))),
      BlockRadixValid p σ β u inBlk out g ∧
      (let b' := 2 ^ (2 * σ) + 2 ^ σ * β
       let P := 2 ^ (2 * σ) / β + 2 ^ σ
       have hb' : b' ≤ 2 ^ (2 * σ + 1) := (blkAllEntries_length p σ β u hβ hβ_dvd hβ_le inBlk).2.1
       let outTrunc : Fin b' → Slot u := fun n => out ⟨n.1, by omega⟩
       validDummies outTrunc ∧
       (∀ q : Fin P, PackWellFormed p σ β u hβ
         (fun j : Fin β => outTrunc ⟨q.1 * β + j.1, by
           have hPb : P * β = b' := by dsimp only [P, b']; rw [Nat.add_mul, Nat.div_mul_cancel hβ_dvd]
           rw [← hPb]; exact mul_add_lt_mul_of_lt q.2 j.2⟩)) ∧
       realsList outTrunc = bucketSort (2 ^ σ) (recDigitNat p σ u) (realsList inBlk)) := by
  have hlen := blkAllEntries_length p σ β u hβ hβ_dvd hβ_le inBlk
  have hfm := blkAllEntries_filterMap p σ β u inBlk
  have hB2 : 2 ^ (2 * σ + 1) = 2 * 2 ^ (2 * σ) := by rw [pow_succ']
  let L := blkAllEntries p σ β u inBlk
  let dumIn := (List.finRange (2 ^ (2 * σ + 1))).filter (fun i => !(blkExtIn inBlk i).1)
  have hnone_eq : (L.filter Option.isNone).length = dumIn.length :=
    blkAllEntries_none_count p σ β u hβ hβ_dvd hβ_le inBlk
  let dumRank (n : ℕ) : ℕ := ((L.take n).filter Option.isNone).length
  have hdumRank_lt : ∀ (n : Fin (2 ^ (2 * σ + 1))),
      L[n.1]'(by rw [hlen.2.2]; exact n.2) = none → dumRank n.1 < dumIn.length := by
    intro n hn
    rw [← hnone_eq]
    have hsp := list_take_split_getElem L (by rw [hlen.2.2]; exact n.2)
    conv_rhs => rw [hsp]
    dsimp only [dumRank]
    rw [List.filter_append, List.length_append, List.filter_cons, hn]; simp
  have hdumRank_mono : ∀ {n₁ n₂ : Fin (2 ^ (2 * σ + 1))}, n₁ < n₂ →
      L[n₁.1]'(by rw [hlen.2.2]; exact n₁.2) = none →
      L[n₂.1]'(by rw [hlen.2.2]; exact n₂.2) = none →
      dumRank n₁.1 < dumRank n₂.1 := by
    intro n₁ n₂ hlt hn1 _
    have hlt_take : n₁.1 < (L.take n₂.1).length := by
      simp only [List.length_take, lt_min_iff]; exact ⟨hlt, by rw [hlen.2.2]; exact n₁.2⟩
    have hsp := list_take_split_getElem (L.take n₂.1) hlt_take
    have htk : (L.take n₂.1).take n₁.1 = L.take n₁.1 := by
      rw [List.take_take, Nat.min_eq_left (le_of_lt hlt)]
    have hget : (L.take n₂.1)[n₁.1]'hlt_take = none := by
      rw [List.getElem_take]; exact hn1
    dsimp only [dumRank]
    conv_rhs => rw [hsp, htk, hget]
    rw [List.filter_append, List.length_append, List.filter_cons]; simp
  let g : Fin (2 ^ (2 * σ + 1)) → Fin (2 ^ (2 * σ + 1)) := fun n =>
    match h : L[n.1]'(by rw [hlen.2.2]; exact n.2) with
    | some i => ⟨i.1, by omega⟩
    | none => dumIn[dumRank n.1]'(hdumRank_lt n h)
  let out : Fin (2 ^ (2 * σ + 1)) → Slot u := fun n => blkExtIn inBlk (g n)
  have hg_some : ∀ (n : Fin (2 ^ (2 * σ + 1))) (i : Fin (2 ^ (2 * σ))),
      L[n.1]'(by rw [hlen.2.2]; exact n.2) = some i → g n = ⟨i.1, by omega⟩ := by
    intro n i hi; dsimp only [g]; split <;> rename_i heq
    · rw [hi] at heq; cases heq; rfl
    · rw [hi] at heq; cases heq
  have hg_none : ∀ (n : Fin (2 ^ (2 * σ + 1))) (hn : L[n.1]'(by rw [hlen.2.2]; exact n.2) = none),
      g n = dumIn[dumRank n.1]'(hdumRank_lt n hn) := by
    intro n hn; dsimp only [g]; split <;> rename_i heq
    · rw [hn] at heq; cases heq
    · rfl
  have hout_some : ∀ (n : Fin (2 ^ (2 * σ + 1))) (i : Fin (2 ^ (2 * σ))),
      L[n.1]'(by rw [hlen.2.2]; exact n.2) = some i →
      g n = ⟨i.1, by omega⟩ ∧ out n = inBlk i ∧ (inBlk i).1 = true := by
    intro n i hi
    have hgn := hg_some n i hi
    have houtn : out n = inBlk i := by simp [out, hgn, blkExtIn, i.2]
    have hmem : i ∈ L.filterMap id := by
      rw [List.mem_filterMap]; exact ⟨some i, by rw [← hi]; exact List.getElem_mem _, rfl⟩
    exact ⟨hgn, houtn, (hfm.2.2 i).mp hmem⟩
  have hout_none : ∀ (n : Fin (2 ^ (2 * σ + 1))),
      L[n.1]'(by rw [hlen.2.2]; exact n.2) = none →
      (out n).1 = false ∧ out n = (false, fun _ => false) := by
    intro n hn
    have hgn := hg_none n hn
    have hmem : g n ∈ dumIn := by rw [hgn]; exact List.getElem_mem _
    simp only [dumIn, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at hmem
    have hvd_ext : ∀ m : Fin (2 ^ (2 * σ + 1)), (blkExtIn inBlk m).1 = false →
        blkExtIn inBlk m = (false, fun _ => false) := by
      intro m hm
      dsimp only [blkExtIn] at hm ⊢
      split_ifs with hlt
      · simp only [hlt, ↓reduceDIte] at hm
        exact Prod.ext hm (hvd ⟨m.1, hlt⟩ hm)
      · rfl
    exact ⟨hmem, hvd_ext (g n) hmem⟩
  -- `g` is bijective
  have hg_inj : Function.Injective g := by
    intro n₁ n₂ heq
    cases h1 : L[n₁.1]'(by rw [hlen.2.2]; exact n₁.2) with
    | some i₁ =>
      cases h2 : L[n₂.1]'(by rw [hlen.2.2]; exact n₂.2) with
      | some i₂ =>
        have hg1 := (hout_some n₁ i₁ h1).1
        have hg2 := (hout_some n₂ i₂ h2).1
        rw [hg1, hg2] at heq
        have hi_eq : i₁ = i₂ := Fin.ext (congrArg (Fin.val : Fin (2 ^ (2 * σ + 1)) → ℕ) heq)
        subst hi_eq
        exact Fin.ext (list_option_nodup_getElem hfm.2.1
          (by rw [hlen.2.2]; exact n₁.2) (by rw [hlen.2.2]; exact n₂.2) h1 h2)
      | none =>
        have h1o := (hout_some n₁ i₁ h1).2.1
        have h1t := (hout_some n₁ i₁ h1).2.2
        have h2f := (hout_none n₂ h2).1
        have : (out n₁).1 = (out n₂).1 := by simp [out, heq]
        rw [h1o, h1t, h2f] at this; exact Bool.noConfusion this
    | none =>
      cases h2 : L[n₂.1]'(by rw [hlen.2.2]; exact n₂.2) with
      | some i₂ =>
        have h2o := (hout_some n₂ i₂ h2).2.1
        have h2t := (hout_some n₂ i₂ h2).2.2
        have h1f := (hout_none n₁ h1).1
        have : (out n₁).1 = (out n₂).1 := by simp [out, heq]
        rw [h2o, h2t, h1f] at this; exact Bool.noConfusion this
      | none =>
        have hg1 := hg_none n₁ h1
        have hg2 := hg_none n₂ h2
        rw [hg1, hg2] at heq
        have hr_eq : dumRank n₁.1 = dumRank n₂.1 :=
          (List.Nodup.getElem_inj_iff ((List.nodup_finRange _).filter _)).mp heq
        by_contra hne
        have : n₁.1 ≠ n₂.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne this with hlt | hlt
        · exact absurd hr_eq (ne_of_lt (hdumRank_mono hlt h1 h2))
        · exact absurd hr_eq.symm (ne_of_lt (hdumRank_mono hlt h2 h1))
  have hg_bij : Function.Bijective g := ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  -- Prove `BlockRadixValid`
  have hvalid : BlockRadixValid p σ β u inBlk out g := by
    refine ⟨hg_bij, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Rule 0
      intro n hn
      have hnone : L[n.1]'(by rw [hlen.2.2]; exact n.2) = none :=
        blkAllEntries_get_ge p σ β u inBlk n.1 (by rw [hlen.2.2]; exact n.2) (by omega)
      exact (hout_none n hnone).2
    · -- Rule 1
      intro n₁ n₂ hlt h1t h2t
      cases h1 : L[n₁.1]'(by rw [hlen.2.2]; exact n₁.2) with
      | none => exact absurd (hout_none n₁ h1).1 (by rw [h1t]; decide)
      | some i₁ =>
        cases h2 : L[n₂.1]'(by rw [hlen.2.2]; exact n₂.2) with
        | none => exact absurd (hout_none n₂ h2).1 (by rw [h2t]; decide)
        | some i₂ =>
          obtain ⟨d₁, _, off₁, hoff₁, hn₁, hi₁, hdig₁⟩ :=
            blkAllEntries_real_loc p σ β u hβ hβ_dvd hβ_le inBlk n₁ i₁ h1
          obtain ⟨d₂, _, off₂, hoff₂, hn₂, hi₂, hdig₂⟩ :=
            blkAllEntries_real_loc p σ β u hβ hβ_dvd hβ_le inBlk n₂ i₂ h2
          rw [(hout_some n₁ i₁ h1).2.1, (hout_some n₂ i₂ h2).2.1, hdig₁, hdig₂]
          by_cases hd_lt : d₁ < d₂
          · exact Or.inl hd_lt
          · have hd_eq : d₁ = d₂ := by
              by_contra hne
              have hps : blkPackStart p σ β u inBlk (d₂ + 1) ≤ blkPackStart p σ β u inBlk d₁ :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
              have hps2 : blkPackStart p σ β u inBlk (d₂ + 1) =
                  blkPackStart p σ β u inBlk d₂ + blkPackCnt p σ β u inBlk d₂ := by
                simp [blkPackStart, Finset.sum_range_succ]
              have hle2 := lt_of_lt_of_le hoff₂ (blkRealIdxs_le_packCnt p σ β u hβ inBlk d₂)
              have hmul : (blkPackStart p σ β u inBlk d₂ + blkPackCnt p σ β u inBlk d₂) * β ≤
                  blkPackStart p σ β u inBlk d₁ * β := Nat.mul_le_mul_right β (by omega)
              rw [Nat.add_mul] at hmul
              have hn_lt : n₁.1 < n₂.1 := hlt
              omega
            subst hd_eq
            right; refine ⟨rfl, ?_⟩
            rw [(hout_some n₁ i₁ h1).1, (hout_some n₂ i₂ h2).1]
            have hpw : (blkRealIdxs p σ u inBlk d₁).Pairwise (· < ·) :=
              (pairwise_lt_finRange (2 ^ (2 * σ))).filter _
            have hilt : (blkRealIdxs p σ u inBlk d₁)[off₁]'hoff₁ <
                (blkRealIdxs p σ u inBlk d₁)[off₂]'hoff₂ :=
              List.pairwise_iff_getElem.mp hpw off₁ off₂ hoff₁ hoff₂ (by
                have : n₁.1 < n₂.1 := hlt; omega)
            rw [hi₁, hi₂] at hilt; exact hilt
    · -- Rule 2
      intro n₁ n₂ hlt h1f h2f
      cases h1 : L[n₁.1]'(by rw [hlen.2.2]; exact n₁.2) with
      | some i₁ =>
        rw [(hout_some n₁ i₁ h1).2.1, (hout_some n₁ i₁ h1).2.2] at h1f; exact Bool.noConfusion h1f
      | none =>
        cases h2 : L[n₂.1]'(by rw [hlen.2.2]; exact n₂.2) with
        | some i₂ =>
          rw [(hout_some n₂ i₂ h2).2.1, (hout_some n₂ i₂ h2).2.2] at h2f; exact Bool.noConfusion h2f
        | none =>
          have hg1 := hg_none n₁ h1
          have hg2 := hg_none n₂ h2
          rw [hg1, hg2]
          have hpw : dumIn.Pairwise (· < ·) :=
            (pairwise_lt_finRange (2 ^ (2 * σ + 1))).filter _
          exact List.pairwise_iff_getElem.mp hpw _ _ (hdumRank_lt n₁ h1) (hdumRank_lt n₂ h2)
            (hdumRank_mono hlt h1 h2)
    · -- Rule 3
      intro q j hj h1 h2 h2t
      cases ha2 : L[q.1 * β + (j + 1)]'(by rw [hlen.2.2]; exact h2) with
      | none => exact absurd (hout_none ⟨q.1 * β + (j + 1), h2⟩ ha2).1 (by rw [h2t]; decide)
      | some i₂ =>
        obtain ⟨d, hd, off₂, hoff₂, hpos2, _, hdig₂⟩ :=
          blkAllEntries_real_loc p σ β u hβ hβ_dvd hβ_le inBlk ⟨q.1 * β + (j + 1), h2⟩ i₂ ha2
        dsimp only at hpos2
        have hq_ge : blkPackStart p σ β u inBlk d ≤ q.1 := by
          by_contra hlt
          have h1' := mul_add_lt_mul_of_lt (show q.1 < blkPackStart p σ β u inBlk d by omega) hj
          omega
        have h1' : blkPackStart p σ β u inBlk d * β + (q.1 - blkPackStart p σ β u inBlk d) * β = q.1 * β := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hq_ge]
        have hoff1_lt : (q.1 - blkPackStart p σ β u inBlk d) * β + j < (blkRealIdxs p σ u inBlk d).length := by
          omega
        have hoff1_kβ := lt_of_lt_of_le hoff1_lt (blkRealIdxs_le_packCnt p σ β u hβ inBlk d)
        obtain ⟨hlt_all, hget1⟩ := blkAllEntries_get_main p σ β u hβ hβ_dvd hβ_le inBlk d hd
          ((q.1 - blkPackStart p σ β u inBlk d) * β + j) hoff1_kβ
        have hsome1 := blkDigEntries_get_lt p σ β u inBlk d
          ((q.1 - blkPackStart p σ β u inBlk d) * β + j)
          (by rw [blkDigEntries_length p σ β u hβ inBlk d]; exact hoff1_kβ) hoff1_lt
        rw [hsome1] at hget1
        have hpos1 : blkPackStart p σ β u inBlk d * β + ((q.1 - blkPackStart p σ β u inBlk d) * β + j) =
            q.1 * β + j := by omega
        have ha1 : L[q.1 * β + j]'(by rw [hlen.2.2]; exact h1) =
            some ((blkRealIdxs p σ u inBlk d)[(q.1 - blkPackStart p σ β u inBlk d) * β + j]'hoff1_lt) :=
          (list_getElem_eq_of_eq rfl hpos1.symm _ hlt_all).trans hget1
        have hs1 := hout_some ⟨q.1 * β + j, h1⟩ _ ha1
        have hs2 := hout_some ⟨q.1 * β + (j + 1), h2⟩ i₂ ha2
        have hmem1 : (blkRealIdxs p σ u inBlk d)[(q.1 - blkPackStart p σ β u inBlk d) * β + j]'hoff1_lt ∈
            blkRealIdxs p σ u inBlk d := List.getElem_mem _
        have hdig1 : recDigitNat p σ u
            (inBlk ((blkRealIdxs p σ u inBlk d)[(q.1 - blkPackStart p σ β u inBlk d) * β + j]'hoff1_lt)).2 = d := by
          have hm := List.mem_filter.mp hmem1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          exact hm.2.2
        rw [hs1.2.1, hs2.2.1]
        exact ⟨hs1.2.2, by rw [hdig1, hdig₂]⟩
    · -- Rule 4
      intro q _ h1 h2 h1f
      have hq_ge : blkPackStart p σ β u inBlk (2 ^ σ) ≤ q := by
        by_contra hlt
        obtain ⟨d, hd, hqd1, hqd2⟩ := blkPackStart_find_digit p σ β u inBlk q (by omega)
        have hoff_lt : (q - blkPackStart p σ β u inBlk d) * β < (blkRealIdxs p σ u inBlk d).length := by
          have hpred := blkPackCnt_pred_lt p σ β u hβ inBlk d (by omega)
          exact lt_of_le_of_lt (Nat.mul_le_mul_right β (by omega)) hpred
        have hoff_kβ := lt_of_lt_of_le hoff_lt (blkRealIdxs_le_packCnt p σ β u hβ inBlk d)
        obtain ⟨hlt_all, hget⟩ := blkAllEntries_get_main p σ β u hβ hβ_dvd hβ_le inBlk d hd
          ((q - blkPackStart p σ β u inBlk d) * β) hoff_kβ
        have hsome := blkDigEntries_get_lt p σ β u inBlk d ((q - blkPackStart p σ β u inBlk d) * β)
          (by rw [blkDigEntries_length p σ β u hβ inBlk d]; exact hoff_kβ) hoff_lt
        rw [hsome] at hget
        have hpos : blkPackStart p σ β u inBlk d * β + (q - blkPackStart p σ β u inBlk d) * β = q * β := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hqd1]
        have ha : L[q * β]'(by rw [hlen.2.2]; exact h1) =
            some ((blkRealIdxs p σ u inBlk d)[(q - blkPackStart p σ β u inBlk d) * β]'hoff_lt) :=
          (list_getElem_eq_of_eq rfl hpos.symm _ hlt_all).trans hget
        have hs := hout_some ⟨q * β, h1⟩ _ ha
        rw [hs.2.1, hs.2.2] at h1f; exact Bool.noConfusion h1f
      have hnone2 : L[(q + 1) * β]'(by rw [hlen.2.2]; exact h2) = none := by
        have hge2 : (blkMainEntries p σ β u inBlk).length ≤ (q + 1) * β := by
          rw [blkMainEntries_length p σ β u hβ inBlk]; exact Nat.mul_le_mul_right β (by omega)
        exact blkAllEntries_get_ge p σ β u inBlk _ (by rw [hlen.2.2]; exact h2) hge2
      exact (hout_none ⟨(q + 1) * β, h2⟩ hnone2).1
    · -- Rule 5
      intro q _ h1 hl h2 h1t hlf h2t
      cases ha1 : L[q * β]'(by rw [hlen.2.2]; exact h1) with
      | none => exact absurd (hout_none ⟨q * β, h1⟩ ha1).1 (by rw [h1t]; decide)
      | some i₁ =>
        cases ha2 : L[(q + 1) * β]'(by rw [hlen.2.2]; exact h2) with
        | none => exact absurd (hout_none ⟨(q + 1) * β, h2⟩ ha2).1 (by rw [h2t]; decide)
        | some i₂ =>
          obtain ⟨d₁, hd₁, off₁, hoff₁, hpos1, _, hdig₁⟩ :=
            blkAllEntries_real_loc p σ β u hβ hβ_dvd hβ_le inBlk ⟨q * β, h1⟩ i₁ ha1
          obtain ⟨d₂, _, off₂, hoff₂, hpos2, _, hdig₂⟩ :=
            blkAllEntries_real_loc p σ β u hβ hβ_dvd hβ_le inBlk ⟨(q + 1) * β, h2⟩ i₂ ha2
          dsimp only at hpos1 hpos2
          rw [(hout_some ⟨q * β, h1⟩ i₁ ha1).2.1, (hout_some ⟨(q + 1) * β, h2⟩ i₂ ha2).2.1,
            hdig₁, hdig₂]
          have hq_ge1 : blkPackStart p σ β u inBlk d₁ ≤ q := by
            have : blkPackStart p σ β u inBlk d₁ * β ≤ q * β := by omega
            exact Nat.le_of_mul_le_mul_right this (by omega)
          have h1' : blkPackStart p σ β u inBlk d₁ * β + (q - blkPackStart p σ β u inBlk d₁) * β = q * β := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hq_ge1]
          have hlast_ge : (blkRealIdxs p σ u inBlk d₁).length ≤
              (q - blkPackStart p σ β u inBlk d₁) * β + (β - 1) := by
            by_contra hlt
            have hoffl_ρ : (q - blkPackStart p σ β u inBlk d₁) * β + (β - 1) <
                (blkRealIdxs p σ u inBlk d₁).length := by omega
            have hoffl_kβ := lt_of_lt_of_le hoffl_ρ (blkRealIdxs_le_packCnt p σ β u hβ inBlk d₁)
            obtain ⟨hlt_all, hgetl⟩ := blkAllEntries_get_main p σ β u hβ hβ_dvd hβ_le inBlk d₁ hd₁
              ((q - blkPackStart p σ β u inBlk d₁) * β + (β - 1)) hoffl_kβ
            have hsomel := blkDigEntries_get_lt p σ β u inBlk d₁
              ((q - blkPackStart p σ β u inBlk d₁) * β + (β - 1))
              (by rw [blkDigEntries_length p σ β u hβ inBlk d₁]; exact hoffl_kβ) hoffl_ρ
            rw [hsomel] at hgetl
            have hposl : blkPackStart p σ β u inBlk d₁ * β +
                ((q - blkPackStart p σ β u inBlk d₁) * β + (β - 1)) = q * β + (β - 1) := by omega
            have hal : L[q * β + (β - 1)]'(by rw [hlen.2.2]; exact hl) =
                some ((blkRealIdxs p σ u inBlk d₁)[(q - blkPackStart p σ β u inBlk d₁) * β + (β - 1)]'hoffl_ρ) :=
              (list_getElem_eq_of_eq rfl hposl.symm _ hlt_all).trans hgetl
            have hsl := hout_some ⟨q * β + (β - 1), hl⟩ _ hal
            rw [hsl.2.1, hsl.2.2] at hlf; exact Bool.noConfusion hlf
          have hq1_ge : blkPackStart p σ β u inBlk (d₁ + 1) ≤ q + 1 := by
            have hps : blkPackStart p σ β u inBlk (d₁ + 1) =
                blkPackStart p σ β u inBlk d₁ + blkPackCnt p σ β u inBlk d₁ := by
              simp [blkPackStart, Finset.sum_range_succ]
            rw [hps]
            have h2' : blkPackCnt p σ β u inBlk d₁ ≤ q - blkPackStart p σ β u inBlk d₁ + 1 := by
              dsimp only [blkPackCnt]
              rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm β]
              have hmul : (q - blkPackStart p σ β u inBlk d₁ + 1) * β =
                  (q - blkPackStart p σ β u inBlk d₁) * β + β := by ring
              omega
            omega
          have hq1_lt : q + 1 < blkPackStart p σ β u inBlk (d₂ + 1) := by
            have hps : blkPackStart p σ β u inBlk (d₂ + 1) =
                blkPackStart p σ β u inBlk d₂ + blkPackCnt p σ β u inBlk d₂ := by
              simp [blkPackStart, Finset.sum_range_succ]
            rw [hps]
            have hlt2 := lt_of_lt_of_le hoff₂ (blkRealIdxs_le_packCnt p σ β u hβ inBlk d₂)
            have hmul : (q + 1) * β < (blkPackStart p σ β u inBlk d₂ + blkPackCnt p σ β u inBlk d₂) * β := by
              rw [hpos2, Nat.add_mul]; omega
            exact Nat.lt_of_mul_lt_mul_right hmul
          by_contra hge
          have hps_le : blkPackStart p σ β u inBlk (d₂ + 1) ≤ blkPackStart p σ β u inBlk (d₁ + 1) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          omega
  -- Prove the 3 properties of `outTrunc`
  refine ⟨out, g, hvalid, ?_⟩
  dsimp only
  let b' := 2 ^ (2 * σ) + 2 ^ σ * β
  let P := 2 ^ (2 * σ) / β + 2 ^ σ
  let outTrunc : Fin b' → Slot u := fun n => out ⟨n.1, by omega⟩
  have hPb : P * β = b' := by dsimp only [P, b']; rw [Nat.add_mul, Nat.div_mul_cancel hβ_dvd]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    cases ha : L[n.1]'(by rw [hlen.2.2]; omega) with
    | none => exact congrArg Prod.snd (hout_none ⟨n.1, by omega⟩ ha).2
    | some i =>
      have hs := hout_some ⟨n.1, by omega⟩ i ha
      dsimp only [outTrunc] at hn; rw [hs.2.1, hs.2.2] at hn; exact Bool.noConfusion hn
  · intro q
    have hq_ltB : ∀ j : ℕ, j < β → q.1 * β + j < 2 ^ (2 * σ + 1) := fun j hj => by
      have h1 := mul_add_lt_mul_of_lt (show q.1 < P from q.2) hj
      have hb' := hlen.2.1
      dsimp only [b'] at hPb; omega
    have h0lt : q.1 * β < 2 ^ (2 * σ + 1) := by simpa using hq_ltB 0 (by omega)
    by_cases h0 : (out ⟨q.1 * β, h0lt⟩).1 = true
    · right
      refine ⟨by simpa [outTrunc] using h0, fun j hj => ?_⟩
      rcases j with ⟨m, hm⟩
      induction m with
      | zero => rfl
      | succ m ih =>
        have h1lt := hq_ltB m (by omega)
        have h2lt := hq_ltB (m + 1) hm
        have hr3 := hvalid.2.2.2.2.2.1 q m hm h1lt h2lt (by simpa [outTrunc] using hj)
        exact hr3.2.symm.trans (ih (by omega) (by simpa [outTrunc] using hr3.1))
    · left
      intro j; rcases j with ⟨m, hm⟩
      induction m with
      | zero => exact Bool.eq_false_iff.mpr (by simpa [outTrunc] using h0)
      | succ m ih =>
        have hprev := ih (by omega)
        by_contra ht
        have h1lt := hq_ltB m (by omega)
        have h2lt := hq_ltB (m + 1) hm
        have ht' : (out ⟨q.1 * β + (m + 1), h2lt⟩).1 = true := by
          have := Bool.eq_true_of_not_eq_false ht; simpa [outTrunc] using this
        have hr3 := hvalid.2.2.2.2.2.1 q m hm h1lt h2lt ht'
        have hpf : (out ⟨q.1 * β + m, h1lt⟩).1 = false := by simpa [outTrunc] using hprev
        rw [hr3.1] at hpf; exact Bool.noConfusion hpf
  · have htrunc_eq : realsList outTrunc =
        (L.take b').filterMap (fun o => o.map (fun i => (inBlk i).2)) := by
      have hlist : L.take b' =
          (List.finRange b').map (fun n => L[n.1]'(by rw [hlen.2.2]; omega)) := by
        refine List.ext_getElem ?_ fun m hm1 hm2 => by simp
        simp only [List.length_take, List.length_map, List.length_finRange]
        have hLlen : L.length = 2 ^ (2 * σ + 1) := hlen.2.2
        have hb'le : b' ≤ 2 ^ (2 * σ + 1) := hlen.2.1
        omega
      rw [hlist, List.filterMap_map]
      unfold realsList
      have hfm' : ∀ (R : List (Fin b')),
          R.filterMap (fun n => (L[n.1]'(by rw [hlen.2.2]; omega)).map (fun i => (inBlk i).2)) =
          (R.filter (fun n => (outTrunc n).1)).map (fun n => (outTrunc n).2) := by
        intro R; induction R with
        | nil => simp
        | cons n t ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          cases ha : L[n.1]'(by rw [hlen.2.2]; omega) with
          | none =>
            have htf : (outTrunc n).1 = false := by simpa [outTrunc] using (hout_none ⟨n.1, by omega⟩ ha).1
            simp [htf, ih]
          | some i =>
            have hs := hout_some ⟨n.1, by omega⟩ i ha
            have htt : (outTrunc n).1 = true := by dsimp only [outTrunc]; rw [hs.2.1, hs.2.2]
            have htr : (outTrunc n).2 = (inBlk i).2 := by dsimp only [outTrunc]; rw [hs.2.1]
            simp [htt, htr, ih]
      exact (hfm' (List.finRange b')).symm
    rw [htrunc_eq]
    have htake : L.take b' = blkMainEntries p σ β u inBlk ++
        List.replicate (b' - (blkMainEntries p σ β u inBlk).length) none := by
      refine List.ext_getElem ?_ fun m hm1 hm2 => ?_
      · simp only [List.length_take, List.length_append, List.length_replicate]
        have hLlen : L.length = 2 ^ (2 * σ + 1) := hlen.2.2
        have hb'le : b' ≤ 2 ^ (2 * σ + 1) := hlen.2.1
        have hmle : (blkMainEntries p σ β u inBlk).length ≤ b' := hlen.1
        omega
      · rw [List.getElem_take]
        by_cases hlt : m < (blkMainEntries p σ β u inBlk).length
        · rw [blkAllEntries_get_lt p σ β u inBlk m _ hlt, List.getElem_append_left hlt]
        · rw [blkAllEntries_get_ge p σ β u inBlk m _ (by omega),
            List.getElem_append_right (by omega), List.getElem_replicate]
    rw [htake, List.filterMap_append, List.filterMap_replicate]
    simp only [Option.map_none, List.append_nil, blkMainEntries, List.filterMap_flatMap]
    unfold bucketSort realsList
    refine List.flatMap_congr fun d _ => ?_
    simp only [blkDigEntries, List.filterMap_append, List.filterMap_map, List.filterMap_replicate,
      Option.map_none, List.append_nil, Function.comp_def, Option.map_some]
    have hfm_some : ∀ (R : List (Fin (2 ^ (2 * σ)))),
        R.filterMap (fun x => some (inBlk x).2) = R.map (fun x => (inBlk x).2) := by
      intro R; induction R with
      | nil => rfl
      | cons a tl ih => simp [ih]
    rw [hfm_some, List.filter_map, List.filter_filter]
    congr 1; dsimp only [blkRealIdxs]
    refine List.filter_congr fun a _ => Bool.and_comm _ _

/-- Characterization of real slot positions and digits in ANY valid `(out, g)` of `BlockRadixValid`. -/
private lemma blockRadix_pack_char (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (out : Fin (2 ^ (2 * σ + 1)) → Slot u)
    (g : Fin (2 ^ (2 * σ + 1)) → Fin (2 ^ (2 * σ + 1)))
    (hv : BlockRadixValid p σ β u inBlk out g) :
    let ρ (d : ℕ) := (Finset.univ.filter fun i : Fin (2 ^ (2 * σ + 1)) =>
      (blkExtIn inBlk i).1 = true ∧ recDigitNat p σ u (blkExtIn inBlk i).2 = d).card
    let k (d : ℕ) := (ρ d + β - 1) / β
    let ps (d : ℕ) := ∑ d' ∈ Finset.range d, k d'
    ∀ n : Fin (2 ^ (2 * σ + 1)),
      ((out n).1 = true ↔ ∃ d < 2 ^ σ, ps d * β ≤ n.1 ∧ n.1 < ps d * β + ρ d) ∧
      (∀ d < 2 ^ σ, ps d * β ≤ n.1 → n.1 < ps d * β + ρ d → recDigitNat p σ u (out n).2 = d) := by
  let B₀ := 2 ^ (2 * σ)
  let B₂ := 2 ^ (2 * σ + 1)
  let P := B₀ / β + 2 ^ σ
  let b' := B₀ + 2 ^ σ * β
  have hb'_le : b' ≤ B₂ := (blkAllEntries_length p σ β u hβ hβ_dvd hβ_le inBlk).2.1
  have hPb : P * β = b' := by dsimp only [P, b']; rw [Nat.add_mul, Nat.div_mul_cancel hβ_dvd]
  obtain ⟨hgbij, hout_g, hR0, hR1, _, hR3, hR4, hR5⟩ := hv
  let eg : Fin B₂ ≃ Fin B₂ := Equiv.ofBijective g hgbij
  let ρ (d : ℕ) := (Finset.univ.filter fun i : Fin B₂ =>
    (blkExtIn inBlk i).1 = true ∧ recDigitNat p σ u (blkExtIn inBlk i).2 = d).card
  let k (d : ℕ) := (ρ d + β - 1) / β
  let ps (d : ℕ) := ∑ d' ∈ Finset.range d, k d'
  have hq_ltB : ∀ (q : Fin P) (j : ℕ), j < β → q.1 * β + j < B₂ := fun q j hj => by
    have := mul_add_lt_mul_of_lt q.2 hj; omega
  have hpack_prefix : ∀ (q : Fin P) (j₁ j₂ : ℕ), j₁ ≤ j₂ → j₂ < β →
      ∀ (h1' : q.1 * β + j₁ < B₂) (h2' : q.1 * β + j₂ < B₂),
      (out ⟨q.1 * β + j₂, h2'⟩).1 = true →
      (out ⟨q.1 * β + j₁, h1'⟩).1 = true ∧
      recDigitNat p σ u (out ⟨q.1 * β + j₁, h1'⟩).2 =
        recDigitNat p σ u (out ⟨q.1 * β + j₂, h2'⟩).2 := by
    intro q j₁ j₂ hle hj2
    induction j₂, hle using Nat.le_induction with
    | base => intro _ _ ht; exact ⟨ht, rfl⟩
    | succ m hm ih =>
      intro h1' h2' ht
      have hm' : q.1 * β + m < B₂ := by omega
      have hstep := hR3 q m hj2 hm' h2' ht
      have hprev := ih (by omega) h1' hm' hstep.1
      exact ⟨hprev.1, hprev.2.trans hstep.2⟩
  let c (q : Fin P) : ℕ :=
    (Finset.univ.filter fun j : Fin β => (out ⟨q.1 * β + j.1, hq_ltB q j.1 j.2⟩).1 = true).card
  have hc_iff : ∀ (q : Fin P) (j : Fin β),
      (out ⟨q.1 * β + j.1, hq_ltB q j.1 j.2⟩).1 = true ↔ j.1 < c q := by
    intro q j
    have hdn : ∀ a b : Fin β, a.1 ≤ b.1 →
        b ∈ Finset.univ.filter (fun x : Fin β => (out ⟨q.1 * β + x.1, hq_ltB q x.1 x.2⟩).1 = true) →
        a ∈ Finset.univ.filter (fun x : Fin β => (out ⟨q.1 * β + x.1, hq_ltB q x.1 x.2⟩).1 = true) := by
      intro a b hab hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (hpack_prefix q a.1 b.1 hab b.2 _ _ hb).1
    simpa [c] using finset_downward_card_iff _ hdn j
  have hc_iff_zero : ∀ q : Fin P,
      (out ⟨q.1 * β, hq_ltB q 0 (by omega)⟩).1 = true ↔ 0 < c q := by
    intro q
    have h := hc_iff q ⟨0, by omega⟩
    have hEq : (⟨q.1 * β + (⟨0, by omega⟩ : Fin β).1, hq_ltB q 0 (by omega)⟩ : Fin B₂) =
        ⟨q.1 * β, hq_ltB q 0 (by omega)⟩ := Fin.ext (by simp)
    simpa [hEq] using h
  have hc_le : ∀ q : Fin P, c q ≤ β := fun q => by
    calc c q ≤ (Finset.univ : Finset (Fin β)).card := Finset.card_le_univ _
      _ = β := by simp
  have hnonempty_mono : ∀ q₁ q₂ : Fin P, q₁.1 ≤ q₂.1 → 0 < c q₂ → 0 < c q₁ := by
    intro q₁ q₂ hle h2pos
    have h2t := (hc_iff_zero q₂).mpr h2pos
    by_contra h1z
    have h1f : (out ⟨q₁.1 * β, hq_ltB q₁ 0 (by omega)⟩).1 = false :=
      Bool.eq_false_iff.mpr fun ht => h1z ((hc_iff_zero q₁).mp ht)
    have hfalse : ∀ m, q₁.1 ≤ m → ∀ (hm : m < P),
        (out ⟨m * β, hq_ltB ⟨m, hm⟩ 0 (by omega)⟩).1 = false := by
      intro m hle'
      induction m, hle' using Nat.le_induction with
      | base => intro _; exact h1f
      | succ r hr ih =>
        intro hrP
        exact hR4 r hrP (hq_ltB ⟨r, by omega⟩ 0 (by omega)) (hq_ltB ⟨r + 1, hrP⟩ 0 (by omega))
          (ih (by omega))
    have := hfalse q₂.1 hle q₂.2
    rw [h2t] at this; exact Bool.noConfusion this
  let dig (q : Fin P) : ℕ := recDigitNat p σ u (out ⟨q.1 * β, hq_ltB q 0 (by omega)⟩).2
  have hdig_mono : ∀ q₁ q₂ : Fin P, q₁.1 ≤ q₂.1 → 0 < c q₁ → 0 < c q₂ → dig q₁ ≤ dig q₂ := by
    intro q₁ q₂ hle h1p h2p
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : q₁ = q₂ := Fin.ext heq; subst this; exact le_rfl
    · have h1t := (hc_iff_zero q₁).mpr h1p
      have h2t := (hc_iff_zero q₂).mpr h2p
      have hltB : (⟨q₁.1 * β, hq_ltB q₁ 0 (by omega)⟩ : Fin B₂) <
          ⟨q₂.1 * β, hq_ltB q₂ 0 (by omega)⟩ :=
        Nat.mul_lt_mul_of_pos_right hlt (by omega)
      dsimp only [dig]
      rcases hR1 _ _ hltB h1t h2t with h | ⟨h, _⟩ <;> omega
  have hρ_out : ∀ d < 2 ^ σ,
      (∑ q ∈ Finset.univ.filter (fun q : Fin P => 0 < c q ∧ dig q = d), c q) = ρ d := by
    intro d _
    have hcard_out : ρ d =
        (Finset.univ.filter fun n : Fin B₂ =>
          (out n).1 = true ∧ recDigitNat p σ u (out n).2 = d).card := by
      refine Finset.card_bij (fun i _ => eg.symm i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hout_g]
        have hge : g (eg.symm i) = i := eg.apply_symm_apply i
        rw [hge]; exact hi
      · intro _ _ _ _ h; exact eg.symm.injective h
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
        refine ⟨g n, ?_, by simp [eg]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hout_g]; exact hn
    rw [hcard_out]
    have hcard_packs :
        (Finset.univ.filter fun n : Fin B₂ =>
          (out n).1 = true ∧ recDigitNat p σ u (out n).2 = d).card =
        ∑ q : Fin P,
          (Finset.univ.filter fun j : Fin β =>
            (out ⟨q.1 * β + j.1, hq_ltB q j.1 j.2⟩).1 = true ∧
            recDigitNat p σ u (out ⟨q.1 * β + j.1, hq_ltB q j.1 j.2⟩).2 = d).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun n hn =>
          let hltb' : n.1 < b' := by
            by_contra hge
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
            rw [hR0 n (by omega)] at hn; exact Bool.noConfusion hn.1
          ⟨⟨n.1 / β, Nat.div_lt_of_lt_mul (by rw [mul_comm, hPb]; exact hltb')⟩,
           ⟨n.1 % β, Nat.mod_lt _ (by omega)⟩⟩) ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hn ⊢
        have hdiv : n.1 / β * β + n.1 % β = n.1 := by rw [mul_comm]; exact Nat.div_add_mod n.1 β
        have hEq : (⟨n.1 / β * β + n.1 % β, by omega⟩ : Fin B₂) = n := Fin.ext hdiv
        simpa [hEq] using hn
      · intro n₁ _ n₂ _ h
        have hq : n₁.1 / β = n₂.1 / β := congrArg (fun x => x.1.1) h
        have hr : n₁.1 % β = n₂.1 % β := congrArg (fun x => x.2.1) h
        have h1' := Nat.div_add_mod n₁.1 β; have h2' := Nat.div_add_mod n₂.1 β
        rw [hq, hr] at h1'; exact Fin.ext (by omega)
      · intro qj hqj
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hqj
        refine ⟨⟨qj.1.1 * β + qj.2.1, hq_ltB qj.1 qj.2.1 qj.2.2⟩, by simp [hqj], ?_⟩
        refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
        · dsimp only; rw [mul_comm qj.1.1 β, Nat.mul_add_div (by omega), Nat.div_eq_of_lt qj.2.2, add_zero]
        · dsimp only; rw [mul_comm qj.1.1 β, Nat.mul_add_mod, Nat.mod_eq_of_lt qj.2.2]
    rw [hcard_packs, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin P => 0 < c q ∧ dig q = d)]
    have hzero : ∑ q ∈ Finset.univ.filter (fun q : Fin P => ¬ (0 < c q ∧ dig q = d)),
        (Finset.univ.filter fun j : Fin β =>
          (out ⟨q.1 * β + j.1, hq_ltB q j.1 j.2⟩).1 = true ∧
          recDigitNat p σ u (out ⟨q.1 * β + j.1, hq_ltB q j.1 j.2⟩).2 = d).card = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hjt, hjd⟩
      have hcpos : 0 < c q := by have := (hc_iff q j).mp hjt; omega
      have h0 := (hpack_prefix q 0 j.1 (Nat.zero_le _) j.2 (hq_ltB q 0 (by omega))
        (hq_ltB q j.1 j.2) hjt).2
      have h0eq : (⟨q.1 * β + 0, hq_ltB q 0 (by omega)⟩ : Fin B₂) = ⟨q.1 * β, hq_ltB q 0 (by omega)⟩ :=
        Fin.ext (by simp)
      rw [h0eq] at h0
      exact hq ⟨hcpos, by dsimp only [dig]; rw [h0, hjd]⟩
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    dsimp only [c]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hjt => ⟨hjt, ?_⟩, And.left⟩
    have h0 := (hpack_prefix q 0 j.1 (Nat.zero_le _) j.2 (hq_ltB q 0 (by omega))
      (hq_ltB q j.1 j.2) hjt).2
    have h0eq : (⟨q.1 * β + 0, hq_ltB q 0 (by omega)⟩ : Fin B₂) = ⟨q.1 * β, hq_ltB q 0 (by omega)⟩ :=
      Fin.ext (by simp)
    rw [h0eq] at h0
    exact h0.symm.trans hq.2
  have hpack_count : ∀ d < 2 ^ σ,
      let Q := Finset.univ.filter (fun q : Fin P => 0 < c q ∧ dig q = d)
      Q.card = k d ∧ (∀ q ∈ Q, (∃ q' ∈ Q, q.1 < q'.1) → c q = β) := by
    intro d hd
    let Q := Finset.univ.filter (fun q : Fin P => 0 < c q ∧ dig q = d)
    have hfull : ∀ q ∈ Q, (∃ q' ∈ Q, q.1 < q'.1) → c q = β := by
      intro q hq ⟨q', hq', hlt⟩
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
      let q1 : Fin P := ⟨q.1 + 1, by omega⟩
      have hq1_val : q1.1 = q.1 + 1 := rfl
      have hq1_pos : 0 < c q1 := hnonempty_mono q1 q' (by rw [hq1_val]; omega) hq'.1
      have hq1_dig : dig q1 = d := by
        have h1' := hdig_mono q q1 (by rw [hq1_val]; omega) hq.1 hq1_pos
        have h2' := hdig_mono q1 q' (by rw [hq1_val]; omega) hq1_pos hq'.1
        omega
      by_contra hne
      have hlt_β : c q < β := lt_of_le_of_ne (hc_le q) hne
      have h1t := (hc_iff_zero q).mpr hq.1
      have hlf : (out ⟨q.1 * β + (β - 1), hq_ltB q (β - 1) (by omega)⟩).1 = false :=
        Bool.eq_false_iff.mpr fun ht => by
          have := (hc_iff q ⟨β - 1, by omega⟩).mp ht
          dsimp only at this; omega
      have h2t := (hc_iff_zero q1).mpr hq1_pos
      have hq1_ltP : q.1 + 1 < 2 ^ (2 * σ) / β + 2 ^ σ := by
        change q.1 + 1 < P; omega
      have hstrict := hR5 q.1 hq1_ltP (hq_ltB q 0 (by omega))
        (hq_ltB q (β - 1) (by omega)) (hq_ltB q1 0 (by omega)) h1t hlf h2t
      have : dig q < dig q1 := hstrict
      omega
    refine ⟨?_, hfull⟩
    change Q.card = k d
    by_cases hQ0 : Q.card = 0
    · have hρ0 : ρ d = 0 := by
        rw [← hρ_out d hd]; have : Q = ∅ := Finset.card_eq_zero.mp hQ0; simpa [Q] using congrArg (Finset.sum · c) this
      have hk0 : k d = 0 := by dsimp only [k]; rw [hρ0]; exact Nat.div_eq_of_lt (by omega)
      omega
    · have hQne : Q.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hQ0)
      let qMax := Q.max' hQne
      have hqMax_mem : qMax ∈ Q := Finset.max'_mem Q hQne
      have hqMax_pos : 1 ≤ c qMax := by have := (Finset.mem_filter.mp hqMax_mem).2.1; omega
      have hqMax_le : c qMax ≤ β := hc_le qMax
      have hsum_eq : ρ d = (Q.card - 1) * β + c qMax := by
        rw [← hρ_out d hd]; change (∑ q ∈ Q, c q) = _
        rw [← Finset.add_sum_erase Q c hqMax_mem, add_comm]; congr 1
        have hall : ∀ q ∈ Q.erase qMax, c q = β := fun q hq =>
          hfull q (Finset.mem_of_mem_erase hq) ⟨qMax, hqMax_mem,
            lt_of_le_of_ne (Finset.le_max' Q q (Finset.mem_of_mem_erase hq))
              (fun h => Finset.ne_of_mem_erase hq (Fin.ext h))⟩
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem hqMax_mem, smul_eq_mul]
      dsimp only [k]; rw [hsum_eq]
      have hnum : (Q.card - 1) * β + c qMax + β - 1 = β * (Q.card - 1) + (c qMax + β - 1) := by
        rw [mul_comm (Q.card - 1) β]; omega
      rw [hnum, Nat.mul_add_div (by omega)]
      have hrem : (c qMax + β - 1) / β = 1 := le_antisymm
        (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
        ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
      omega
  have hQ_eq : ∀ d < 2 ^ σ, ∀ q : Fin P,
      (0 < c q ∧ dig q = d) ↔ (ps d ≤ q.1 ∧ q.1 < ps d + k d) := by
    intro d hd q
    have hbelow_card :
        (Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' < d)).card = ps d := by
      dsimp only [ps]
      have hbi : Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' < d) =
          (Finset.range d).biUnion (fun d' => Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' = d')) := by
        ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨fun ⟨h1', h2'⟩ => ⟨dig q', h2', h1', rfl⟩, fun ⟨_, hd', h1', h2'⟩ => ⟨h1', by omega⟩⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun d' hd' => (hpack_count d' (by rw [Finset.mem_range] at hd'; omega)).1
      · intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro q' h1' h2'
        simp only [Finset.mem_filter] at h1' h2'; exact hne (h1'.2.2.symm.trans h2'.2.2)
    have hle_card :
        (Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' ≤ d)).card = ps d + k d := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' < d))
          (Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' = d)) := by
        rw [Finset.disjoint_left]; intro q' h1' h2'; simp only [Finset.mem_filter] at h1' h2'; omega
      have hunion : Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' ≤ d) =
          Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' < d) ∪
          Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' = d) := by
        ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, hbelow_card, (hpack_count d hd).1]
    have h1' := finset_downward_card_iff (Finset.univ.filter fun q' : Fin P => 0 < c q' ∧ dig q' < d)
      (fun a b hab hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have ha := hnonempty_mono a b hab hb.1
        exact ⟨ha, lt_of_le_of_lt (hdig_mono a b hab ha hb.1) hb.2⟩) q
    have h2' := finset_downward_card_iff (Finset.univ.filter fun q' : Fin P => 0 < c q' ∧ dig q' ≤ d)
      (fun a b hab hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have ha := hnonempty_mono a b hab hb.1
        exact ⟨ha, le_trans (hdig_mono a b hab ha hb.1) hb.2⟩) q
    rw [hbelow_card] at h1'; rw [hle_card] at h2'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
    omega
  have hpsP : ps (2 ^ σ) ≤ P := by
    have hbi : Finset.univ.filter (fun q' : Fin P => 0 < c q') =
        (Finset.range (2 ^ σ)).biUnion (fun d' => Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' = d')) := by
      ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun h1' => ⟨dig q', recDigitNat_lt _ _ _ _, h1', rfl⟩, fun ⟨_, _, h1', _⟩ => h1'⟩
    have hce : ps (2 ^ σ) = (Finset.univ.filter (fun q' : Fin P => 0 < c q')).card := by
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun d' hd' => ((hpack_count d' (Finset.mem_range.mp hd')).1).symm
      · intro d₁ _ d₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro q' h1' h2'
        simp only [Finset.mem_filter] at h1' h2'; exact hne (h1'.2.2.symm.trans h2'.2.2)
    rw [hce]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hc_exact : ∀ d < 2 ^ σ, ∀ q : Fin P,
      ps d ≤ q.1 → q.1 < ps d + k d →
      c q = if q.1 + 1 < ps d + k d then β else ρ d - (k d - 1) * β := by
    intro d hd q hq1 hq2
    let Q := Finset.univ.filter (fun q' : Fin P => 0 < c q' ∧ dig q' = d)
    have hq_mem : q ∈ Q := by simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hQ_eq d hd q).mpr ⟨hq1, hq2⟩
    split_ifs with hlt
    · have hps_le : ps d + k d ≤ ps (2 ^ σ) := by
        have : ps (d + 1) ≤ ps (2 ^ σ) := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        simpa [ps, Finset.sum_range_succ] using this
      have hq'_mem : (⟨q.1 + 1, by omega⟩ : Fin P) ∈ Q := by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hQ_eq d hd ⟨q.1 + 1, by omega⟩).mpr ⟨show ps d ≤ q.1 + 1 by omega, hlt⟩
      exact (hpack_count d hd).2 q hq_mem ⟨⟨q.1 + 1, by omega⟩, hq'_mem, by simp⟩
    · have hsum := hρ_out d hd
      change (∑ q' ∈ Q, c q') = ρ d at hsum
      rw [← Finset.add_sum_erase Q c hq_mem] at hsum
      have hall : ∀ q' ∈ Q.erase q, c q' = β := fun q' hq' => by
        have hmem := Finset.mem_of_mem_erase hq'
        have hbd := (hQ_eq d hd q').mp (by simpa [Q] using hmem)
        have hne : q'.1 ≠ q.1 := fun h => Finset.ne_of_mem_erase hq' (Fin.ext h)
        exact (hpack_count d hd).2 q' hmem ⟨q, hq_mem, by omega⟩
      rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem hq_mem,
        (hpack_count d hd).1, smul_eq_mul] at hsum
      omega
  have hρ_le_kβ : ∀ d, ρ d ≤ k d * β := fun d => by
    dsimp only [k]
    by_cases h0 : ρ d = 0
    · simp [h0]
    · have hmod := Nat.mod_lt (ρ d + β - 1) (show 0 < β by omega)
      have hdiv := Nat.div_add_mod (ρ d + β - 1) β; rw [mul_comm] at hdiv; omega
  have hrange_real : ∀ (n : Fin B₂) (d : ℕ), d < 2 ^ σ →
      ps d * β ≤ n.1 → n.1 < ps d * β + ρ d →
      (out n).1 = true ∧ recDigitNat p σ u (out n).2 = d := by
    intro n d hd hlo hhi
    have hps_le : ps d + k d ≤ ps (2 ^ σ) := by
      have : ps (d + 1) ≤ ps (2 ^ σ) := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      simpa [ps, Finset.sum_range_succ] using this
    have hlt_b' : n.1 < b' := by
      have h1' : n.1 < (ps d + k d) * β := by rw [Nat.add_mul]; have := hρ_le_kβ d; omega
      have h3' : (ps d + k d) * β ≤ P * β := Nat.mul_le_mul_right β (le_trans hps_le hpsP)
      omega
    let q : Fin P := ⟨n.1 / β, Nat.div_lt_of_lt_mul (by rw [mul_comm, hPb]; exact hlt_b')⟩
    let j : Fin β := ⟨n.1 % β, Nat.mod_lt _ (by omega)⟩
    have hdiv : q.1 * β + j.1 = n.1 := by rw [mul_comm]; exact Nat.div_add_mod n.1 β
    have hEq : (⟨q.1 * β + j.1, hq_ltB q j.1 j.2⟩ : Fin B₂) = n := Fin.ext hdiv
    have hq1 : ps d ≤ q.1 := by
      by_contra hlt
      have h1' := mul_add_lt_mul_of_lt (show q.1 < ps d by omega) j.2
      omega
    have hq2 : q.1 < ps d + k d := by
      have h1' : q.1 * β < (ps d + k d) * β := by rw [Nat.add_mul]; have := hρ_le_kβ d; omega
      exact Nat.lt_of_mul_lt_mul_right h1'
    have hcex := hc_exact d hd q hq1 hq2
    have hj_lt : j.1 < c q := by
      rw [hcex]; split_ifs with hlt
      · exact j.2
      · have hqlast : q.1 - ps d = k d - 1 := by omega
        have hadd : ps d * β + (k d - 1) * β = q.1 * β := by
          rw [← hqlast, ← Nat.add_mul, Nat.add_sub_cancel' hq1]
        omega
    have hnt : (out n).1 = true := by rw [← hEq]; exact (hc_iff q j).mpr hj_lt
    have hqd := ((hQ_eq d hd q).mpr ⟨hq1, hq2⟩).2
    have hdig : recDigitNat p σ u (out n).2 = d := by
      rw [← hEq]
      have hpref := (hpack_prefix q 0 j.1 (Nat.zero_le _) j.2 (hq_ltB q 0 (by omega))
        (hq_ltB q j.1 j.2) (by rwa [hEq])).2
      have h0eq : (⟨q.1 * β + 0, hq_ltB q 0 (by omega)⟩ : Fin B₂) = ⟨q.1 * β, hq_ltB q 0 (by omega)⟩ :=
        Fin.ext (by simp)
      rw [h0eq] at hpref
      exact hpref.symm.trans hqd
    exact ⟨hnt, hdig⟩
  change ∀ n : Fin B₂,
    ((out n).1 = true ↔ ∃ d < 2 ^ σ, ps d * β ≤ n.1 ∧ n.1 < ps d * β + ρ d) ∧
    (∀ d < 2 ^ σ, ps d * β ≤ n.1 → n.1 < ps d * β + ρ d → recDigitNat p σ u (out n).2 = d)
  intro n
  refine ⟨⟨?_, fun ⟨d, hd, hlo, hhi⟩ => (hrange_real n d hd hlo hhi).1⟩,
    fun d hd hlo hhi => (hrange_real n d hd hlo hhi).2⟩
  intro hnt
  have hltb' : n.1 < b' := by
    by_contra hge; rw [hR0 n (by omega)] at hnt; exact Bool.noConfusion hnt
  let q : Fin P := ⟨n.1 / β, Nat.div_lt_of_lt_mul (mul_comm P β ▸ (hPb.symm ▸ hltb'))⟩
  let j : Fin β := ⟨n.1 % β, Nat.mod_lt _ (by omega)⟩
  have hdiv : q.1 * β + j.1 = n.1 := by rw [mul_comm]; exact Nat.div_add_mod n.1 β
  have hEq : (⟨q.1 * β + j.1, hq_ltB q j.1 j.2⟩ : Fin B₂) = n := Fin.ext hdiv
  have hjc : j.1 < c q := (hc_iff q j).mp (by rwa [hEq])
  let d := dig q
  have hd : d < 2 ^ σ := recDigitNat_lt p σ u _
  have hqbd := (hQ_eq d hd q).mp ⟨by omega, rfl⟩
  have hcex := hc_exact d hd q hqbd.1 hqbd.2
  have hpred : (k d - 1) * β < ρ d := by
    have hkd_pos : 0 < k d := by omega
    have hdiv' : k d * β ≤ ρ d + β - 1 := by dsimp only [k]; rw [mul_comm]; exact Nat.mul_div_le _ _
    have h1'' : (k d - 1) * β + β = k d * β := by
      have : k d - 1 + 1 = k d := by omega
      calc (k d - 1) * β + β = (k d - 1 + 1) * β := by ring
        _ = k d * β := by rw [this]
    omega
  refine ⟨d, hd, le_trans (Nat.mul_le_mul_right β hqbd.1) (by omega), ?_⟩
  split_ifs at hcex with hlt
  · have hmul : (q.1 - ps d) * β + j.1 < (k d - 1) * β :=
      mul_add_lt_mul_of_lt (by omega) j.2
    have hadd : ps d * β + (q.1 - ps d) * β = q.1 * β := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hqbd.1]
    omega
  · have hq_last : q.1 - ps d = k d - 1 := by omega
    have hadd : ps d * β + (k d - 1) * β = q.1 * β := by
      rw [← hq_last, ← Nat.add_mul, Nat.add_sub_cancel' hqbd.1]
    omega

/-- Uniqueness of `(out, g)` satisfying `BlockRadixValid p σ β u inBlk out g`. -/
private lemma blockRadix_unique (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u)
    (out₁ out₂ : Fin (2 ^ (2 * σ + 1)) → Slot u)
    (g₁ g₂ : Fin (2 ^ (2 * σ + 1)) → Fin (2 ^ (2 * σ + 1)))
    (h1 : BlockRadixValid p σ β u inBlk out₁ g₁)
    (h2 : BlockRadixValid p σ β u inBlk out₂ g₂) :
    out₁ = out₂ ∧ g₁ = g₂ := by
  let B₂ := 2 ^ (2 * σ + 1)
  have hc1 := blockRadix_pack_char p σ β u hβ hβ_dvd hβ_le inBlk out₁ g₁ h1
  have hc2 := blockRadix_pack_char p σ β u hβ hβ_dvd hβ_le inBlk out₂ g₂ h2
  have hreal_iff : ∀ n : Fin B₂, (out₁ n).1 = true ↔ (out₂ n).1 = true :=
    fun n => (hc1 n).1.trans (hc2 n).1.symm
  have hdig_eq : ∀ n : Fin B₂, (out₁ n).1 = true →
      recDigitNat p σ u (out₁ n).2 = recDigitNat p σ u (out₂ n).2 := by
    intro n hnt
    obtain ⟨d, hd, hlo, hhi⟩ := (hc1 n).1.mp hnt
    rw [(hc1 n).2 d hd hlo hhi, (hc2 n).2 d hd hlo hhi]
  have hsm_subtype : ∀ (S : Finset (Fin B₂)) (f₁ f₂ : Fin B₂ → Fin B₂),
      (∀ a ∈ S, ∀ b ∈ S, a < b → f₁ a < f₁ b) →
      (∀ a ∈ S, ∀ b ∈ S, a < b → f₂ a < f₂ b) →
      (∀ y : Fin B₂, (∃ a ∈ S, f₁ a = y) ↔ (∃ a ∈ S, f₂ a = y)) →
      ∀ a ∈ S, f₁ a = f₂ a := by
    intro S f₁ f₂ hsm1 hsm2 himg
    let e := S.orderIsoOfFin rfl
    let F₁ : Fin S.card → ℕ := fun i => (f₁ (e i).1).1
    let F₂ : Fin S.card → ℕ := fun i => (f₂ (e i).1).1
    have hF1 : StrictMono F₁ := fun i j hij => hsm1 _ (e i).2 _ (e j).2 (e.strictMono hij)
    have hF2 : StrictMono F₂ := fun i j hij => hsm2 _ (e i).2 _ (e j).2 (e.strictMono hij)
    have hrg : Set.range F₁ = Set.range F₂ := by
      ext z; simp only [Set.mem_range, F₁, F₂]
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨b, hbS, hfb⟩ := (himg (f₁ (e i).1)).mp ⟨(e i).1, (e i).2, rfl⟩
        exact ⟨e.symm ⟨b, hbS⟩, by simp [hfb]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨b, hbS, hfb⟩ := (himg (f₂ (e i).1)).mpr ⟨(e i).1, (e i).2, rfl⟩
        exact ⟨e.symm ⟨b, hbS⟩, by simp [hfb]⟩
    have heq := strictMono_fin_range_unique F₁ F₂ hF1 hF2 hrg
    intro a ha
    have h := congrFun heq (e.symm ⟨a, ha⟩)
    simp only [F₁, F₂, OrderIso.apply_symm_apply] at h
    exact Fin.ext h
  let eg1 : Fin B₂ ≃ Fin B₂ := Equiv.ofBijective g₁ h1.1
  let eg2 : Fin B₂ ≃ Fin B₂ := Equiv.ofBijective g₂ h2.1
  have hg_eq : g₁ = g₂ := by
    funext n
    by_cases hnt : (out₁ n).1 = true
    · let d := recDigitNat p σ u (out₁ n).2
      let S := Finset.univ.filter (fun m : Fin B₂ => (out₁ m).1 = true ∧ recDigitNat p σ u (out₁ m).2 = d)
      refine hsm_subtype S g₁ g₂ ?_ ?_ ?_ n (by simp [S, hnt, d])
      · intro a ha b hb hab
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases h1.2.2.2.1 a b hab ha.1 hb.1 with hlt | ⟨_, hglt⟩ <;> [omega; exact hglt]
      · intro a ha b hb hab
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha2 := (hreal_iff a).mp ha.1; have hb2 := (hreal_iff b).mp hb.1
        have hda := (hdig_eq a ha.1).symm.trans ha.2; have hdb := (hdig_eq b hb.1).symm.trans hb.2
        rcases h2.2.2.2.1 a b hab ha2 hb2 with hlt | ⟨_, hglt⟩ <;> [omega; exact hglt]
      · intro y; constructor
        · rintro ⟨a, haS, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS
          let b := eg2.symm (g₁ a)
          have hgb : g₂ b = g₁ a := eg2.apply_symm_apply _
          have hout_eq : out₂ b = out₁ a := by rw [h2.2.1, h1.2.1, hgb]
          have hb1 : (out₁ b).1 = true := (hreal_iff b).mpr (by rw [hout_eq]; exact haS.1)
          have hdb : recDigitNat p σ u (out₁ b).2 = d :=
            (hdig_eq b hb1).trans (by rw [hout_eq]; exact haS.2)
          exact ⟨b, by simp [S, hb1, hdb], hgb⟩
        · rintro ⟨a, haS, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS
          have ha2 := (hreal_iff a).mp haS.1; have hda2 := (hdig_eq a haS.1).symm.trans haS.2
          let b := eg1.symm (g₂ a)
          have hgb : g₁ b = g₂ a := eg1.apply_symm_apply _
          have hout_eq : out₁ b = out₂ a := by rw [h1.2.1, h2.2.1, hgb]
          exact ⟨b, by simp [S, hout_eq, ha2, hda2], hgb⟩
    · have hnf : (out₁ n).1 = false := Bool.eq_false_iff.mpr hnt
      let S := Finset.univ.filter (fun m : Fin B₂ => (out₁ m).1 = false)
      refine hsm_subtype S g₁ g₂ ?_ ?_ ?_ n (by simp [S, hnf])
      · intro a ha b hb hab
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact h1.2.2.2.2.1 a b hab ha hb
      · intro a ha b hb hab
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha2 : (out₂ a).1 = false := Bool.eq_false_iff.mpr fun ht => by
          have := (hreal_iff a).mpr ht; rw [ha] at this; exact Bool.noConfusion this
        have hb2 : (out₂ b).1 = false := Bool.eq_false_iff.mpr fun ht => by
          have := (hreal_iff b).mpr ht; rw [hb] at this; exact Bool.noConfusion this
        exact h2.2.2.2.2.1 a b hab ha2 hb2
      · intro y; constructor
        · rintro ⟨a, haS, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS
          let b := eg2.symm (g₁ a)
          have hgb : g₂ b = g₁ a := eg2.apply_symm_apply _
          have hout_eq : out₂ b = out₁ a := by rw [h2.2.1, h1.2.1, hgb]
          have hb1 : (out₁ b).1 = false := Bool.eq_false_iff.mpr fun ht => by
            have := (hreal_iff b).mp ht; rw [hout_eq, haS] at this; exact Bool.noConfusion this
          exact ⟨b, by simp [S, hb1], hgb⟩
        · rintro ⟨a, haS, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS
          have ha2 : (out₂ a).1 = false := Bool.eq_false_iff.mpr fun ht => by
            have := (hreal_iff a).mpr ht; rw [haS] at this; exact Bool.noConfusion this
          let b := eg1.symm (g₂ a)
          have hgb : g₁ b = g₂ a := eg1.apply_symm_apply _
          have hout_eq : out₁ b = out₂ a := by rw [h1.2.1, h2.2.1, hgb]
          exact ⟨b, by simp [S, hout_eq, ha2], hgb⟩
  exact ⟨funext fun n => by rw [h1.2.1, h2.2.1, hg_eq], hg_eq⟩

/-- Pack key for stable across-block sorting: `0 * 2^σ + digit` for non-empty packs,
    `1 * 2^σ + digit` for empty packs. -/
private def packSortKeyBits (p σ β u : ℕ) (hβ : 1 ≤ β) (pack : Fin β → Slot u) :
    Fin (σ + 1) → Bool :=
  fun b =>
    if hb : b.1 < σ then recDigit p σ u (pack ⟨0, by omega⟩).2 ⟨b.1, hb⟩
    else !(pack ⟨0, by omega⟩).1

private def packSortKey (p σ β u : ℕ) (hβ : 1 ≤ β) (pack : Fin β → Slot u) : ℕ :=
  bitsToNat (packSortKeyBits p σ β u hβ pack)

private lemma packSortKey_eq (p σ β u : ℕ) (hβ : 1 ≤ β) (pack : Fin β → Slot u) :
    packSortKey p σ β u hβ pack =
      recDigitNat p σ u (pack ⟨0, by omega⟩).2 +
      (if (pack ⟨0, by omega⟩).1 then 0 else 2 ^ σ) := by
  unfold packSortKey packSortKeyBits recDigitNat
  have h := bitsToNat_append_ite (recDigit p σ u (pack ⟨0, by omega⟩).2)
    (fun _ : Fin 1 => !(pack ⟨0, by omega⟩).1)
  have h1 : bitsToNat (fun _ : Fin 1 => !(pack ⟨0, by omega⟩).1) =
      if (pack ⟨0, by omega⟩).1 then 0 else 1 := by
    rw [bitsToNat_succ, bitsToNat_zero]
    cases (pack ⟨0, by omega⟩).1 <;> simp
  rw [h, h1]
  cases (pack ⟨0, by omega⟩).1 <;> simp

private lemma list_finRange_mul (M β : ℕ) :
    List.finRange (M * β) =
      (List.finRange M).flatMap (fun q =>
        (List.finRange β).map (fun j : Fin β =>
          (⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩ : Fin (M * β)))) := by
  induction M with
  | zero => simp
  | succ M' ih =>
    have hsplit : List.finRange ((M' + 1) * β) =
        (List.finRange (M' * β)).map (Fin.castLE (Nat.mul_le_mul_right β (Nat.le_succ M'))) ++
        (List.finRange β).map (fun j : Fin β =>
          (⟨M' * β + j.1, by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left j.2 _⟩ : Fin ((M' + 1) * β))) := by
      refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
      · simp; ring
      · by_cases hlt : k < M' * β
        · rw [List.getElem_append_left (by simp; exact hlt)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    have hfr_succ : List.finRange (M' + 1) =
        (List.finRange M').map Fin.castSucc ++ [Fin.last M'] := by
      refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
      · simp
      · by_cases hlt : k < M'
        · rw [List.getElem_append_left (by simp; exact hlt)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          have hk1' : k < M' + 1 := by simpa using hk1
          exact Fin.ext (by simp [Fin.last]; omega)
    rw [hsplit, hfr_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_map, ih,
      List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun q _ => ?_
    rw [List.map_map]; rfl

private lemma realsList_packs {M β u : ℕ} (tape : Fin (M * β) → Slot u) :
    realsList tape =
      (List.finRange M).flatMap (fun q =>
        realsList (fun j : Fin β => tape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩)) := by
  unfold realsList
  rw [list_finRange_mul, List.filter_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun q _ => ?_
  rw [List.filter_map, List.map_map]; rfl

private lemma packSort_reals {M p σ β u : ℕ} (hβ : 1 ≤ β)
    (inTape : Fin (M * β) → Slot u)
    (hwf : ∀ q : Fin M, PackWellFormed p σ β u hβ (fun j : Fin β =>
      inTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩))
    (π : Fin M ≃ Fin M)
    (hπ : ∀ i j : Fin M, i < j →
      let pack := fun q : Fin M => fun r : Fin β =>
        inTape ⟨q.1 * β + r.1, mul_add_lt_mul_of_lt q.2 r.2⟩
      packSortKey p σ β u hβ (pack (π i)) < packSortKey p σ β u hβ (pack (π j)) ∨
      (packSortKey p σ β u hβ (pack (π i)) = packSortKey p σ β u hβ (pack (π j)) ∧ π i < π j)) :
    let outTape : Fin (M * β) → Slot u := fun n =>
      let q : Fin M := ⟨n.1 / β, Nat.div_lt_of_lt_mul (mul_comm M β ▸ n.2)⟩
      let j : Fin β := ⟨n.1 % β, Nat.mod_lt _ (by omega)⟩
      inTape ⟨(π q).1 * β + j.1, mul_add_lt_mul_of_lt (π q).2 j.2⟩
    realsList outTape = bucketSort (2 ^ σ) (recDigitNat p σ u) (realsList inTape) := by
  let inPack (q : Fin M) (j : Fin β) : Slot u :=
    inTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩
  let outTape : Fin (M * β) → Slot u := fun n =>
    inPack (π ⟨n.1 / β, Nat.div_lt_of_lt_mul (mul_comm M β ▸ n.2)⟩)
      ⟨n.1 % β, Nat.mod_lt _ (by omega)⟩
  change realsList outTape = bucketSort (2 ^ σ) (recDigitNat p σ u) (realsList inTape)
  rw [realsList_packs outTape]
  have houtPack : ∀ q : Fin M,
      (fun j : Fin β => outTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩) = inPack (π q) := by
    intro q; funext j; dsimp only [outTape]
    have hdiv : (q.1 * β + j.1) / β = q.1 := by
      rw [mul_comm q.1 β, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (q.1 * β + j.1) % β = j.1 := by
      rw [mul_comm q.1 β, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    congr 1
    · congr 1; exact Fin.ext hdiv
    · exact Fin.ext hmod
  simp_rw [houtPack]
  rw [← List.flatMap_map (f := π) (g := fun q => realsList (inPack q))]
  rw [stableSort_perm_eq_bucketSort (D := 2 ^ (σ + 1))
    (fun q => packSortKey p σ β u hβ (inPack q)) (fun q => bitsToNat_lt _) π hπ]
  unfold bucketSort
  rw [List.flatMap_assoc]
  have h2s : 2 ^ (σ + 1) = 2 ^ σ + 2 ^ σ := by rw [pow_succ', two_mul]
  rw [h2s, List.range_add, List.flatMap_append]
  have hupper_nil :
      ((List.range (2 ^ σ)).map (2 ^ σ + ·)).flatMap
        (fun d => ((List.finRange M).filter (fun q => decide (packSortKey p σ β u hβ (inPack q) = d))).flatMap
          (fun q => realsList (inPack q))) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro d hd; rw [List.mem_map] at hd; obtain ⟨k', _, rfl⟩ := hd
    rw [List.flatMap_eq_nil_iff]
    intro q hq; rw [List.mem_filter] at hq; simp only [decide_eq_true_eq] at hq
    have hk := packSortKey_eq p σ β u hβ (inPack q); rw [hq.2] at hk
    have hlt := recDigitNat_lt p σ u (inPack q ⟨0, by omega⟩).2
    have h0f : (inPack q ⟨0, by omega⟩).1 = false := by
      cases h : (inPack q ⟨0, by omega⟩).1
      · rfl
      · rw [h] at hk; simp at hk; omega
    rcases hwf q with hall_f | ⟨h0t, _⟩
    · unfold realsList; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro j _; simp only [Bool.not_eq_true]; exact hall_f j
    · rw [h0f] at h0t; exact Bool.noConfusion h0t
  rw [hupper_nil, List.append_nil]
  refine List.flatMap_congr fun d hd => ?_
  rw [List.mem_range] at hd
  rw [realsList_packs inTape, List.filter_flatMap]
  have hpack_fil : ∀ q : Fin M,
      (realsList (inPack q)).filter (fun r => decide (recDigitNat p σ u r = d)) =
      if packSortKey p σ β u hβ (inPack q) = d then realsList (inPack q) else [] := by
    intro q
    have hk := packSortKey_eq p σ β u hβ (inPack q)
    rcases hwf q with hall_f | ⟨h0t, hall_dig⟩
    · have hnil : realsList (inPack q) = [] := by
        unfold realsList; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro j _; simp only [Bool.not_eq_true]; exact hall_f j
      rw [hnil]; split_ifs <;> rfl
    · rw [h0t] at hk; simp only [↓reduceIte, add_zero] at hk
      split_ifs with heq
      · refine List.filter_eq_self.mpr fun r hr => ?_
        unfold realsList at hr; rw [List.mem_map] at hr; obtain ⟨j, hj, rfl⟩ := hr
        rw [List.mem_filter] at hj; simp only [decide_eq_true_eq]
        rw [hall_dig j hj.2, ← hk, heq]
      · rw [List.filter_eq_nil_iff]
        intro r hr; unfold realsList at hr; rw [List.mem_map] at hr; obtain ⟨j, hj, rfl⟩ := hr
        rw [List.mem_filter] at hj; simp only [decide_eq_true_eq]
        rw [hall_dig j hj.2, ← hk]; exact heq
  refine Eq.trans ?_ (List.flatMap_congr fun q _ => (hpack_fil q).symm)
  generalize List.finRange M = R
  induction R with
  | nil => simp
  | cons q qs ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    by_cases hq : packSortKey p σ β u hβ (inPack q) = d <;> simp [hq, ih]

private lemma multiPass_bucketSort (σ u : ℕ) (L : List (Fin u → Bool)) :
    ∀ p : ℕ,
      Nat.rec L (fun r acc => bucketSort (2 ^ σ) (recDigitNat r σ u) acc) p =
        bucketSort (2 ^ (p * σ)) (lowBitsNat (p * σ) u) L := by
  intro p
  induction p with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    exact (bucketSort_one (lowBitsNat 0 u) L (fun r _ => lowBitsNat_zero u r)).symm
  | succ p ih =>
    change bucketSort (2 ^ σ) (recDigitNat p σ u)
      (Nat.rec L (fun r acc => bucketSort (2 ^ σ) (recDigitNat r σ u) acc) p) = _
    rw [ih]
    rw [bucketSort_radix_step (2 ^ (p * σ)) (2 ^ σ)
      (lowBitsNat (p * σ) u) (recDigitNat p σ u) L (fun r _ => lowBitsNat_lt _ _ _)]
    have hpow : 2 ^ (p * σ) * 2 ^ σ = 2 ^ ((p + 1) * σ) := by
      rw [← pow_add, show p * σ + σ = (p + 1) * σ by ring]
    rw [hpow]; congr 1; funext r
    exact (lowBitsNat_add_mul p σ u r).symm

/-- Helper for `finalScan_iff_tagFun`: exact sorted list when `tagBits` gives a bijection `π`. -/
private lemma finalScan_reals_exact {h v n_p σ : ℕ} (hnp : h + 1 ≤ n_p * σ)
    (tagBits : Fin (2 ^ h) → Fin h → Bool) (xPay yPay : Fin (2 ^ h) → Fin v → Bool)
    (π : Fin (2 ^ h) ≃ Fin (2 ^ h)) (htag : ∀ i : Fin (2 ^ h), bitsToNat (tagBits i) = (π i).1) :
    let u := n_p * σ + v
    let recIn (i : Fin (2 ^ h)) : Fin u → Bool := fun b =>
      if h0 : b.1 = 0 then false
      else if h1 : b.1 < h + 1 then tagBits i ⟨b.1 - 1, by omega⟩
      else if h2 : b.1 < n_p * σ then false
      else xPay i ⟨b.1 - n_p * σ, by omega⟩
    let recOut (j : Fin (2 ^ h)) : Fin u → Bool := fun b =>
      if h0 : b.1 = 0 then true
      else if h1 : b.1 < h + 1 then natToBits h j.1 ⟨b.1 - 1, by omega⟩
      else if h2 : b.1 < n_p * σ then false
      else yPay j ⟨b.1 - n_p * σ, by omega⟩
    let initReals : List (Fin u → Bool) :=
      (List.finRange (2 ^ h)).map recIn ++ (List.finRange (2 ^ h)).map recOut
    bucketSort (2 ^ (n_p * σ)) (lowBitsNat (n_p * σ) u) initReals =
      (List.finRange (2 ^ (h + 1))).map (fun k =>
        if k.1 % 2 = 0 then recIn (π.symm ⟨k.1 / 2, by rw [pow_succ'] at k; omega⟩)
        else recOut ⟨k.1 / 2, by rw [pow_succ'] at k; omega⟩) := by
  dsimp only
  let u := n_p * σ + v
  let recIn (i : Fin (2 ^ h)) : Fin u → Bool := fun b =>
    if h0 : b.1 = 0 then false
    else if h1 : b.1 < h + 1 then tagBits i ⟨b.1 - 1, by omega⟩
    else if h2 : b.1 < n_p * σ then false
    else xPay i ⟨b.1 - n_p * σ, by omega⟩
  let recOut (j : Fin (2 ^ h)) : Fin u → Bool := fun b =>
    if h0 : b.1 = 0 then true
    else if h1 : b.1 < h + 1 then natToBits h j.1 ⟨b.1 - 1, by omega⟩
    else if h2 : b.1 < n_p * σ then false
    else yPay j ⟨b.1 - n_p * σ, by omega⟩
  let initReals := (List.finRange (2 ^ h)).map recIn ++ (List.finRange (2 ^ h)).map recOut
  have hkey_in : ∀ i : Fin (2 ^ h), lowBitsNat (n_p * σ) u (recIn i) = 2 * bitsToNat (tagBits i) := by
    intro i; unfold lowBitsNat
    have happ := bitsToNat_append_ite (fun c : Fin (h + 1) => recIn i ⟨c.1, by omega⟩)
      (fun _ : Fin (n_p * σ - (h + 1)) => false)
    have h1 : bitsToNat (fun b : Fin (n_p * σ) => if hb : b.1 < u then recIn i ⟨b.1, hb⟩ else false) =
        bitsToNat (fun b : Fin ((h + 1) + (n_p * σ - (h + 1))) =>
          if hlt : b.1 < h + 1 then (fun c : Fin (h + 1) => recIn i ⟨c.1, by omega⟩) ⟨b.1, hlt⟩
          else (fun _ : Fin (n_p * σ - (h + 1)) => false) ⟨b.1 - (h + 1), by omega⟩) := by
      refine bitsToNat_congr_len (by omega) _ _ fun m hm1 hm2 => ?_
      by_cases hlt : m < h + 1
      · simp [hlt, show m < u by omega]
      · simp only [hlt, show m < u by omega, ↓reduceDIte, recIn, show ¬ (m = 0) by omega,
          show m < n_p * σ by omega]
    rw [h1.trans happ, bitsToNat_const_false, mul_zero, add_zero, bitsToNat_succ]
    have h0 : recIn i ⟨(0 : Fin (h + 1)).1, by omega⟩ = false := by simp [recIn]
    have hs : (fun b : Fin h => recIn i ⟨b.succ.1, by omega⟩) = tagBits i := by
      funext b; simp [recIn, Fin.val_succ]
    rw [h0, hs]; simp
  have hkey_out : ∀ j : Fin (2 ^ h), lowBitsNat (n_p * σ) u (recOut j) = 2 * j.1 + 1 := by
    intro j; unfold lowBitsNat
    have happ := bitsToNat_append_ite (fun c : Fin (h + 1) => recOut j ⟨c.1, by omega⟩)
      (fun _ : Fin (n_p * σ - (h + 1)) => false)
    have h1 : bitsToNat (fun b : Fin (n_p * σ) => if hb : b.1 < u then recOut j ⟨b.1, hb⟩ else false) =
        bitsToNat (fun b : Fin ((h + 1) + (n_p * σ - (h + 1))) =>
          if hlt : b.1 < h + 1 then (fun c : Fin (h + 1) => recOut j ⟨c.1, by omega⟩) ⟨b.1, hlt⟩
          else (fun _ : Fin (n_p * σ - (h + 1)) => false) ⟨b.1 - (h + 1), by omega⟩) := by
      refine bitsToNat_congr_len (by omega) _ _ fun m hm1 hm2 => ?_
      by_cases hlt : m < h + 1
      · simp [hlt, show m < u by omega]
      · simp only [hlt, show m < u by omega, ↓reduceDIte, recOut, show ¬ (m = 0) by omega,
          show m < n_p * σ by omega]
    rw [h1.trans happ, bitsToNat_const_false, mul_zero, add_zero, bitsToNat_succ]
    have h0 : recOut j ⟨(0 : Fin (h + 1)).1, by omega⟩ = true := by simp [recOut]
    have hs : (fun b : Fin h => recOut j ⟨b.succ.1, by omega⟩) = natToBits h j.1 := by
      funext b; simp [recOut, Fin.val_succ]
    rw [h0, hs, bitsToNat_natToBits j.2]; simp; omega
  have hfil_single : ∀ {M : ℕ} (x : Fin M),
      (List.finRange M).filter (fun i => decide (i = x)) = [x] := by
    intro M x
    have hnd := List.nodup_finRange M; have hmem := List.mem_finRange x
    generalize List.finRange M = R at hnd hmem
    induction R with
    | nil => cases hmem
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp only [decide_true, ↓reduceIte]; congr 1
        rw [List.filter_eq_nil_iff]
        intro b hb; simp only [decide_eq_true_eq]; rintro rfl; exact hnd.1 hb
      · have hne : a ≠ x := fun h => hnd.1 (h ▸ htl)
        simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2 htl
  have hbucket_even : ∀ t : Fin (2 ^ h),
      initReals.filter (fun r => decide (lowBitsNat (n_p * σ) u r = 2 * t.1)) = [recIn (π.symm t)] := by
    intro t; simp only [initReals, List.filter_append]
    have hout_nil : ((List.finRange (2 ^ h)).map recOut).filter
        (fun r => decide (lowBitsNat (n_p * σ) u r = 2 * t.1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr; rw [List.mem_map] at hr; obtain ⟨j, _, rfl⟩ := hr
      rw [hkey_out j]; simp; omega
    rw [hout_nil, List.append_nil, List.filter_map]
    have hpred : ((fun r => decide (lowBitsNat (n_p * σ) u r = 2 * t.1)) ∘ recIn) =
        fun i : Fin (2 ^ h) => decide (i = π.symm t) := by
      funext i; dsimp only [Function.comp_def]; rw [hkey_in i, htag i]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact ⟨fun h => by apply π.injective; simp [Fin.ext (show (π i).1 = t.1 by omega)],
        fun h => by rw [h]; simp⟩
    rw [hpred, hfil_single]; rfl
  have hbucket_odd : ∀ t : Fin (2 ^ h),
      initReals.filter (fun r => decide (lowBitsNat (n_p * σ) u r = 2 * t.1 + 1)) = [recOut t] := by
    intro t; simp only [initReals, List.filter_append]
    have hin_nil : ((List.finRange (2 ^ h)).map recIn).filter
        (fun r => decide (lowBitsNat (n_p * σ) u r = 2 * t.1 + 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr; rw [List.mem_map] at hr; obtain ⟨i, _, rfl⟩ := hr
      rw [hkey_in i]; simp; omega
    rw [hin_nil, List.nil_append, List.filter_map]
    have hpred : ((fun r => decide (lowBitsNat (n_p * σ) u r = 2 * t.1 + 1)) ∘ recOut) =
        fun j : Fin (2 ^ h) => decide (j = t) := by
      funext j; dsimp only [Function.comp_def]; rw [hkey_out j]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
    rw [hpred, hfil_single]; rfl
  unfold bucketSort
  have hle_pow : 2 ^ (h + 1) ≤ 2 ^ (n_p * σ) := Nat.pow_le_pow_right (by omega) hnp
  have hsplit : List.range (2 ^ (n_p * σ)) =
      List.range (2 ^ (h + 1)) ++ (List.range (2 ^ (n_p * σ) - 2 ^ (h + 1))).map (2 ^ (h + 1) + ·) := by
    have h1 : 2 ^ (n_p * σ) = 2 ^ (h + 1) + (2 ^ (n_p * σ) - 2 ^ (h + 1)) := by omega
    conv_lhs => rw [h1, List.range_add]
  rw [hsplit, List.flatMap_append]
  have hhi_nil :
      ((List.range (2 ^ (n_p * σ) - 2 ^ (h + 1))).map (2 ^ (h + 1) + ·)).flatMap
        (fun d => initReals.filter (fun r => decide (lowBitsNat (n_p * σ) u r = d))) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro d hd; rw [List.mem_map] at hd; obtain ⟨k', _, rfl⟩ := hd
    rw [List.filter_eq_nil_iff]
    intro r hr; simp only [initReals, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hkey_in i]; have := bitsToNat_lt (tagBits i); rw [pow_succ']; simp; omega
    · rw [hkey_out j]; have := j.2; rw [pow_succ']; simp; omega
  rw [hhi_nil, List.append_nil]
  have hrg : List.range (2 ^ (h + 1)) = (List.finRange (2 ^ (h + 1))).map Fin.val := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp
  rw [hrg, List.flatMap_map]
  have hsing : ∀ k : Fin (2 ^ (h + 1)),
      initReals.filter (fun r => decide (lowBitsNat (n_p * σ) u r = k.1)) =
      [if k.1 % 2 = 0 then recIn (π.symm ⟨k.1 / 2, by rw [pow_succ'] at k; omega⟩)
       else recOut ⟨k.1 / 2, by rw [pow_succ'] at k; omega⟩] := by
    intro k
    by_cases hev : k.1 % 2 = 0
    · simp only [hev, ↓reduceIte]
      have h2 : k.1 = 2 * (k.1 / 2) := by omega
      conv_lhs => rw [h2]
      exact hbucket_even ⟨k.1 / 2, by rw [pow_succ'] at k; omega⟩
    · simp only [hev, ↓reduceIte]
      have h2 : k.1 = 2 * (k.1 / 2) + 1 := by omega
      conv_lhs => rw [h2]
      exact hbucket_odd ⟨k.1 / 2, by rw [pow_succ'] at k; omega⟩
  refine (List.flatMap_congr fun k _ => hsing k).trans ?_
  generalize List.finRange (2 ^ (h + 1)) = R
  induction R with
  | nil => simp
  | cons a tl ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]; rfl

/-- Final verification scan equivalence: checks `tagFun` from a sorted tape of `2 * 2^h` real records. -/
private lemma finalScan_iff_tagFun {h v n_p σ L : ℕ} (hnp : h + 1 ≤ n_p * σ)
    (tagBits : Fin (2 ^ h) → Fin h → Bool)
    (xPay yPay : Fin (2 ^ h) → Fin v → Bool)
    (finalTape : Fin L → Slot (n_p * σ + v))
    (hreals :
      let u := n_p * σ + v
      let recIn (i : Fin (2 ^ h)) : Fin u → Bool := fun b =>
        if h0 : b.1 = 0 then false
        else if h1 : b.1 < h + 1 then tagBits i ⟨b.1 - 1, by omega⟩
        else if h2 : b.1 < n_p * σ then false
        else xPay i ⟨b.1 - n_p * σ, by omega⟩
      let recOut (j : Fin (2 ^ h)) : Fin u → Bool := fun b =>
        if h0 : b.1 = 0 then true
        else if h1 : b.1 < h + 1 then natToBits h j.1 ⟨b.1 - 1, by omega⟩
        else if h2 : b.1 < n_p * σ then false
        else yPay j ⟨b.1 - n_p * σ, by omega⟩
      let initReals : List (Fin u → Bool) :=
        (List.finRange (2 ^ h)).map recIn ++ (List.finRange (2 ^ h)).map recOut
      realsList finalTape =
        bucketSort (2 ^ (n_p * σ)) (lowBitsNat (n_p * σ) u) initReals) :
    let realCnt (n : ℕ) : ℕ :=
      ((List.finRange L).take n |>.filter (fun m => (finalTape m).1)).length
    (∀ n : Fin L, (finalTape n).1 = true →
      (∀ b : Fin (h + 1), (finalTape n).2 ⟨b.1, by omega⟩ = natToBits (h + 1) (realCnt n.1) b) ∧
      ((realCnt n.1 % 2 = 1) →
        ∀ m : Fin L, m.1 < n.1 → (finalTape m).1 = true → realCnt m.1 + 1 = realCnt n.1 →
          ∀ b : Fin v, (finalTape n).2 ⟨n_p * σ + b.1, by omega⟩ =
            (finalTape m).2 ⟨n_p * σ + b.1, by omega⟩)) ↔
    (∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
      (∀ i : Fin (2 ^ h), bitsToNat (tagBits i) = (π i).1) ∧
      (∀ i : Fin (2 ^ h), yPay (π i) = xPay i)) := by
  dsimp only at hreals ⊢
  let u := n_p * σ + v
  let recIn (i : Fin (2 ^ h)) : Fin u → Bool := fun b =>
    if h0 : b.1 = 0 then false
    else if h1 : b.1 < h + 1 then tagBits i ⟨b.1 - 1, by omega⟩
    else if h2 : b.1 < n_p * σ then false
    else xPay i ⟨b.1 - n_p * σ, by omega⟩
  let recOut (j : Fin (2 ^ h)) : Fin u → Bool := fun b =>
    if h0 : b.1 = 0 then true
    else if h1 : b.1 < h + 1 then natToBits h j.1 ⟨b.1 - 1, by omega⟩
    else if h2 : b.1 < n_p * σ then false
    else yPay j ⟨b.1 - n_p * σ, by omega⟩
  let initReals := (List.finRange (2 ^ h)).map recIn ++ (List.finRange (2 ^ h)).map recOut
  let realCnt (n : ℕ) : ℕ :=
    ((List.finRange L).take n |>.filter (fun m => (finalTape m).1)).length
  have hkey_in : ∀ i : Fin (2 ^ h), lowBitsNat (n_p * σ) u (recIn i) = 2 * bitsToNat (tagBits i) := by
    intro i; unfold lowBitsNat
    have happ := bitsToNat_append_ite (fun c : Fin (h + 1) => recIn i ⟨c.1, by omega⟩)
      (fun _ : Fin (n_p * σ - (h + 1)) => false)
    have h1 : bitsToNat (fun b : Fin (n_p * σ) => if hb : b.1 < u then recIn i ⟨b.1, hb⟩ else false) =
        bitsToNat (fun b : Fin ((h + 1) + (n_p * σ - (h + 1))) =>
          if hlt : b.1 < h + 1 then (fun c : Fin (h + 1) => recIn i ⟨c.1, by omega⟩) ⟨b.1, hlt⟩
          else (fun _ : Fin (n_p * σ - (h + 1)) => false) ⟨b.1 - (h + 1), by omega⟩) := by
      refine bitsToNat_congr_len (by omega) _ _ fun m hm1 hm2 => ?_
      by_cases hlt : m < h + 1
      · simp [hlt, show m < u by omega]
      · simp only [hlt, show m < u by omega, ↓reduceDIte, recIn, show ¬ (m = 0) by omega,
          show m < n_p * σ by omega]
    rw [h1.trans happ, bitsToNat_const_false, mul_zero, add_zero, bitsToNat_succ]
    have h0 : recIn i ⟨(0 : Fin (h + 1)).1, by omega⟩ = false := by simp [recIn]
    have hs : (fun b : Fin h => recIn i ⟨b.succ.1, by omega⟩) = tagBits i := by
      funext b; simp [recIn, Fin.val_succ]
    rw [h0, hs]; simp
  have hkey_out : ∀ j : Fin (2 ^ h), lowBitsNat (n_p * σ) u (recOut j) = 2 * j.1 + 1 := by
    intro j; unfold lowBitsNat
    have happ := bitsToNat_append_ite (fun c : Fin (h + 1) => recOut j ⟨c.1, by omega⟩)
      (fun _ : Fin (n_p * σ - (h + 1)) => false)
    have h1 : bitsToNat (fun b : Fin (n_p * σ) => if hb : b.1 < u then recOut j ⟨b.1, hb⟩ else false) =
        bitsToNat (fun b : Fin ((h + 1) + (n_p * σ - (h + 1))) =>
          if hlt : b.1 < h + 1 then (fun c : Fin (h + 1) => recOut j ⟨c.1, by omega⟩) ⟨b.1, hlt⟩
          else (fun _ : Fin (n_p * σ - (h + 1)) => false) ⟨b.1 - (h + 1), by omega⟩) := by
      refine bitsToNat_congr_len (by omega) _ _ fun m hm1 hm2 => ?_
      by_cases hlt : m < h + 1
      · simp [hlt, show m < u by omega]
      · simp only [hlt, show m < u by omega, ↓reduceDIte, recOut, show ¬ (m = 0) by omega,
          show m < n_p * σ by omega]
    rw [h1.trans happ, bitsToNat_const_false, mul_zero, add_zero, bitsToNat_succ]
    have h0 : recOut j ⟨(0 : Fin (h + 1)).1, by omega⟩ = true := by simp [recOut]
    have hs : (fun b : Fin h => recOut j ⟨b.succ.1, by omega⟩) = natToBits h j.1 := by
      funext b; simp [recOut, Fin.val_succ]
    rw [h0, hs, bitsToNat_natToBits j.2]; simp; omega
  let realPos : List (Fin L) := (List.finRange L).filter (fun m => (finalTape m).1)
  have hrealPos_len : realPos.length = 2 ^ (h + 1) := by
    have h1 : (realsList finalTape).length = realPos.length := by simp [realsList, realPos]
    have h2 : (realsList finalTape).length = initReals.length := by
      rw [hreals]; exact bucketSort_length _ _ _ (fun r _ => lowBitsNat_lt _ _ _)
    have h3 : initReals.length = 2 ^ (h + 1) := by simp [initReals, pow_succ']; omega
    omega
  have hrealPos_cnt : ∀ (n : Fin L), (finalTape n).1 = true →
      ∃ hlt : realCnt n.1 < realPos.length, realPos[realCnt n.1]'hlt = n := by
    intro n hnt
    have hsp := list_take_split_getElem (List.finRange L) (n := n.1) (by simp)
    have hget_n : (List.finRange L)[n.1]'(by simp) = n := by simp
    rw [hget_n] at hsp
    have hfp : realPos = ((List.finRange L).take n.1 |>.filter (fun m => (finalTape m).1)) ++
        n :: ((List.finRange L).drop (n.1 + 1) |>.filter (fun m => (finalTape m).1)) := by
      dsimp only [realPos]; conv_lhs => rw [hsp]; rw [List.filter_append, List.filter_cons, hnt]; simp
    refine ⟨by rw [hfp]; simp [realCnt], ?_⟩
    have hget : realPos[realCnt n.1]'(by rw [hfp]; simp [realCnt]) =
        (((List.finRange L).take n.1 |>.filter (fun m => (finalTape m).1)) ++
          n :: ((List.finRange L).drop (n.1 + 1) |>.filter (fun m => (finalTape m).1)))[realCnt n.1]'(by
            simp [realCnt]) := by congr 1
    rw [hget, List.getElem_append_right (le_refl _)]; simp
  have hrealPos_cnt_inv : ∀ (k : ℕ) (hk : k < realPos.length),
      (finalTape (realPos[k]'hk)).1 = true ∧ realCnt (realPos[k]'hk).1 = k := by
    intro k hk
    have hmem : realPos[k]'hk ∈ realPos := List.getElem_mem hk
    simp only [realPos, List.mem_filter, List.mem_finRange, true_and] at hmem
    refine ⟨hmem, ?_⟩
    obtain ⟨hlt, h2⟩ := hrealPos_cnt (realPos[k]'hk) hmem
    exact (List.Nodup.getElem_inj_iff ((List.nodup_finRange L).filter _)).mp h2
  have hrealPos_mono : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < realPos.length) (hk₂ : k₂ < realPos.length),
      k₁ < k₂ → (realPos[k₁]'hk₁).1 < (realPos[k₂]'hk₂).1 := by
    intro k₁ k₂ hk₁ hk₂ hlt
    have hpw : realPos.Pairwise (· < ·) := (pairwise_lt_finRange L).filter _
    exact List.pairwise_iff_getElem.mp hpw k₁ k₂ hk₁ hk₂ hlt
  have hreals_len : (realsList finalTape).length = 2 ^ (h + 1) := by
    rw [realsList, List.length_map]; exact hrealPos_len
  have hreals_get : ∀ (k : ℕ) (hk : k < 2 ^ (h + 1)),
      (realsList finalTape)[k]'(by rw [hreals_len]; exact hk) =
      (finalTape (realPos[k]'(by omega))).2 := fun k hk => by simp [realsList, realPos]
  have hlow_eq : ∀ r ∈ initReals,
      lowBitsNat (n_p * σ) u r = bitsToNat (fun b : Fin (h + 1) => r ⟨b.1, by omega⟩) := by
    intro r hr
    simp only [initReals, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hkey_in i, bitsToNat_succ]
      have h0 : recIn i ⟨(0 : Fin (h + 1)).1, by omega⟩ = false := by simp [recIn]
      have hs : (fun b : Fin h => recIn i ⟨b.succ.1, by omega⟩) = tagBits i := by
        funext b; simp [recIn, Fin.val_succ]
      rw [h0, hs]; simp
    · rw [hkey_out j, bitsToNat_succ]
      have h0 : recOut j ⟨(0 : Fin (h + 1)).1, by omega⟩ = true := by simp [recOut]
      have hs : (fun b : Fin h => recOut j ⟨b.succ.1, by omega⟩) = natToBits h j.1 := by
        funext b; simp [recOut, Fin.val_succ]
      rw [h0, hs, bitsToNat_natToBits j.2]; simp; omega
  have hreals_mem_init : ∀ r ∈ realsList finalTape, r ∈ initReals := by
    intro r hr; rw [hreals] at hr
    simp only [bucketSort, List.mem_flatMap, List.mem_range, List.mem_filter] at hr
    obtain ⟨_, _, h1, _⟩ := hr; exact h1
  constructor
  · intro hscan
    have hrec_key : ∀ (k : ℕ) (hk : k < 2 ^ (h + 1)),
        lowBitsNat (n_p * σ) u ((realsList finalTape)[k]'(by rw [hreals_len]; exact hk)) = k := by
      intro k hk
      rw [hreals_get k hk]
      have hpos := hrealPos_cnt_inv k (by omega)
      have hmem : (finalTape (realPos[k]'(by omega))).2 ∈ initReals := by
        apply hreals_mem_init; rw [← hreals_get k hk]; exact List.getElem_mem _
      rw [hlow_eq _ hmem]
      have hbits := (hscan (realPos[k]'(by omega)) hpos.1).1
      have hfun : (fun b : Fin (h + 1) => (finalTape (realPos[k]'(by omega))).2 ⟨b.1, by omega⟩) =
          natToBits (h + 1) k := funext fun b => by
        rw [hbits b]; exact congrArg (fun x => natToBits (h + 1) x b) hpos.2
      rw [hfun, bitsToNat_natToBits hk]
    have hsurj_tag : Function.Surjective (fun i : Fin (2 ^ h) =>
        (⟨bitsToNat (tagBits i), bitsToNat_lt _⟩ : Fin (2 ^ h))) := by
      intro t
      have hk : 2 * t.1 < 2 ^ (h + 1) := by rw [pow_succ']; omega
      let r := (realsList finalTape)[2 * t.1]'(by rw [hreals_len]; exact hk)
      have hmem := hreals_mem_init r (List.getElem_mem _)
      have hkr : lowBitsNat (n_p * σ) u r = 2 * t.1 := hrec_key (2 * t.1) hk
      simp only [initReals, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨i, hi⟩ | ⟨j, hj⟩
      · rw [← hi, hkey_in i] at hkr; exact ⟨i, Fin.ext (by dsimp only; omega)⟩
      · rw [← hj, hkey_out j] at hkr; omega
    let π : Fin (2 ^ h) ≃ Fin (2 ^ h) :=
      Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr hsurj_tag, hsurj_tag⟩
    have hreals_exact := hreals.trans (finalScan_reals_exact hnp tagBits xPay yPay π (fun _ => rfl))
    dsimp only at hreals_exact
    refine ⟨π, fun _ => rfl, fun i => ?_⟩
    let t := π i
    have hk0 : 2 * t.1 < 2 ^ (h + 1) := by rw [pow_succ']; omega
    have hk1 : 2 * t.1 + 1 < 2 ^ (h + 1) := by rw [pow_succ']; omega
    let m := realPos[2 * t.1]'(by omega)
    let n := realPos[2 * t.1 + 1]'(by omega)
    have hm_info := hrealPos_cnt_inv (2 * t.1) (by omega)
    have hn_info := hrealPos_cnt_inv (2 * t.1 + 1) (by omega)
    have hm_cnt : realCnt m.1 = 2 * t.1 := hm_info.2
    have hn_cnt : realCnt n.1 = 2 * t.1 + 1 := hn_info.2
    have hpay_eq := (hscan n hn_info.1).2 (by change realCnt n.1 % 2 = 1; rw [hn_cnt]; omega) m
      (hrealPos_mono (by omega) (by omega) (by omega)) hm_info.1
      (by change realCnt m.1 + 1 = realCnt n.1; rw [hm_cnt, hn_cnt])
    have hm_rec : (finalTape m).2 = recIn i := by
      have h1 := (hreals_get (2 * t.1) hk0).symm.trans
        (list_getElem_eq_of_eq hreals_exact rfl _ (by simp; exact hk0))
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at h1
      have hev : (2 * t.1) % 2 = 0 := by omega
      rw [if_pos hev] at h1
      have hteq : (⟨(2 * t.1) / 2, by omega⟩ : Fin (2 ^ h)) = t := Fin.ext (by dsimp only; omega)
      rw [hteq] at h1
      simp only [t, Equiv.symm_apply_apply] at h1
      exact h1
    have hn_rec : (finalTape n).2 = recOut t := by
      have h1 := (hreals_get (2 * t.1 + 1) hk1).symm.trans
        (list_getElem_eq_of_eq hreals_exact rfl _ (by simp; exact hk1))
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at h1
      have hodd : ¬ ((2 * t.1 + 1) % 2 = 0) := by omega
      rw [if_neg hodd] at h1
      have hteq : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin (2 ^ h)) = t := Fin.ext (by dsimp only; omega)
      have hdiv : (2 * t.1 + 1) / 2 = t.1 := by omega
      rw [hteq, hdiv] at h1; exact h1
    funext b
    have hb := hpay_eq b
    rw [hm_rec, hn_rec] at hb
    simp only [recIn, recOut, show ¬ (n_p * σ + b.1 = 0) by omega,
      show ¬ (n_p * σ + b.1 < h + 1) by omega, show ¬ (n_p * σ + b.1 < n_p * σ) by omega,
      ↓reduceDIte] at hb
    have hsub : (⟨n_p * σ + b.1 - n_p * σ, by omega⟩ : Fin v) = b :=
      Fin.ext (show n_p * σ + b.1 - n_p * σ = b.1 by omega)
    rw [hsub] at hb; exact hb
  · rintro ⟨π, htag, hpay⟩
    have hreals_exact := hreals.trans (finalScan_reals_exact hnp tagBits xPay yPay π htag)
    dsimp only at hreals_exact
    intro n hnt
    obtain ⟨hn_lt, hn_pos⟩ := hrealPos_cnt n hnt
    have hk_lt : realCnt n.1 < 2 ^ (h + 1) := by omega
    have h2h : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
    have hn_rec : (finalTape n).2 =
        if realCnt n.1 % 2 = 0 then
          recIn (π.symm ⟨realCnt n.1 / 2, by omega⟩)
        else recOut ⟨realCnt n.1 / 2, by omega⟩ := by
      have h1 := hreals_get (realCnt n.1) hk_lt
      rw [hn_pos] at h1
      have h2 := h1.symm.trans (list_getElem_eq_of_eq hreals_exact rfl _ (by simp; exact hk_lt))
      simp only [List.getElem_map, List.getElem_finRange] at h2
      exact h2
    refine ⟨fun b => ?_, fun hodd m _ hmt hmc b => ?_⟩
    · have hkey : bitsToNat (fun c : Fin (h + 1) => (finalTape n).2 ⟨c.1, by omega⟩) = realCnt n.1 := by
        have hmem : (finalTape n).2 ∈ initReals := by
          apply hreals_mem_init
          have h1 := hreals_get (realCnt n.1) hk_lt; rw [hn_pos] at h1
          rw [← h1]; exact List.getElem_mem _
        rw [← hlow_eq _ hmem, hn_rec]
        split_ifs with hev
        · rw [hkey_in, htag]; simp; omega
        · rw [hkey_out]; simp; omega
      have hbits : (fun c : Fin (h + 1) => (finalTape n).2 ⟨c.1, by omega⟩) =
          natToBits (h + 1) (realCnt n.1) := by rw [← hkey, natToBits_bitsToNat]
      exact congrFun hbits b
    · obtain ⟨hm_lt, hm_pos⟩ := hrealPos_cnt m hmt
      have hkm_lt : realCnt m.1 < 2 ^ (h + 1) := by omega
      have hodd' : realCnt n.1 % 2 = 1 := hodd
      have hmc' : realCnt m.1 + 1 = realCnt n.1 := hmc
      have hm_rec : (finalTape m).2 =
          recIn (π.symm ⟨realCnt n.1 / 2, by omega⟩) := by
        have h1 := hreals_get (realCnt m.1) hkm_lt; rw [hm_pos] at h1
        have h2 := h1.symm.trans (list_getElem_eq_of_eq hreals_exact rfl _ (by simp; exact hkm_lt))
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at h2
        have hev : realCnt m.1 % 2 = 0 := by omega
        rw [if_pos hev] at h2
        have hidx : (⟨realCnt m.1 / 2, by omega⟩ : Fin (2 ^ h)) = ⟨realCnt n.1 / 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h2; exact h2
      have hn_rec' : (finalTape n).2 =
          recOut ⟨realCnt n.1 / 2, by omega⟩ := by
        rw [hn_rec, if_neg (by omega)]
      rw [hn_rec', hm_rec]
      simp only [recIn, recOut, show ¬ (n_p * σ + b.1 = 0) by omega,
        show ¬ (n_p * σ + b.1 < h + 1) by omega, show ¬ (n_p * σ + b.1 < n_p * σ) by omega,
        ↓reduceDIte]
      have hpay_eq := hpay (π.symm ⟨realCnt n.1 / 2, by omega⟩)
      simp only [Equiv.apply_symm_apply] at hpay_eq
      exact congrFun hpay_eq _

/-! ### Section 6.3: Trivalent networks for one radix pass and multi-pass Step 2 -/

private def slotBit {u : ℕ} (s : Slot u) (b : Fin (u + 1)) : Bool :=
  if hb : b.1 = 0 then s.1 else s.2 ⟨b.1 - 1, by omega⟩

private def bitsToSlot {u : ℕ} (f : Fin (u + 1) → Bool) : Slot u :=
  (f ⟨0, by omega⟩, fun b => f ⟨b.1 + 1, by omega⟩)

private lemma bitsToSlot_slotBit {u : ℕ} (s : Slot u) : bitsToSlot (slotBit s) = s := by
  rcases s with ⟨fl, rec_⟩
  apply Prod.ext
  · simp [bitsToSlot, slotBit]
  · funext b; simp [bitsToSlot, slotBit]

private lemma slotBit_bitsToSlot {u : ℕ} (f : Fin (u + 1) → Bool) : slotBit (bitsToSlot f) = f := by
  funext b
  by_cases hb : b.1 = 0
  · simp only [slotBit, bitsToSlot, hb, ↓reduceDIte]
    exact congrArg f (Fin.ext (by dsimp only; omega))
  · simp only [slotBit, bitsToSlot, hb, ↓reduceDIte]
    exact congrArg f (Fin.ext (by dsimp only; omega))

private lemma slotBit_injective {u : ℕ} {s₁ s₂ : Slot u} (h : slotBit s₁ = slotBit s₂) : s₁ = s₂ := by
  rw [← bitsToSlot_slotBit s₁, ← bitsToSlot_slotBit s₂, h]

private def decodeLeftTape (L₁ L₂ u : ℕ) (x : Fin ((L₁ + L₂) * (u + 1)) → Bool) : Fin L₁ → Slot u :=
  fun i => bitsToSlot fun b => x (finProdFinEquiv (⟨i.1, by omega⟩, b))

private def decodeRightTape (L₁ L₂ u : ℕ) (x : Fin ((L₁ + L₂) * (u + 1)) → Bool) : Fin L₂ → Slot u :=
  fun i => bitsToSlot fun b => x (finProdFinEquiv (⟨L₁ + i.1, by omega⟩, b))

private lemma decodeLeftTape_slotBit (L₁ L₂ u : ℕ) (x : Fin ((L₁ + L₂) * (u + 1)) → Bool)
    (i : Fin L₁) (b : Fin (u + 1)) :
    slotBit (decodeLeftTape L₁ L₂ u x i) b = x (finProdFinEquiv (⟨i.1, by omega⟩, b)) := by
  unfold decodeLeftTape; exact congrFun (slotBit_bitsToSlot _) b

private lemma decodeRightTape_slotBit (L₁ L₂ u : ℕ) (x : Fin ((L₁ + L₂) * (u + 1)) → Bool)
    (i : Fin L₂) (b : Fin (u + 1)) :
    slotBit (decodeRightTape L₁ L₂ u x i) b = x (finProdFinEquiv (⟨L₁ + i.1, by omega⟩, b)) := by
  unfold decodeRightTape; exact congrFun (slotBit_bitsToSlot _) b

private lemma blk_geom {σ β : ℕ} (_hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ) :
    2 ^ (2 * σ + 1) = 2 * 2 ^ (2 * σ) ∧
    (2 ^ (2 * σ) / β + 2 ^ σ) * β = 2 ^ (2 * σ) + 2 ^ σ * β ∧
    2 ^ (2 * σ) + 2 ^ σ * β ≤ 2 ^ (2 * σ + 1) ∧
    1 ≤ 2 ^ (2 * σ) / β + 2 ^ σ := by
  have hB2 : 2 ^ (2 * σ + 1) = 2 * 2 ^ (2 * σ) := by rw [pow_succ']
  have hPb : (2 ^ (2 * σ) / β + 2 ^ σ) * β = 2 ^ (2 * σ) + 2 ^ σ * β := by
    rw [Nat.add_mul, Nat.div_mul_cancel hβ_dvd]
  have h2s : 2 ^ σ * 2 ^ σ = 2 ^ (2 * σ) := by rw [← pow_add, two_mul]
  have h1 : 2 ^ σ * β ≤ 2 ^ (2 * σ) := h2s ▸ Nat.mul_le_mul_left _ hβ_le
  have hPpos : 1 ≤ 2 ^ (2 * σ) / β + 2 ^ σ := Nat.le_add_left_of_le (Nat.two_pow_pos σ)
  exact ⟨hB2, hPb, by omega, hPpos⟩

private lemma blk_pack_lt {σ β : ℕ} (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    {q j : ℕ} (hq : q < 2 ^ (2 * σ) / β + 2 ^ σ) (hj : j < β) :
    q * β + j < 2 ^ (2 * σ + 1) := by
  have hgeom := blk_geom hβ hβ_dvd hβ_le
  have := mul_add_lt_mul_of_lt hq hj
  omega

/-! Canonical pure functions for block radix pass, pack sort, and full radix pass -/

private noncomputable def canonBlockOut (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) : Fin (2 ^ (2 * σ) + 2 ^ σ * β) → Slot u :=
  if hv : validDummies inBlk then
    let hex := blockRadix_exists p σ β u hβ hβ_dvd hβ_le inBlk hv
    fun n => hex.choose ⟨n.1, by have := (blk_geom hβ hβ_dvd hβ_le).2.2.1; omega⟩
  else fun _ => (false, fun _ => false)

private lemma canonBlockOut_spec (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inBlk : Fin (2 ^ (2 * σ)) → Slot u) (hv : validDummies inBlk) :
    ∃ (out : Fin (2 ^ (2 * σ + 1)) → Slot u) (g : Fin (2 ^ (2 * σ + 1)) → Fin (2 ^ (2 * σ + 1))),
      BlockRadixValid p σ β u inBlk out g ∧
      (∀ n : Fin (2 ^ (2 * σ) + 2 ^ σ * β),
        out ⟨n.1, by have := (blk_geom hβ hβ_dvd hβ_le).2.2.1; omega⟩ =
          canonBlockOut p σ β u hβ hβ_dvd hβ_le inBlk n) ∧
      validDummies (canonBlockOut p σ β u hβ hβ_dvd hβ_le inBlk) ∧
      (∀ q : Fin (2 ^ (2 * σ) / β + 2 ^ σ),
        PackWellFormed p σ β u hβ fun j : Fin β =>
          canonBlockOut p σ β u hβ hβ_dvd hβ_le inBlk
            ⟨q.1 * β + j.1, by
              have hPb := (blk_geom hβ hβ_dvd hβ_le).2.1
              have hlt := mul_add_lt_mul_of_lt q.2 j.2
              omega⟩) ∧
      realsList (canonBlockOut p σ β u hβ hβ_dvd hβ_le inBlk) =
        bucketSort (2 ^ σ) (recDigitNat p σ u) (realsList inBlk) := by
  let hex := blockRadix_exists p σ β u hβ hβ_dvd hβ_le inBlk hv
  obtain ⟨hval, hvd, hwf, hreals⟩ := hex.choose_spec.choose_spec
  have hcb : canonBlockOut p σ β u hβ hβ_dvd hβ_le inBlk =
      fun n => hex.choose ⟨n.1, by have := (blk_geom hβ hβ_dvd hβ_le).2.2.1; omega⟩ := by
    unfold canonBlockOut; rw [dif_pos hv]
  refine ⟨hex.choose, hex.choose_spec.choose, hval, fun n => by rw [hcb], ?_, ?_, ?_⟩
  · rw [hcb]; exact hvd
  · rw [hcb]; exact hwf
  · rw [hcb]; exact hreals

private noncomputable def canonPackSortPerm (p σ β u M : ℕ) (hβ : 1 ≤ β)
    (inTape : Fin (M * β) → Slot u) : Fin M ≃ Fin M :=
  (exists_stableSort_perm (fun q : Fin M =>
    packSortKey p σ β u hβ fun j : Fin β => inTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩)).choose

private lemma canonPackSortPerm_spec (p σ β u M : ℕ) (hβ : 1 ≤ β)
    (inTape : Fin (M * β) → Slot u) :
    let key (q : Fin M) := packSortKey p σ β u hβ fun j : Fin β =>
      inTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩
    let π := canonPackSortPerm p σ β u M hβ inTape
    ∀ q₁ q₂ : Fin M, q₁ < q₂ → key (π q₁) < key (π q₂) ∨ (key (π q₁) = key (π q₂) ∧ π q₁ < π q₂) := by
  dsimp only; unfold canonPackSortPerm
  exact (exists_stableSort_perm (fun q : Fin M =>
    packSortKey p σ β u hβ fun j : Fin β => inTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩)).choose_spec

private noncomputable def canonPackSort (p σ β u M : ℕ) (hβ : 1 ≤ β)
    (inTape : Fin (M * β) → Slot u) : Fin (M * β) → Slot u :=
  fun idx =>
    let q : Fin M := ⟨idx.1 / β, Nat.div_lt_of_lt_mul (mul_comm M β ▸ idx.2)⟩
    let j : Fin β := ⟨idx.1 % β, Nat.mod_lt _ (by omega)⟩
    inTape ⟨(canonPackSortPerm p σ β u M hβ inTape q).1 * β + j.1,
      mul_add_lt_mul_of_lt (canonPackSortPerm p σ β u M hβ inTape q).2 j.2⟩

private lemma canonPackSort_pack (p σ β u M : ℕ) (hβ : 1 ≤ β)
    (inTape : Fin (M * β) → Slot u) (q : Fin M) (j : Fin β) :
    canonPackSort p σ β u M hβ inTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩ =
      inTape ⟨(canonPackSortPerm p σ β u M hβ inTape q).1 * β + j.1,
        mul_add_lt_mul_of_lt (canonPackSortPerm p σ β u M hβ inTape q).2 j.2⟩ := by
  unfold canonPackSort
  have hdiv : (q.1 * β + j.1) / β = q.1 := by
    rw [mul_comm q.1 β, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (q.1 * β + j.1) % β = j.1 := by
    rw [mul_comm q.1 β, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hq : (⟨(q.1 * β + j.1) / β, Nat.div_lt_of_lt_mul (mul_comm M β ▸ mul_add_lt_mul_of_lt q.2 j.2)⟩ : Fin M) = q :=
    Fin.ext hdiv
  have hq' := congrArg (fun x => (canonPackSortPerm p σ β u M hβ inTape x).1) hq
  dsimp only
  congr 1; exact Fin.ext (by dsimp only; rw [hq', hmod])

private lemma canonPackSort_validDummies (p σ β u M : ℕ) (hβ : 1 ≤ β)
    (inTape : Fin (M * β) → Slot u) (hv : validDummies inTape) :
    validDummies (canonPackSort p σ β u M hβ inTape) := fun _ hf => hv _ hf

private lemma canonPackSort_reals (p σ β u M : ℕ) (hβ : 1 ≤ β)
    (inTape : Fin (M * β) → Slot u)
    (hwf : ∀ q : Fin M, PackWellFormed p σ β u hβ fun j : Fin β =>
      inTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩) :
    realsList (canonPackSort p σ β u M hβ inTape) =
      bucketSort (2 ^ σ) (recDigitNat p σ u) (realsList inTape) :=
  packSort_reals hβ inTape hwf
    (canonPackSortPerm p σ β u M hβ inTape)
    (canonPackSortPerm_spec p σ β u M hβ inTape)

private def padBlockSlice (σ : ℕ) {u L : ℕ} (inTape : Fin L → Slot u)
    (m : ℕ) (i : Fin (2 ^ (2 * σ))) : Slot u :=
  if hlt : m * 2 ^ (2 * σ) + i.1 < L then inTape ⟨m * 2 ^ (2 * σ) + i.1, hlt⟩
  else (false, fun _ => false)

private lemma padBlockSlice_validDummies (σ : ℕ) {u L : ℕ} (inTape : Fin L → Slot u)
    (hv : validDummies inTape) (m : ℕ) : validDummies (padBlockSlice σ inTape m) := by
  intro i hf; dsimp only [padBlockSlice] at hf ⊢
  split_ifs with hlt
  · simp only [hlt, ↓reduceDIte] at hf; exact hv ⟨m * 2 ^ (2 * σ) + i.1, hlt⟩ hf
  · rfl

private noncomputable def canonRadixMid (p σ β u L : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inTape : Fin L → Slot u) :
    Fin (((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) + 2 ^ σ * β)) → Slot u :=
  fun idx =>
    let b' := 2 ^ (2 * σ) + 2 ^ σ * β
    have hb'_pos : 0 < b' := by have := Nat.two_pow_pos (2 * σ); omega
    canonBlockOut p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape (idx.1 / b'))
      ⟨idx.1 % b', Nat.mod_lt _ hb'_pos⟩

private noncomputable def canonRadixPass (p σ β u L : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inTape : Fin L → Slot u) :
    Fin (((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) + 2 ^ σ * β)) → Slot u :=
  let m₀ := (L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)
  let P := 2 ^ (2 * σ) / β + 2 ^ σ
  let b' := 2 ^ (2 * σ) + 2 ^ σ * β
  have hML : (m₀ * P) * β = m₀ * b' := by
    rw [mul_assoc, (blk_geom hβ hβ_dvd hβ_le).2.1]
  let mid : Fin ((m₀ * P) * β) → Slot u := fun idx =>
    canonRadixMid p σ β u L hβ hβ_dvd hβ_le inTape ⟨idx.1, hML ▸ idx.2⟩
  fun idx => canonPackSort p σ β u (m₀ * P) hβ mid ⟨idx.1, hML.symm ▸ idx.2⟩

private lemma canonRadixMid_spec (p σ β u L : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inTape : Fin L → Slot u) (hv : validDummies inTape) :
    let m₀ := (L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)
    let P := 2 ^ (2 * σ) / β + 2 ^ σ
    let b' := 2 ^ (2 * σ) + 2 ^ σ * β
    have hML : (m₀ * P) * β = m₀ * b' := by rw [mul_assoc, (blk_geom hβ hβ_dvd hβ_le).2.1]
    let mid : Fin ((m₀ * P) * β) → Slot u := fun idx =>
      canonRadixMid p σ β u L hβ hβ_dvd hβ_le inTape ⟨idx.1, hML ▸ idx.2⟩
    validDummies mid ∧
    (∀ q : Fin (m₀ * P), PackWellFormed p σ β u hβ fun j : Fin β =>
      mid ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩) ∧
    realsList mid = (List.finRange m₀).flatMap fun m =>
      bucketSort (2 ^ σ) (recDigitNat p σ u) (realsList (padBlockSlice σ inTape m.1)) := by
  dsimp only
  let B₀ := 2 ^ (2 * σ)
  let b' := B₀ + 2 ^ σ * β
  let P := B₀ / β + 2 ^ σ
  let m₀ := (L + B₀ - 1) / B₀
  have hgeom := blk_geom hβ hβ_dvd hβ_le
  have hPb : P * β = b' := hgeom.2.1
  have hML : (m₀ * P) * β = m₀ * b' := by rw [mul_assoc, hPb]
  have hb'_pos : 0 < b' := by have := Nat.two_pow_pos (2 * σ); omega
  let mid : Fin ((m₀ * P) * β) → Slot u := fun idx =>
    canonRadixMid p σ β u L hβ hβ_dvd hβ_le inTape ⟨idx.1, hML ▸ idx.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro idx hf
    have hsp := canonBlockOut_spec p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape (idx.1 / b'))
      (padBlockSlice_validDummies σ inTape hv _)
    exact hsp.choose_spec.choose_spec.2.2.1 _ hf
  · intro q
    have hPpos : 0 < P := hgeom.2.2.2
    let m := q.1 / P
    let q' : Fin P := ⟨q.1 % P, Nat.mod_lt _ hPpos⟩
    have hq_eq : q.1 = m * P + q'.1 := by rw [mul_comm m P]; exact (Nat.div_add_mod q.1 P).symm
    have hsp := canonBlockOut_spec p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape m)
      (padBlockSlice_validDummies σ inTape hv m)
    have hwf_m := hsp.choose_spec.choose_spec.2.2.2.1 q'
    have hpack_eq : (fun j : Fin β => mid ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩) =
        (fun j : Fin β => canonBlockOut p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape m)
          ⟨q'.1 * β + j.1, by have := mul_add_lt_mul_of_lt q'.2 j.2; omega⟩) := by
      funext j
      have hidx : q.1 * β + j.1 = m * b' + (q'.1 * β + j.1) := by
        rw [hq_eq, Nat.add_mul, mul_assoc, hPb]; ring
      have hrem_lt : q'.1 * β + j.1 < b' := by have := mul_add_lt_mul_of_lt q'.2 j.2; omega
      have hdiv : (q.1 * β + j.1) / b' = m := by
        rw [hidx, mul_comm m b', Nat.mul_add_div hb'_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
      have hmod : (q.1 * β + j.1) % b' = q'.1 * β + j.1 := by
        rw [hidx, mul_comm m b', Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      dsimp only [mid, canonRadixMid]
      rw [hdiv]; congr 1; exact Fin.ext hmod
    rw [hpack_eq]; exact hwf_m
  · have hreals_eq : realsList mid = realsList (canonRadixMid p σ β u L hβ hβ_dvd hβ_le inTape) := by
      unfold realsList
      have hfr : (List.finRange ((m₀ * P) * β)).map (fun i : Fin ((m₀ * P) * β) =>
          (⟨i.1, hML ▸ i.2⟩ : Fin (m₀ * b'))) = List.finRange (m₀ * b') := by
        refine List.ext_getElem (by simp [hML]) fun k hk1 hk2 => by simp
      rw [← hfr, List.filter_map, List.map_map]
      rfl
    rw [hreals_eq, realsList_packs (M := m₀) (β := b') (canonRadixMid p σ β u L hβ hβ_dvd hβ_le inTape)]
    refine List.flatMap_congr fun m _ => ?_
    have hsp := canonBlockOut_spec p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape m.1)
      (padBlockSlice_validDummies σ inTape hv m.1)
    have hblk : (fun j : Fin b' => canonRadixMid p σ β u L hβ hβ_dvd hβ_le inTape
        ⟨m.1 * b' + j.1, mul_add_lt_mul_of_lt m.2 j.2⟩) =
        canonBlockOut p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape m.1) := by
      funext j
      have hdiv : (m.1 * b' + j.1) / b' = m.1 := by
        rw [mul_comm m.1 b', Nat.mul_add_div hb'_pos, Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (m.1 * b' + j.1) % b' = j.1 := by
        rw [mul_comm m.1 b', Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      dsimp only [canonRadixMid]
      rw [hdiv]; congr 1; exact Fin.ext hmod
    rw [hblk]; exact hsp.choose_spec.choose_spec.2.2.2.2

private lemma canonRadixPass_spec (p σ β u L : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (inTape : Fin L → Slot u) (hv : validDummies inTape) :
    validDummies (canonRadixPass p σ β u L hβ hβ_dvd hβ_le inTape) ∧
    realsList (canonRadixPass p σ β u L hβ hβ_dvd hβ_le inTape) =
      bucketSort (2 ^ σ) (recDigitNat p σ u) (realsList inTape) := by
  let B₀ := 2 ^ (2 * σ)
  let b' := B₀ + 2 ^ σ * β
  let P := B₀ / β + 2 ^ σ
  let m₀ := (L + B₀ - 1) / B₀
  have hB0_pos : 0 < B₀ := Nat.two_pow_pos _
  have hML : (m₀ * P) * β = m₀ * b' := by rw [mul_assoc, (blk_geom hβ hβ_dvd hβ_le).2.1]
  have hL_le : L ≤ m₀ * B₀ := by
    by_cases h0 : L = 0
    · omega
    · have hmod := Nat.mod_lt (L + B₀ - 1) hB0_pos
      have hdiv := Nat.div_add_mod (L + B₀ - 1) B₀
      rw [mul_comm] at hdiv; dsimp only [m₀]; omega
  have hmid := canonRadixMid_spec p σ β u L hβ hβ_dvd hβ_le inTape hv
  dsimp only at hmid
  let mid : Fin ((m₀ * P) * β) → Slot u := fun idx =>
    canonRadixMid p σ β u L hβ hβ_dvd hβ_le inTape ⟨idx.1, hML ▸ idx.2⟩
  refine ⟨?_, ?_⟩
  · intro idx hf
    exact canonPackSort_validDummies p σ β u (m₀ * P) hβ mid hmid.1 ⟨idx.1, hML.symm ▸ idx.2⟩ hf
  · have hreals_cast : realsList (canonRadixPass p σ β u L hβ hβ_dvd hβ_le inTape) =
        realsList (canonPackSort p σ β u (m₀ * P) hβ mid) := by
      unfold realsList
      have hfr : (List.finRange (m₀ * b')).map (fun i : Fin (m₀ * b') =>
          (⟨i.1, hML.symm ▸ i.2⟩ : Fin ((m₀ * P) * β))) = List.finRange ((m₀ * P) * β) := by
        refine List.ext_getElem (by simp [hML]) fun k hk1 hk2 => by simp
      rw [← hfr, List.filter_map, List.map_map]; rfl
    rw [hreals_cast, canonPackSort_reals p σ β u (m₀ * P) hβ mid hmid.2.1, hmid.2.2]
    change (List.range (2 ^ σ)).flatMap _ = (List.range (2 ^ σ)).flatMap _
    refine List.flatMap_congr fun d hd => ?_
    have hd_lt : d < 2 ^ σ := List.mem_range.mp hd
    rw [List.filter_flatMap]
    have hstep : ∀ m : Fin m₀,
        (bucketSort (2 ^ σ) (recDigitNat p σ u) (realsList (padBlockSlice σ inTape m.1))).filter
          (fun r => decide (recDigitNat p σ u r = d)) =
        (realsList (padBlockSlice σ inTape m.1)).filter (fun r => decide (recDigitNat p σ u r = d)) :=
      fun m => filter_bucketSort (2 ^ σ) (recDigitNat p σ u) _ d hd_lt
    rw [List.flatMap_congr fun m _ => hstep m, ← List.filter_flatMap]
    congr 1
    let padFull : Fin (m₀ * B₀) → Slot u := fun idx =>
      if hlt : idx.1 < L then inTape ⟨idx.1, hlt⟩ else (false, fun _ => false)
    have hpad_packs : (List.finRange m₀).flatMap (fun m => realsList (padBlockSlice σ inTape m.1)) =
        realsList padFull := by
      rw [realsList_packs (M := m₀) (β := B₀) padFull]
      rfl
    rw [hpad_packs]
    unfold realsList
    have hsplit : List.finRange (m₀ * B₀) =
        (List.finRange L).map (fun i : Fin L => (⟨i.1, by omega⟩ : Fin (m₀ * B₀))) ++
        (List.finRange (m₀ * B₀ - L)).map (fun i : Fin (m₀ * B₀ - L) => (⟨L + i.1, by omega⟩ : Fin (m₀ * B₀))) := by
      refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
      by_cases hlt : k < L
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [hsplit, List.filter_append, List.map_append]
    have htail_nil :
        (((List.finRange (m₀ * B₀ - L)).map (fun i : Fin (m₀ * B₀ - L) =>
          (⟨L + i.1, by omega⟩ : Fin (m₀ * B₀)))).filter (fun i => (padFull i).1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx
      simp [padFull, show ¬ (L + i.1 < L) by omega]
    rw [htail_nil, List.map_nil, List.append_nil, List.filter_map, List.map_map]
    have hfilt : (List.finRange L).filter ((fun i => (padFull i).1) ∘
        fun i : Fin L => (⟨i.1, by omega⟩ : Fin (m₀ * B₀))) =
        (List.finRange L).filter (fun i => (inTape i).1) := by
      refine List.filter_congr fun i _ => by simp [padFull, i.2]
    rw [hfilt]
    refine List.map_congr_left fun i _ => by simp [padFull, i.2]

/-! Generic running-scan monotonicity helper (reused for both Rules 1 and 2) -/

private lemma scanState_unique {N W : ℕ}
    (active : Fin N → Bool) (keyBits : Fin N → Fin W → Bool)
    (seen₁ seen₂ : Fin (N + 1) → Bool) (last₁ last₂ : Fin (N + 1) → Fin W → Bool)
    (hs0 : seen₁ 0 = seen₂ 0) (hl0 : last₁ 0 = last₂ 0)
    (hs1 : ∀ n : Fin N, seen₁ n.succ = (seen₁ n.castSucc || active n))
    (hs2 : ∀ n : Fin N, seen₂ n.succ = (seen₂ n.castSucc || active n))
    (hl1 : ∀ n : Fin N, last₁ n.succ = if active n then keyBits n else last₁ n.castSucc)
    (hl2 : ∀ n : Fin N, last₂ n.succ = if active n then keyBits n else last₂ n.castSucc) :
    seen₁ = seen₂ ∧ last₁ = last₂ := by
  have hind : ∀ k (hk : k ≤ N),
      seen₁ ⟨k, by omega⟩ = seen₂ ⟨k, by omega⟩ ∧
      last₁ ⟨k, by omega⟩ = last₂ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hs0, hl0⟩
    | succ k ih =>
      intro hk
      obtain ⟨hsp, hlp⟩ := ih (by omega)
      let n : Fin N := ⟨k, by omega⟩
      have hsp' : seen₁ n.castSucc = seen₂ n.castSucc := hsp
      have hlp' : last₁ n.castSucc = last₂ n.castSucc := hlp
      have h1s := hs1 n; have h2s := hs2 n
      have h1l := hl1 n; have h2l := hl2 n
      constructor
      · exact h1s.trans (by rw [hsp']; exact h2s.symm)
      · exact h1l.trans (by rw [hlp']; exact h2l.symm)
  exact ⟨funext fun k => (hind k.1 (by omega)).1, funext fun k => (hind k.1 (by omega)).2⟩

private lemma scanStrictMono_iff {N W : ℕ}
    (active : Fin N → Bool) (keyBits : Fin N → Fin W → Bool)
    (seen : Fin (N + 1) → Bool) (lastKey : Fin (N + 1) → Fin W → Bool)
    (hseen0 : seen 0 = false)
    (hseenStep : ∀ n : Fin N, seen n.succ = (seen n.castSucc || active n))
    (hlastStep : ∀ n : Fin N, lastKey n.succ = if active n then keyBits n else lastKey n.castSucc) :
    (∀ n : Fin N, seen n.castSucc = true → active n = true →
      bitsToNat (lastKey n.castSucc) < bitsToNat (keyBits n)) ↔
    (∀ n₁ n₂ : Fin N, n₁ < n₂ → active n₁ = true → active n₂ = true →
      bitsToNat (keyBits n₁) < bitsToNat (keyBits n₂)) := by
  constructor
  · intro hscan
    have hinv : ∀ k (hk : k ≤ N), ∀ n₁ : Fin N, n₁.1 < k → active n₁ = true →
        seen ⟨k, by omega⟩ = true ∧ bitsToNat (keyBits n₁) ≤ bitsToNat (lastKey ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _ n₁ hlt; omega
      | succ k ih =>
        intro hk n₁ hlt ha1
        let m : Fin N := ⟨k, by omega⟩
        by_cases heq : n₁.1 = k
        · have hnm : m = n₁ := Fin.ext heq.symm
          have hs := hseenStep m; have hl := hlastStep m
          rw [hnm] at hs hl
          exact ⟨by change seen m.succ = true; rw [hnm, hs, ha1]; simp,
            by change bitsToNat (keyBits n₁) ≤ bitsToNat (lastKey m.succ); rw [hnm, hl, if_pos ha1]⟩
        · obtain ⟨hsp, hlp⟩ := ih (by omega) n₁ (by omega) ha1
          have hsp' : seen m.castSucc = true := hsp
          have hlp' : bitsToNat (keyBits n₁) ≤ bitsToNat (lastKey m.castSucc) := hlp
          have hs := hseenStep m; have hl := hlastStep m
          cases ham : active m
          · exact ⟨by change seen m.succ = true; rw [hs, hsp']; simp,
              by change bitsToNat (keyBits n₁) ≤ bitsToNat (lastKey m.succ)
                 rw [hl, if_neg (by simp [ham])]; exact hlp'⟩
          · have hltm := hscan m hsp' ham
            exact ⟨by change seen m.succ = true; rw [hs, ham]; simp,
              by change bitsToNat (keyBits n₁) ≤ bitsToNat (lastKey m.succ)
                 rw [hl, if_pos ham]; omega⟩
    intro n₁ n₂ hlt ha1 ha2
    obtain ⟨hs, hle⟩ := hinv n₂.1 (by omega) n₁ hlt ha1
    have hle' : bitsToNat (keyBits n₁) ≤ bitsToNat (lastKey n₂.castSucc) := hle
    have hlt2 := hscan n₂ hs ha2
    omega
  · intro hmono
    have hprev : ∀ k (hk : k ≤ N), seen ⟨k, by omega⟩ = true →
        ∃ m : Fin N, m.1 < k ∧ active m = true ∧ lastKey ⟨k, by omega⟩ = keyBits m := by
      intro k
      induction k with
      | zero => intro _ hs; change seen 0 = true at hs; rw [hseen0] at hs; exact Bool.noConfusion hs
      | succ k ih =>
        intro hk hs
        let m : Fin N := ⟨k, by omega⟩
        have hss := hseenStep m; have hls := hlastStep m
        cases ham : active m
        · have hsp : seen ⟨k, by omega⟩ = true := by
            change seen m.succ = true at hs; rw [hss, ham, Bool.or_false] at hs; exact hs
          obtain ⟨m', hm', ham', hlk⟩ := ih (by omega) hsp
          refine ⟨m', by omega, ham', ?_⟩
          change lastKey m.succ = keyBits m'
          rw [hls, if_neg (by simp [ham])]; exact hlk
        · refine ⟨m, show m.1 < k + 1 by dsimp only [m]; omega, ham, ?_⟩
          change lastKey m.succ = keyBits m
          rw [hls, if_pos ham]
    intro n hsn han
    obtain ⟨m, hm, ham, hlk⟩ := hprev n.1 (by omega) hsn
    have hlk' : lastKey n.castSucc = keyBits m := hlk
    rw [hlk']
    exact hmono m n hm ham han

/-! ### Section 6.3.1: Trivalent block radix pass network (`blockRadixPassNet_exists`) -/

private abbrev BlkIntVar (σ β : ℕ) : Type :=
  let B₂ := 2 ^ (2 * σ + 1)
  let P := 2 ^ (2 * σ) / β + 2 ^ σ
  (Unit ⊕ (Fin B₂ × Fin (2 * σ + 1))) ⊕
  (Fin (B₂ + 1) ⊕ (Fin (B₂ + 1) × Fin ((2 * σ + 1) + σ)) ⊕ Fin B₂) ⊕
  (Fin (B₂ + 1) ⊕ (Fin (B₂ + 1) × Fin (2 * σ + 1)) ⊕ Fin B₂) ⊕
  ((Fin P × Fin (β - 1)) ⊕ (Fin (P - 1) × Fin 2))

private abbrev BlkMod (σ β : ℕ) : Type :=
  let B₂ := 2 ^ (2 * σ + 1)
  let P := 2 ^ (2 * σ) / β + 2 ^ σ
  (Unit ⊕ Unit) ⊕
  (Unit ⊕ Fin ((2 * σ + 1) + σ) ⊕ Fin B₂ ⊕ Fin B₂ ⊕ Fin B₂ ⊕ (Fin B₂ × Fin ((2 * σ + 1) + σ))) ⊕
  (Unit ⊕ Fin (2 * σ + 1) ⊕ Fin B₂ ⊕ Fin B₂ ⊕ Fin B₂ ⊕ (Fin B₂ × Fin (2 * σ + 1))) ⊕
  ((Fin P × Fin (β - 1)) ⊕ (Fin P × Fin (β - 1)) ⊕
   Fin (P - 1) ⊕ Fin (P - 1) ⊕ Fin (P - 1) ⊕ Fin (P - 1))

private def blkWC0 (σ β u : ℕ) :
    BlkIntVar σ β ⊕ Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) :=
  Sum.inl (Sum.inl (Sum.inl ()))

private def blkWG (σ β u : ℕ) (n : Fin (2 ^ (2 * σ + 1))) (b : Fin (2 * σ + 1)) :
    BlkIntVar σ β ⊕ Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) :=
  Sum.inl (Sum.inl (Sum.inr (n, b)))

private def blkWOutBit (σ β u : ℕ) (n : Fin (2 ^ (2 * σ + 1))) (b : Fin (u + 1)) :
    BlkIntVar σ β ⊕ Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) :=
  if hn : n.1 < 2 ^ (2 * σ) + 2 ^ σ * β then
    Sum.inr (finProdFinEquiv (⟨2 ^ (2 * σ) + n.1, by omega⟩, b))
  else blkWC0 σ β u

private def blkWOutFlag (σ β u : ℕ) (n : Fin (2 ^ (2 * σ + 1))) :
    BlkIntVar σ β ⊕ Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) :=
  blkWOutBit σ β u n ⟨0, by omega⟩

private def blkWOutDig (p σ β u : ℕ) (n : Fin (2 ^ (2 * σ + 1))) (b : Fin σ) :
    BlkIntVar σ β ⊕ Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) :=
  if hb : p * σ + b.1 < u then
    blkWOutBit σ β u n ⟨p * σ + b.1 + 1, by omega⟩
  else blkWC0 σ β u

private def blkWInExt (σ β u : ℕ) (i : Fin (2 ^ (2 * σ + 1))) (b : Fin (u + 1)) :
    BlkIntVar σ β ⊕ Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) :=
  if hi : i.1 < 2 ^ (2 * σ) then
    Sum.inr (finProdFinEquiv (⟨i.1, by omega⟩, b))
  else blkWC0 σ β u

private def blkWRealKey (p σ β u : ℕ) (n : Fin (2 ^ (2 * σ + 1))) (b : Fin ((2 * σ + 1) + σ)) :
    BlkIntVar σ β ⊕ Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) :=
  if hb : b.1 < 2 * σ + 1 then blkWG σ β u n ⟨b.1, hb⟩
  else blkWOutDig p σ β u n ⟨b.1 - (2 * σ + 1), by omega⟩

private def blockRadixModNet (k : Type) [Field k] (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (N_tag : TensorNet k (2 ^ (2 * σ + 1) * ((2 * σ + 1) + 2 * (u + 1))))
    (hTtriv : N_tag.isTrivalent) :
    AbstractModNet k ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1))
      (BlkIntVar σ β) (BlkMod σ β) where
  arity
    | Sum.inl (Sum.inl ()) => 2 ^ (2 * σ + 1) * ((2 * σ + 1) + 2 * (u + 1))
    | Sum.inl (Sum.inr ()) => 1
    | Sum.inr (Sum.inl (Sum.inl ())) => 1
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => 1
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl _)))) => 2 * ((2 * σ + 1) + σ) + 1
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => 3
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => 3
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))) => 4
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))) => 1
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl _)))) => 1
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl _))))) => 2 * (2 * σ + 1) + 1
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => 3
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) => 3
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))))) => 4
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2 * σ + 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => 2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => 2 * σ + 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) => 3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))))) => 3
  net
    | Sum.inl (Sum.inl ()) => N_tag
    | Sum.inl (Sum.inr ()) => pinNet k false
    | Sum.inr (Sum.inl (Sum.inl ())) => pinNet k false
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => pinNet k false
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl _)))) => ltGateNet k ((2 * σ + 1) + σ)
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) =>
        pred3Net k (fun s f l => !(s && f) || l)
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) =>
        gate3Net k (· || ·)
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))) => muxBitNet k
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))) => pinNet k false
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl _)))) => pinNet k false
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl _))))) => ltGateNet k (2 * σ + 1)
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) =>
        pred3Net k (fun s f l => !(s && !f) || l)
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) =>
        gate3Net k (fun s f => s || !f)
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))))) => muxBitNet k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => eqGateNet k σ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) =>
        pred3Net k (fun f1 f0 eq => !f1 || (f0 && eq))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) =>
        pred2Net k (fun f0 f1 => f0 || !f1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => ltGateNet k σ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) =>
        gate3Net k (fun f0 fl => f0 && !fl)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))))) =>
        pred3Net k (fun nd f1 lt => !(nd && f1) || lt)
  triv m := by
    rcases m with (⟨⟩ | ⟨⟩) | (⟨⟩ | _ | _ | _ | _ | _) | (⟨⟩ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _)
    · exact hTtriv
    · exact primNet_isTrivalent 1 (by omega) _
    · exact primNet_isTrivalent 1 (by omega) _
    · exact primNet_isTrivalent 1 (by omega) _
    · exact ltGateNet_isTrivalent k ((2 * σ + 1) + σ)
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact muxBitNet_isTrivalent k
    · exact primNet_isTrivalent 1 (by omega) _
    · exact primNet_isTrivalent 1 (by omega) _
    · exact ltGateNet_isTrivalent k (2 * σ + 1)
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
    · exact muxBitNet_isTrivalent k
    · exact eqGateNet_isTrivalent k σ
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 2 (by omega) _
    · exact ltGateNet_isTrivalent k σ
    · exact primNet_isTrivalent 3 (by omega) _
    · exact primNet_isTrivalent 3 (by omega) _
  wire
    | Sum.inl (Sum.inl ()), q =>
        let ib := finProdFinEquiv.symm q
        if hb1 : ib.2.1 < 2 * σ + 1 then blkWG σ β u ib.1 ⟨ib.2.1, hb1⟩
        else if hb2 : ib.2.1 < (2 * σ + 1) + (u + 1) then
          blkWOutBit σ β u ib.1 ⟨ib.2.1 - (2 * σ + 1), by omega⟩
        else blkWInExt σ β u ib.1 ⟨ib.2.1 - ((2 * σ + 1) + (u + 1)), by omega⟩
    | Sum.inl (Sum.inr ()), _ => blkWC0 σ β u
    | Sum.inr (Sum.inl (Sum.inl ())), _ => Sum.inl (Sum.inr (Sum.inl (Sum.inl 0)))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl b))), _ =>
        Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (0, b)))))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl n)))), q =>
        if hq1 : q.1 < (2 * σ + 1) + σ then
          Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨q.1, hq1⟩)))))
        else if hq2 : q.1 < 2 * ((2 * σ + 1) + σ) then
          blkWRealKey p σ β u n ⟨q.1 - ((2 * σ + 1) + σ), by omega⟩
        else Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))), ⟨0, _⟩ =>
        Sum.inl (Sum.inr (Sum.inl (Sum.inl n.castSucc)))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))), ⟨1, _⟩ => blkWOutFlag σ β u n
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))), ⟨2, _⟩ =>
        Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))), ⟨0, _⟩ =>
        Sum.inl (Sum.inr (Sum.inl (Sum.inl n.castSucc)))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))), ⟨1, _⟩ =>
        blkWOutFlag σ β u n
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))), ⟨2, _⟩ =>
        Sum.inl (Sum.inr (Sum.inl (Sum.inl n.succ)))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b))))))), ⟨0, _⟩ =>
        blkWOutFlag σ β u n
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b))))))), ⟨1, _⟩ =>
        blkWRealKey p σ β u n b
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b))))))), ⟨2, _⟩ =>
        Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, b)))))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b))))))), ⟨3, _⟩ =>
        Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.succ, b)))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))), _ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl 0))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl b)))), _ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (0, b))))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl n))))), q =>
        if hq1 : q.1 < 2 * σ + 1 then
          Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨q.1, hq1⟩))))))
        else if hq2 : q.1 < 2 * (2 * σ + 1) then
          blkWG σ β u n ⟨q.1 - (2 * σ + 1), by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))), ⟨0, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl n.castSucc))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))), ⟨1, _⟩ =>
        blkWOutFlag σ β u n
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))), ⟨2, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))))), ⟨0, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl n.castSucc))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))))), ⟨1, _⟩ =>
        blkWOutFlag σ β u n
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))))), ⟨2, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inl n.succ))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b)))))))), ⟨0, _⟩ =>
        blkWOutFlag σ β u n
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b)))))))), ⟨1, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, b))))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b)))))))), ⟨2, _⟩ =>
        blkWG σ β u n b
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b)))))))), ⟨3, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.succ, b))))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, j)))), r =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hlt1 : q.1 * β + j.1 < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt q.2 (show j.1 < β by omega); omega
        have hlt2 : q.1 * β + (j.1 + 1) < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt q.2 (show j.1 + 1 < β by omega); omega
        if hr1 : r.1 < σ then blkWOutDig p σ β u ⟨q.1 * β + j.1, hlt1⟩ ⟨r.1, hr1⟩
        else if hr2 : r.1 < 2 * σ then blkWOutDig p σ β u ⟨q.1 * β + (j.1 + 1), hlt2⟩ ⟨r.1 - σ, by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, j)))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, j))))), ⟨0, _⟩ =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hlt2 : q.1 * β + (j.1 + 1) < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt q.2 (show j.1 + 1 < β by omega); omega
        blkWOutFlag σ β u ⟨q.1 * β + (j.1 + 1), hlt2⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, j))))), ⟨1, _⟩ =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hlt1 : q.1 * β + j.1 < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt q.2 (show j.1 < β by omega); omega
        blkWOutFlag σ β u ⟨q.1 * β + j.1, hlt1⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, j))))), ⟨2, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, j)))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))), ⟨0, _⟩ =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hlt1 : q.1 * β < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)
          omega
        blkWOutFlag σ β u ⟨q.1 * β, hlt1⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))), ⟨1, _⟩ =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hlt2 : (q.1 + 1) * β < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt (show q.1 + 1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)
          omega
        blkWOutFlag σ β u ⟨(q.1 + 1) * β, hlt2⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))))), r =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hlt1 : q.1 * β < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)
          omega
        have hlt2 : (q.1 + 1) * β < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt (show q.1 + 1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)
          omega
        if hr1 : r.1 < σ then blkWOutDig p σ β u ⟨q.1 * β, hlt1⟩ ⟨r.1, hr1⟩
        else if hr2 : r.1 < 2 * σ then blkWOutDig p σ β u ⟨(q.1 + 1) * β, hlt2⟩ ⟨r.1 - σ, by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩)))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))), ⟨0, _⟩ =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hlt1 : q.1 * β < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)
          omega
        blkWOutFlag σ β u ⟨q.1 * β, hlt1⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))), ⟨1, _⟩ =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hltl : q.1 * β + (β - 1) < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show β - 1 < β by omega)
          omega
        blkWOutFlag σ β u ⟨q.1 * β + (β - 1), hltl⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))))), ⟨2, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨1, by omega⟩)))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))), ⟨0, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨1, by omega⟩)))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))), ⟨1, _⟩ =>
        have hgeom := blk_geom hβ hβ_dvd hβ_le
        have hlt2 : (q.1 + 1) * β < 2 ^ (2 * σ + 1) := by
          have := mul_add_lt_mul_of_lt (show q.1 + 1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)
          omega
        blkWOutFlag σ β u ⟨(q.1 + 1) * β, hlt2⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))))), ⟨2, _⟩ =>
        Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩)))))

private def blkOutFull {σ β u : ℕ}
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (n : Fin (2 ^ (2 * σ + 1))) : Slot u :=
  if hn : n.1 < 2 ^ (2 * σ) + 2 ^ σ * β then
    decodeRightTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x ⟨n.1, hn⟩
  else (false, fun _ => false)

private lemma blkWOutBit_eval {σ β u : ℕ}
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false)
    (n : Fin (2 ^ (2 * σ + 1))) (b : Fin (u + 1)) :
    Sum.elim assign x (blkWOutBit σ β u n b) = slotBit (blkOutFull x n) b := by
  unfold blkWOutBit blkOutFull
  by_cases hn : n.1 < 2 ^ (2 * σ) + 2 ^ σ * β
  · simp only [hn, ↓reduceDIte, Sum.elim_inr]
    exact (decodeRightTape_slotBit (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x ⟨n.1, hn⟩ b).symm
  · simp only [hn, ↓reduceDIte, blkWC0, Sum.elim_inl, hc0]
    by_cases hb : b.1 = 0 <;> simp [slotBit, hb]

private lemma blkWOutFlag_eval {σ β u : ℕ}
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false)
    (n : Fin (2 ^ (2 * σ + 1))) :
    Sum.elim assign x (blkWOutFlag σ β u n) = (blkOutFull x n).1 := by
  unfold blkWOutFlag; rw [blkWOutBit_eval assign x hc0 n ⟨0, by omega⟩]; simp [slotBit]

private lemma blkWOutDig_eval {p σ β u : ℕ}
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false)
    (n : Fin (2 ^ (2 * σ + 1))) :
    (fun b : Fin σ => Sum.elim assign x (blkWOutDig p σ β u n b)) =
      recDigit p σ u (blkOutFull x n).2 := by
  funext b; unfold blkWOutDig recDigit
  by_cases hb : p * σ + b.1 < u
  · simp only [hb, ↓reduceDIte, blkWOutBit_eval assign x hc0 n ⟨p * σ + b.1 + 1, by omega⟩, slotBit]
    simp
  · simp only [hb, ↓reduceDIte, blkWC0, Sum.elim_inl, hc0]

private lemma blkWInExt_eval {σ β u : ℕ}
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false)
    (i : Fin (2 ^ (2 * σ + 1))) (b : Fin (u + 1)) :
    Sum.elim assign x (blkWInExt σ β u i b) =
      slotBit (blkExtIn (decodeLeftTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x) i) b := by
  unfold blkWInExt blkExtIn
  by_cases hi : i.1 < 2 ^ (2 * σ)
  · simp only [hi, ↓reduceDIte, Sum.elim_inr]
    exact (decodeLeftTape_slotBit (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x ⟨i.1, hi⟩ b).symm
  · simp only [hi, ↓reduceDIte, blkWC0, Sum.elim_inl, hc0]
    by_cases hb : b.1 = 0 <;> simp [slotBit, hb]

private lemma blkWRealKey_eval {p σ β u : ℕ}
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false)
    (n : Fin (2 ^ (2 * σ + 1))) :
    (fun b : Fin ((2 * σ + 1) + σ) => Sum.elim assign x (blkWRealKey p σ β u n b)) =
      Fin.append (fun b : Fin (2 * σ + 1) => assign (Sum.inl (Sum.inr (n, b))))
        (recDigit p σ u (blkOutFull x n).2) := by
  funext b; unfold blkWRealKey
  by_cases hb : b.1 < 2 * σ + 1
  · simp only [hb, ↓reduceDIte, blkWG, Sum.elim_inl]
    have hEq : b = Fin.castAdd σ ⟨b.1, hb⟩ := Fin.ext rfl
    conv_rhs => rw [hEq, Fin.append_left]
  · simp only [hb, ↓reduceDIte]
    let c : Fin σ := ⟨b.1 - (2 * σ + 1), by omega⟩
    have hEq : b = Fin.natAdd (2 * σ + 1) c := Fin.ext (by simp [c]; omega)
    conv_rhs => rw [hEq, Fin.append_right]
    exact congrFun (blkWOutDig_eval assign x hc0 n) c

private lemma blkMod_prod_tag (k : Type) [Field k] (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (N_tag : TensorNet k (2 ^ (2 * σ + 1) * ((2 * σ + 1) + 2 * (u + 1))))
    (hTtriv : N_tag.isTrivalent) (hTeval : N_tag.eval = tagFun k (2 * σ + 1) (u + 1))
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false) :
    (∏ m : Unit ⊕ Unit,
      ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).net (Sum.inl m)).eval
        (fun q => Sum.elim assign x
          ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).wire (Sum.inl m) q))) =
    if Function.Bijective (fun n : Fin (2 ^ (2 * σ + 1)) =>
        (⟨bitsToNat (fun b : Fin (2 * σ + 1) => assign (Sum.inl (Sum.inr (n, b)))), bitsToNat_lt _⟩ :
          Fin (2 ^ (2 * σ + 1)))) ∧
      ∀ n : Fin (2 ^ (2 * σ + 1)),
        blkOutFull x n = blkExtIn (decodeLeftTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x)
          ⟨bitsToNat (fun b : Fin (2 * σ + 1) => assign (Sum.inl (Sum.inr (n, b)))), bitsToNat_lt _⟩
    then 1 else 0 := by
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, blockRadixModNet, hTeval,
    pinNet, primNet_eval, blkWC0, Sum.elim_inl, hc0, beq_self_eq_true, boolInd, mul_one]
  let f : Fin (2 ^ (2 * σ + 1) * ((2 * σ + 1) + 2 * (u + 1))) → Bool := fun q =>
    Sum.elim assign x (
      let ib := finProdFinEquiv.symm q
      if hb1 : ib.2.1 < 2 * σ + 1 then blkWG σ β u ib.1 ⟨ib.2.1, hb1⟩
      else if hb2 : ib.2.1 < (2 * σ + 1) + (u + 1) then
        blkWOutBit σ β u ib.1 ⟨ib.2.1 - (2 * σ + 1), by omega⟩
      else blkWInExt σ β u ib.1 ⟨ib.2.1 - ((2 * σ + 1) + (u + 1)), by omega⟩)
  change tagFun k (2 * σ + 1) (u + 1) f = _
  unfold tagFun; dsimp only; refine ite_one_zero_congr ?_
  have h1 : ∀ n : Fin (2 ^ (2 * σ + 1)),
      (fun b : Fin (2 * σ + 1) => f (finProdFinEquiv (n, (⟨b.1, by omega⟩ : Fin ((2 * σ + 1) + 2 * (u + 1)))))) =
      fun b => assign (Sum.inl (Sum.inr (n, b))) := fun n => funext fun b => by
    dsimp only [f]; simp only [Equiv.symm_apply_apply, b.2, ↓reduceDIte, blkWG, Sum.elim_inl]
  have h2 : ∀ n : Fin (2 ^ (2 * σ + 1)),
      (fun b : Fin (u + 1) => f (finProdFinEquiv (n, (⟨(2 * σ + 1) + b.1, by omega⟩ : Fin ((2 * σ + 1) + 2 * (u + 1)))))) =
      slotBit (blkOutFull x n) := fun n => funext fun b => by
    dsimp only [f]
    simp only [Equiv.symm_apply_apply, show ¬ ((2 * σ + 1) + b.1 < 2 * σ + 1) by omega,
      show (2 * σ + 1) + b.1 < (2 * σ + 1) + (u + 1) by omega, ↓reduceDIte]
    have hsub : (⟨(2 * σ + 1) + b.1 - (2 * σ + 1), by omega⟩ : Fin (u + 1)) = b :=
      Fin.ext (by dsimp only; omega)
    rw [hsub]; exact blkWOutBit_eval assign x hc0 n b
  have h3 : ∀ i : Fin (2 ^ (2 * σ + 1)),
      (fun b : Fin (u + 1) => f (finProdFinEquiv (i, (⟨(2 * σ + 1) + (u + 1) + b.1, by omega⟩ : Fin ((2 * σ + 1) + 2 * (u + 1)))))) =
      slotBit (blkExtIn (decodeLeftTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x) i) := fun i => funext fun b => by
    dsimp only [f]
    simp only [Equiv.symm_apply_apply, show ¬ ((2 * σ + 1) + (u + 1) + b.1 < 2 * σ + 1) by omega,
      show ¬ ((2 * σ + 1) + (u + 1) + b.1 < (2 * σ + 1) + (u + 1)) by omega, ↓reduceDIte]
    have hsub : (⟨(2 * σ + 1) + (u + 1) + b.1 - ((2 * σ + 1) + (u + 1)), by omega⟩ : Fin (u + 1)) = b :=
      Fin.ext (by dsimp only; omega)
    rw [hsub]; exact blkWInExt_eval assign x hc0 i b
  simp_rw [h1, h2, h3]
  exact ⟨fun ⟨hb, hp⟩ => ⟨hb, fun n => (slotBit_injective (hp n)).symm⟩,
    fun ⟨hb, hp⟩ => ⟨hb, fun n => congrArg slotBit (hp n).symm⟩⟩

private lemma blkMod_prod_real (k : Type) [Field k] (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (N_tag : TensorNet k (2 ^ (2 * σ + 1) * ((2 * σ + 1) + 2 * (u + 1))))
    (hTtriv : N_tag.isTrivalent)
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false) :
    let B₂ := 2 ^ (2 * σ + 1)
    let gBits (n : Fin B₂) (b : Fin (2 * σ + 1)) := assign (Sum.inl (Sum.inr (n, b)))
    let rKey (n : Fin B₂) := Fin.append (gBits n) (recDigit p σ u (blkOutFull x n).2)
    let sR (j : Fin (B₂ + 1)) := assign (Sum.inr (Sum.inl (Sum.inl j)))
    let lR (j : Fin (B₂ + 1)) (b : Fin ((2 * σ + 1) + σ)) := assign (Sum.inr (Sum.inl (Sum.inr (Sum.inl (j, b)))))
    let ltR (n : Fin B₂) := assign (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))
    (∏ m : Unit ⊕ Fin ((2 * σ + 1) + σ) ⊕ Fin B₂ ⊕ Fin B₂ ⊕ Fin B₂ ⊕ (Fin B₂ × Fin ((2 * σ + 1) + σ)),
      ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).net (Sum.inr (Sum.inl m))).eval
        (fun q => Sum.elim assign x
          ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).wire (Sum.inr (Sum.inl m)) q))) =
    if sR 0 = false ∧ (lR 0 = fun _ => false) ∧
       (∀ n : Fin B₂, ltR n = decide (bitsToNat (lR n.castSucc) < bitsToNat (rKey n))) ∧
       (∀ n : Fin B₂, sR n.castSucc = true → (blkOutFull x n).1 = true →
         bitsToNat (lR n.castSucc) < bitsToNat (rKey n)) ∧
       (∀ n : Fin B₂, sR n.succ = (sR n.castSucc || (blkOutFull x n).1)) ∧
       (∀ n : Fin B₂, lR n.succ = if (blkOutFull x n).1 then rKey n else lR n.castSucc)
    then 1 else 0 := by
  dsimp only
  let B₂ := 2 ^ (2 * σ + 1)
  let gBits (n : Fin B₂) (b : Fin (2 * σ + 1)) := assign (Sum.inl (Sum.inr (n, b)))
  let rKey (n : Fin B₂) := Fin.append (gBits n) (recDigit p σ u (blkOutFull x n).2)
  let sR (j : Fin (B₂ + 1)) := assign (Sum.inr (Sum.inl (Sum.inl j)))
  let lR (j : Fin (B₂ + 1)) (b : Fin ((2 * σ + 1) + σ)) := assign (Sum.inr (Sum.inl (Sum.inr (Sum.inl (j, b)))))
  let ltR (n : Fin B₂) := assign (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, blockRadixModNet,
    pinNet, pred3Net, gate3Net, muxBitNet_eval_boolInd, ltGateNet_eval, primNet_eval, Sum.elim_inl]
  simp only [prod_boolInd, prod_ite_one_zero]
  rw [boolInd_eq_ite]
  rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
  refine ite_one_zero_congr ?_
  have hlt_eq : ∀ n : Fin B₂,
      (Sum.elim assign x (
        if hq1 : 2 * ((2 * σ + 1) + σ) < (2 * σ + 1) + σ then
          Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨2 * ((2 * σ + 1) + σ), hq1⟩)))))
        else if hq2 : 2 * ((2 * σ + 1) + σ) < 2 * ((2 * σ + 1) + σ) then
          blkWRealKey p σ β u n ⟨2 * ((2 * σ + 1) + σ) - ((2 * σ + 1) + σ), by omega⟩
        else Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))) =
        decide (bitsToNat (fun i : Fin ((2 * σ + 1) + σ) => Sum.elim assign x (
            if hq1 : i.1 < (2 * σ + 1) + σ then Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨i.1, hq1⟩)))))
            else if hq2 : i.1 < 2 * ((2 * σ + 1) + σ) then blkWRealKey p σ β u n ⟨i.1 - ((2 * σ + 1) + σ), by omega⟩
            else Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))) <
          bitsToNat (fun i : Fin ((2 * σ + 1) + σ) => Sum.elim assign x (
            if hq1 : ((2 * σ + 1) + σ) + i.1 < (2 * σ + 1) + σ then
              Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨((2 * σ + 1) + σ) + i.1, hq1⟩)))))
            else if hq2 : ((2 * σ + 1) + σ) + i.1 < 2 * ((2 * σ + 1) + σ) then
              blkWRealKey p σ β u n ⟨((2 * σ + 1) + σ) + i.1 - ((2 * σ + 1) + σ), by omega⟩
            else Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))))) ↔
      (ltR n = decide (bitsToNat (lR n.castSucc) < bitsToNat (rKey n))) := by
    intro n
    have hA : (fun i : Fin ((2 * σ + 1) + σ) => Sum.elim assign x (
        if hq1 : i.1 < (2 * σ + 1) + σ then Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨i.1, hq1⟩)))))
        else if hq2 : i.1 < 2 * ((2 * σ + 1) + σ) then blkWRealKey p σ β u n ⟨i.1 - ((2 * σ + 1) + σ), by omega⟩
        else Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))) = lR n.castSucc :=
      funext fun i => by simp [i.2, lR]
    have hB : (fun i : Fin ((2 * σ + 1) + σ) => Sum.elim assign x (
        if hq1 : ((2 * σ + 1) + σ) + i.1 < (2 * σ + 1) + σ then
          Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨((2 * σ + 1) + σ) + i.1, hq1⟩)))))
        else if hq2 : ((2 * σ + 1) + σ) + i.1 < 2 * ((2 * σ + 1) + σ) then
          blkWRealKey p σ β u n ⟨((2 * σ + 1) + σ) + i.1 - ((2 * σ + 1) + σ), by omega⟩
        else Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))) = rKey n := by
      dsimp only [rKey, gBits]
      rw [← blkWRealKey_eval assign x hc0 n]; funext i
      simp only [show ¬ (((2 * σ + 1) + σ) + i.1 < (2 * σ + 1) + σ) by omega,
        show ((2 * σ + 1) + σ) + i.1 < 2 * ((2 * σ + 1) + σ) by omega, ↓reduceDIte]
      have hsub : (⟨((2 * σ + 1) + σ) + i.1 - ((2 * σ + 1) + σ), by omega⟩ : Fin ((2 * σ + 1) + σ)) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hsub]
    rw [hA, hB]; simp [ltR, show ¬ (2 * ((2 * σ + 1) + σ) < (2 * σ + 1) + σ) by omega]
  constructor
  · rintro ⟨h0, hl0, hlt, hchk, hs, hmux⟩
    have hlt' : ∀ n : Fin B₂, ltR n = decide (bitsToNat (lR n.castSucc) < bitsToNat (rKey n)) :=
      fun n => (hlt_eq n).mp (hlt n)
    refine ⟨beq_iff_eq.mp h0, funext fun b => beq_iff_eq.mp (hl0 b), hlt', fun n hsn hfn => ?_,
      fun n => by have h := beq_iff_eq.mp (hs n); rwa [blkWOutFlag_eval assign x hc0 n] at h,
      fun n => funext fun b => ?_⟩
    · have hc := hchk n
      rw [blkWOutFlag_eval assign x hc0 n] at hc
      change (!(sR n.castSucc && (blkOutFull x n).1) || ltR n) = true at hc
      change sR n.castSucc = true at hsn
      rw [hsn, hfn, hlt' n] at hc; simpa using hc
    · have hm := beq_iff_eq.mp (hmux (n, b))
      rw [blkWOutFlag_eval assign x hc0 n, congrFun (blkWRealKey_eval assign x hc0 n) b] at hm
      cases hf' : (blkOutFull x n).1 <;> simpa [hf', lR, rKey, gBits] using hm
  · rintro ⟨h0, hl0, hlt, hchk, hs, hmux⟩
    refine ⟨beq_iff_eq.mpr h0, fun b => beq_iff_eq.mpr (congrFun hl0 b),
      fun n => (hlt_eq n).mpr (hlt n), fun n => ?_,
      fun n => by rw [blkWOutFlag_eval assign x hc0 n]; exact beq_iff_eq.mpr (hs n),
      fun ⟨n, b⟩ => ?_⟩
    · rw [blkWOutFlag_eval assign x hc0 n]
      change (!(sR n.castSucc && (blkOutFull x n).1) || ltR n) = true
      have hltn : ltR n = decide (bitsToNat (lR n.castSucc) < bitsToNat (rKey n)) := hlt n
      cases hs' : sR n.castSucc <;> cases hf' : (blkOutFull x n).1 <;> simp [hltn]
      exact hchk n hs' hf'
    · rw [blkWOutFlag_eval assign x hc0 n, congrFun (blkWRealKey_eval assign x hc0 n) b]
      have hm := congrFun (hmux n) b
      apply beq_iff_eq.mpr
      cases hf' : (blkOutFull x n).1 <;> simpa [hf', lR, rKey, gBits] using hm

private lemma blkMod_prod_dum (k : Type) [Field k] (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (N_tag : TensorNet k (2 ^ (2 * σ + 1) * ((2 * σ + 1) + 2 * (u + 1))))
    (hTtriv : N_tag.isTrivalent)
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false) :
    let B₂ := 2 ^ (2 * σ + 1)
    let gBits (n : Fin B₂) (b : Fin (2 * σ + 1)) := assign (Sum.inl (Sum.inr (n, b)))
    let sD (j : Fin (B₂ + 1)) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inl j))))
    let lD (j : Fin (B₂ + 1)) (b : Fin (2 * σ + 1)) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (j, b))))))
    let ltD (n : Fin B₂) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))
    (∏ m : Unit ⊕ Fin (2 * σ + 1) ⊕ Fin B₂ ⊕ Fin B₂ ⊕ Fin B₂ ⊕ (Fin B₂ × Fin (2 * σ + 1)),
      ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).net (Sum.inr (Sum.inr (Sum.inl m)))).eval
        (fun q => Sum.elim assign x
          ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).wire (Sum.inr (Sum.inr (Sum.inl m))) q))) =
    if sD 0 = false ∧ (lD 0 = fun _ => false) ∧
       (∀ n : Fin B₂, ltD n = decide (bitsToNat (lD n.castSucc) < bitsToNat (gBits n))) ∧
       (∀ n : Fin B₂, sD n.castSucc = true → (!(blkOutFull x n).1) = true →
         bitsToNat (lD n.castSucc) < bitsToNat (gBits n)) ∧
       (∀ n : Fin B₂, sD n.succ = (sD n.castSucc || !(blkOutFull x n).1)) ∧
       (∀ n : Fin B₂, lD n.succ = if !(blkOutFull x n).1 then gBits n else lD n.castSucc)
    then 1 else 0 := by
  dsimp only
  let B₂ := 2 ^ (2 * σ + 1)
  let gBits (n : Fin B₂) (b : Fin (2 * σ + 1)) := assign (Sum.inl (Sum.inr (n, b)))
  let sD (j : Fin (B₂ + 1)) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inl j))))
  let lD (j : Fin (B₂ + 1)) (b : Fin (2 * σ + 1)) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (j, b))))))
  let ltD (n : Fin B₂) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, blockRadixModNet,
    pinNet, pred3Net, gate3Net, muxBitNet_eval_boolInd, ltGateNet_eval, primNet_eval, Sum.elim_inl]
  simp only [prod_boolInd, prod_ite_one_zero]
  rw [boolInd_eq_ite]
  rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
  refine ite_one_zero_congr ?_
  have hlt_eq : ∀ n : Fin B₂,
      (Sum.elim assign x (
        if hq1 : 2 * (2 * σ + 1) < 2 * σ + 1 then
          Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨2 * (2 * σ + 1), hq1⟩))))))
        else if hq2 : 2 * (2 * σ + 1) < 2 * (2 * σ + 1) then
          blkWG σ β u n ⟨2 * (2 * σ + 1) - (2 * σ + 1), by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))) =
        decide (bitsToNat (fun i : Fin (2 * σ + 1) => Sum.elim assign x (
            if hq1 : i.1 < 2 * σ + 1 then
              Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨i.1, hq1⟩))))))
            else if hq2 : i.1 < 2 * (2 * σ + 1) then blkWG σ β u n ⟨i.1 - (2 * σ + 1), by omega⟩
            else Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))))) <
          bitsToNat (fun i : Fin (2 * σ + 1) => Sum.elim assign x (
            if hq1 : (2 * σ + 1) + i.1 < 2 * σ + 1 then
              Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨(2 * σ + 1) + i.1, hq1⟩))))))
            else if hq2 : (2 * σ + 1) + i.1 < 2 * (2 * σ + 1) then
              blkWG σ β u n ⟨(2 * σ + 1) + i.1 - (2 * σ + 1), by omega⟩
            else Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))))))) ↔
      (ltD n = decide (bitsToNat (lD n.castSucc) < bitsToNat (gBits n))) := by
    intro n
    have hA : (fun i : Fin (2 * σ + 1) => Sum.elim assign x (
        if hq1 : i.1 < 2 * σ + 1 then
          Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨i.1, hq1⟩))))))
        else if hq2 : i.1 < 2 * (2 * σ + 1) then blkWG σ β u n ⟨i.1 - (2 * σ + 1), by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))))) = lD n.castSucc :=
      funext fun i => by simp [i.2, lD]
    have hB : (fun i : Fin (2 * σ + 1) => Sum.elim assign x (
        if hq1 : (2 * σ + 1) + i.1 < 2 * σ + 1 then
          Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (n.castSucc, ⟨(2 * σ + 1) + i.1, hq1⟩))))))
        else if hq2 : (2 * σ + 1) + i.1 < 2 * (2 * σ + 1) then
          blkWG σ β u n ⟨(2 * σ + 1) + i.1 - (2 * σ + 1), by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))))) = gBits n :=
      funext fun i => by
        simp only [show ¬ ((2 * σ + 1) + i.1 < 2 * σ + 1) by omega,
          show (2 * σ + 1) + i.1 < 2 * (2 * σ + 1) by omega, ↓reduceDIte, blkWG, Sum.elim_inl]
        have hsub : (⟨(2 * σ + 1) + i.1 - (2 * σ + 1), by omega⟩ : Fin (2 * σ + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hsub]
    rw [hA, hB]; simp [ltD, show ¬ (2 * (2 * σ + 1) < 2 * σ + 1) by omega]
  constructor
  · rintro ⟨h0, hl0, hlt, hchk, hs, hmux⟩
    have hlt' : ∀ n : Fin B₂, ltD n = decide (bitsToNat (lD n.castSucc) < bitsToNat (gBits n)) :=
      fun n => (hlt_eq n).mp (hlt n)
    refine ⟨beq_iff_eq.mp h0, funext fun b => beq_iff_eq.mp (hl0 b), hlt', fun n hsn hfn => ?_,
      fun n => by have h := beq_iff_eq.mp (hs n); rwa [blkWOutFlag_eval assign x hc0 n] at h,
      fun n => funext fun b => ?_⟩
    · have hc := hchk n
      rw [blkWOutFlag_eval assign x hc0 n] at hc
      change (!(sD n.castSucc && !(blkOutFull x n).1) || ltD n) = true at hc
      change sD n.castSucc = true at hsn
      rw [hsn, hfn, hlt' n] at hc; simpa using hc
    · have hm := beq_iff_eq.mp (hmux (n, b))
      rw [blkWOutFlag_eval assign x hc0 n] at hm
      cases hf' : (blkOutFull x n).1 <;> simpa [hf', lD, blkWG, gBits] using hm
  · rintro ⟨h0, hl0, hlt, hchk, hs, hmux⟩
    refine ⟨beq_iff_eq.mpr h0, fun b => beq_iff_eq.mpr (congrFun hl0 b),
      fun n => (hlt_eq n).mpr (hlt n), fun n => ?_,
      fun n => by rw [blkWOutFlag_eval assign x hc0 n]; exact beq_iff_eq.mpr (hs n),
      fun ⟨n, b⟩ => ?_⟩
    · rw [blkWOutFlag_eval assign x hc0 n]
      change (!(sD n.castSucc && !(blkOutFull x n).1) || ltD n) = true
      have hltn : ltD n = decide (bitsToNat (lD n.castSucc) < bitsToNat (gBits n)) := hlt n
      cases hs' : sD n.castSucc <;> cases hf' : (blkOutFull x n).1 <;> simp [hltn]
      exact hchk n hs' (by simp [hf'])
    · rw [blkWOutFlag_eval assign x hc0 n]
      have hm := congrFun (hmux n) b
      apply beq_iff_eq.mpr
      cases hf' : (blkOutFull x n).1 <;> simpa [hf', lD, blkWG, gBits] using hm

private lemma blkMod_prod_pack (k : Type) [Field k] (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (N_tag : TensorNet k (2 ^ (2 * σ + 1) * ((2 * σ + 1) + 2 * (u + 1))))
    (hTtriv : N_tag.isTrivalent)
    (assign : BlkIntVar σ β → Bool)
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hc0 : assign (Sum.inl (Sum.inl ())) = false) :
    let B₂ := 2 ^ (2 * σ + 1)
    let P := 2 ^ (2 * σ) / β + 2 ^ σ
    let eq3 (qj : Fin P × Fin (β - 1)) := assign (Sum.inr (Sum.inr (Sum.inr (Sum.inl qj))))
    let lt5 (q : Fin (P - 1)) := assign (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩)))))
    let nd5 (q : Fin (P - 1)) := assign (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨1, by omega⟩)))))
    (∏ m : (Fin P × Fin (β - 1)) ⊕ (Fin P × Fin (β - 1)) ⊕
        Fin (P - 1) ⊕ Fin (P - 1) ⊕ Fin (P - 1) ⊕ Fin (P - 1),
      ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).net (Sum.inr (Sum.inr (Sum.inr m)))).eval
        (fun q => Sum.elim assign x
          ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).wire (Sum.inr (Sum.inr (Sum.inr m))) q))) =
    if (∀ qj : Fin P × Fin (β - 1),
          let n0 : Fin B₂ := ⟨qj.1.1 * β + qj.2.1, blk_pack_lt hβ hβ_dvd hβ_le qj.1.2 (by omega)⟩
          let n1 : Fin B₂ := ⟨qj.1.1 * β + (qj.2.1 + 1), blk_pack_lt hβ hβ_dvd hβ_le qj.1.2 (by omega)⟩
          eq3 qj = decide (recDigit p σ u (blkOutFull x n0).2 = recDigit p σ u (blkOutFull x n1).2)) ∧
       (∀ (q : Fin P) (j : ℕ), j + 1 < β → ∀ (h1 : q.1 * β + j < B₂) (h2 : q.1 * β + (j + 1) < B₂),
          (blkOutFull x ⟨q.1 * β + (j + 1), h2⟩).1 = true →
          (blkOutFull x ⟨q.1 * β + j, h1⟩).1 = true ∧
          recDigitNat p σ u (blkOutFull x ⟨q.1 * β + j, h1⟩).2 =
            recDigitNat p σ u (blkOutFull x ⟨q.1 * β + (j + 1), h2⟩).2) ∧
       (∀ (q : ℕ), q + 1 < P → ∀ (h1 : q * β < B₂) (h2 : (q + 1) * β < B₂),
          (blkOutFull x ⟨q * β, h1⟩).1 = false → (blkOutFull x ⟨(q + 1) * β, h2⟩).1 = false) ∧
       (∀ q : Fin (P - 1),
          let n0 : Fin B₂ := ⟨q.1 * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)⟩
          let n1 : Fin B₂ := ⟨(q.1 + 1) * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 + 1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)⟩
          lt5 q = decide (recDigitNat p σ u (blkOutFull x n0).2 < recDigitNat p σ u (blkOutFull x n1).2)) ∧
       (∀ q : Fin (P - 1),
          let n0 : Fin B₂ := ⟨q.1 * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)⟩
          let nl : Fin B₂ := ⟨q.1 * β + (β - 1), blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (by omega)⟩
          nd5 q = ((blkOutFull x n0).1 && !(blkOutFull x nl).1)) ∧
       (∀ (q : ℕ), q + 1 < P →
          ∀ (h1 : q * β < B₂) (hl : q * β + (β - 1) < B₂) (h2 : (q + 1) * β < B₂),
          (blkOutFull x ⟨q * β, h1⟩).1 = true →
          (blkOutFull x ⟨q * β + (β - 1), hl⟩).1 = false →
          (blkOutFull x ⟨(q + 1) * β, h2⟩).1 = true →
          recDigitNat p σ u (blkOutFull x ⟨q * β, h1⟩).2 < recDigitNat p σ u (blkOutFull x ⟨(q + 1) * β, h2⟩).2)
    then 1 else 0 := by
  dsimp only
  let B₂ := 2 ^ (2 * σ + 1)
  let P := 2 ^ (2 * σ) / β + 2 ^ σ
  let eq3 (qj : Fin P × Fin (β - 1)) := assign (Sum.inr (Sum.inr (Sum.inr (Sum.inl qj))))
  let lt5 (q : Fin (P - 1)) := assign (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩)))))
  let nd5 (q : Fin (P - 1)) := assign (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨1, by omega⟩)))))
  simp only [Fintype.prod_sum_type, blockRadixModNet,
    pred2Net, gate3Net, pred3Net, eqGateNet_eval, ltGateNet_eval, primNet_eval, Sum.elim_inl]
  simp only [prod_boolInd, prod_ite_one_zero]
  rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
  refine ite_one_zero_congr ?_
  have heq_s : ∀ qj : Fin P × Fin (β - 1),
      let n0 : Fin B₂ := ⟨qj.1.1 * β + qj.2.1, blk_pack_lt hβ hβ_dvd hβ_le qj.1.2 (by omega)⟩
      let n1 : Fin B₂ := ⟨qj.1.1 * β + (qj.2.1 + 1), blk_pack_lt hβ hβ_dvd hβ_le qj.1.2 (by omega)⟩
      (Sum.elim assign x (
        if hr1 : 2 * σ < σ then blkWOutDig p σ β u n0 ⟨2 * σ, hr1⟩
        else if hr2 : 2 * σ < 2 * σ then blkWOutDig p σ β u n1 ⟨2 * σ - σ, by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl qj))))) =
        decide ((fun i : Fin σ => Sum.elim assign x (
            if hr1 : i.1 < σ then blkWOutDig p σ β u n0 ⟨i.1, hr1⟩
            else if hr2 : i.1 < 2 * σ then blkWOutDig p σ β u n1 ⟨i.1 - σ, by omega⟩
            else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl qj)))))) =
          (fun i : Fin σ => Sum.elim assign x (
            if hr1 : σ + i.1 < σ then blkWOutDig p σ β u n0 ⟨σ + i.1, hr1⟩
            else if hr2 : σ + i.1 < 2 * σ then blkWOutDig p σ β u n1 ⟨σ + i.1 - σ, by omega⟩
            else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl qj)))))))) ↔
      (eq3 qj = decide (recDigit p σ u (blkOutFull x n0).2 = recDigit p σ u (blkOutFull x n1).2)) := by
    intro qj
    let n0 : Fin B₂ := ⟨qj.1.1 * β + qj.2.1, blk_pack_lt hβ hβ_dvd hβ_le qj.1.2 (by omega)⟩
    let n1 : Fin B₂ := ⟨qj.1.1 * β + (qj.2.1 + 1), blk_pack_lt hβ hβ_dvd hβ_le qj.1.2 (by omega)⟩
    have hA : (fun i : Fin σ => Sum.elim assign x (
        if hr1 : i.1 < σ then blkWOutDig p σ β u n0 ⟨i.1, hr1⟩
        else if hr2 : i.1 < 2 * σ then blkWOutDig p σ β u n1 ⟨i.1 - σ, by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl qj)))))) = recDigit p σ u (blkOutFull x n0).2 := by
      rw [← blkWOutDig_eval assign x hc0 n0]; funext i; simp [i.2]
    have hB : (fun i : Fin σ => Sum.elim assign x (
        if hr1 : σ + i.1 < σ then blkWOutDig p σ β u n0 ⟨σ + i.1, hr1⟩
        else if hr2 : σ + i.1 < 2 * σ then blkWOutDig p σ β u n1 ⟨σ + i.1 - σ, by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl qj)))))) = recDigit p σ u (blkOutFull x n1).2 := by
      rw [← blkWOutDig_eval assign x hc0 n1]; funext i
      simp only [show ¬ (σ + i.1 < σ) by omega, show σ + i.1 < 2 * σ by omega, ↓reduceDIte]
      have hsub : (⟨σ + i.1 - σ, by omega⟩ : Fin σ) = i := Fin.ext (by dsimp only; omega)
      rw [hsub]
    dsimp only; rw [hA, hB]; simp [eq3, show ¬ (2 * σ < σ) by omega]; exact Iff.rfl
  have hlt_s : ∀ q : Fin (P - 1),
      let n0 : Fin B₂ := ⟨q.1 * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)⟩
      let n1 : Fin B₂ := ⟨(q.1 + 1) * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 + 1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)⟩
      (Sum.elim assign x (
        if hr1 : 2 * σ < σ then blkWOutDig p σ β u n0 ⟨2 * σ, hr1⟩
        else if hr2 : 2 * σ < 2 * σ then blkWOutDig p σ β u n1 ⟨2 * σ - σ, by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩)))))) =
        decide (bitsToNat (fun i : Fin σ => Sum.elim assign x (
            if hr1 : i.1 < σ then blkWOutDig p σ β u n0 ⟨i.1, hr1⟩
            else if hr2 : i.1 < 2 * σ then blkWOutDig p σ β u n1 ⟨i.1 - σ, by omega⟩
            else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩))))))) <
          bitsToNat (fun i : Fin σ => Sum.elim assign x (
            if hr1 : σ + i.1 < σ then blkWOutDig p σ β u n0 ⟨σ + i.1, hr1⟩
            else if hr2 : σ + i.1 < 2 * σ then blkWOutDig p σ β u n1 ⟨σ + i.1 - σ, by omega⟩
            else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩))))))))) ↔
      (lt5 q = decide (recDigitNat p σ u (blkOutFull x n0).2 < recDigitNat p σ u (blkOutFull x n1).2)) := by
    intro q
    let n0 : Fin B₂ := ⟨q.1 * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)⟩
    let n1 : Fin B₂ := ⟨(q.1 + 1) * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 + 1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)⟩
    have hA : (fun i : Fin σ => Sum.elim assign x (
        if hr1 : i.1 < σ then blkWOutDig p σ β u n0 ⟨i.1, hr1⟩
        else if hr2 : i.1 < 2 * σ then blkWOutDig p σ β u n1 ⟨i.1 - σ, by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩))))))) =
        recDigit p σ u (blkOutFull x n0).2 := by
      rw [← blkWOutDig_eval assign x hc0 n0]; funext i; simp [i.2]
    have hB : (fun i : Fin σ => Sum.elim assign x (
        if hr1 : σ + i.1 < σ then blkWOutDig p σ β u n0 ⟨σ + i.1, hr1⟩
        else if hr2 : σ + i.1 < 2 * σ then blkWOutDig p σ β u n1 ⟨σ + i.1 - σ, by omega⟩
        else Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, ⟨0, by omega⟩))))))) =
        recDigit p σ u (blkOutFull x n1).2 := by
      rw [← blkWOutDig_eval assign x hc0 n1]; funext i
      simp only [show ¬ (σ + i.1 < σ) by omega, show σ + i.1 < 2 * σ by omega, ↓reduceDIte]
      have hsub : (⟨σ + i.1 - σ, by omega⟩ : Fin σ) = i := Fin.ext (by dsimp only; omega)
      rw [hsub]
    dsimp only; rw [hA, hB]; simp [lt5, recDigitNat, show ¬ (2 * σ < σ) by omega]; exact Iff.rfl
  constructor
  · rintro ⟨heq3', hchk3', hchk4', hlt5', hnd5', hchk5'⟩
    have heq3_ok := fun qj => (heq_s qj).mp (heq3' qj)
    have hlt5_ok := fun q => (hlt_s q).mp (hlt5' q)
    have hnd5_ok : ∀ q : Fin (P - 1),
        let n0 : Fin B₂ := ⟨q.1 * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (show 0 < β by omega)⟩
        let nl : Fin B₂ := ⟨q.1 * β + (β - 1), blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by omega) (by omega)⟩
        nd5 q = ((blkOutFull x n0).1 && !(blkOutFull x nl).1) := fun q => by
      have h := beq_iff_eq.mp (hnd5' q)
      rwa [blkWOutFlag_eval assign x hc0, blkWOutFlag_eval assign x hc0] at h
    refine ⟨heq3_ok, fun q j hj h1 h2 h2t => ?_, fun q hq h1 h2 h1f => ?_, hlt5_ok, hnd5_ok,
      fun q hq h1 hl h2 h1t hlf h2t => ?_⟩
    · let qj : Fin P × Fin (β - 1) := (q, ⟨j, by omega⟩)
      have hc := hchk3' qj
      rw [blkWOutFlag_eval assign x hc0, blkWOutFlag_eval assign x hc0] at hc
      change (!(blkOutFull x ⟨q.1 * β + (j + 1), h2⟩).1 ||
        ((blkOutFull x ⟨q.1 * β + j, h1⟩).1 && eq3 qj)) = true at hc
      rw [h2t, heq3_ok qj] at hc
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1, congrArg bitsToNat hc.2⟩
    · have hc := hchk4' ⟨q, by omega⟩
      rw [blkWOutFlag_eval assign x hc0, blkWOutFlag_eval assign x hc0] at hc
      change ((blkOutFull x ⟨q * β, h1⟩).1 || !(blkOutFull x ⟨(q + 1) * β, h2⟩).1) = true at hc
      rw [h1f] at hc; simpa using hc
    · let q' : Fin (P - 1) := ⟨q, by omega⟩
      have hc := hchk5' q'
      rw [blkWOutFlag_eval assign x hc0] at hc
      change (!(nd5 q' && (blkOutFull x ⟨(q + 1) * β, h2⟩).1) || lt5 q') = true at hc
      rw [hnd5_ok q', h1t, hlf, h2t, hlt5_ok q'] at hc
      simpa using hc
  · rintro ⟨heq3_ok, hR3, hR4, hlt5_ok, hnd5_ok, hR5⟩
    refine ⟨fun qj => (heq_s qj).mpr (heq3_ok qj), fun ⟨q, j⟩ => ?_,
      fun q => ?_, fun q => (hlt_s q).mpr (hlt5_ok q), fun q => ?_, fun q => ?_⟩
    · rw [blkWOutFlag_eval assign x hc0, blkWOutFlag_eval assign x hc0]
      change (!(blkOutFull x _).1 || ((blkOutFull x _).1 && eq3 (q, j))) = true
      cases h2t : (blkOutFull x _).1
      · simp
      · have h := hR3 q j.1 (by omega) (blk_pack_lt hβ hβ_dvd hβ_le q.2 (by omega))
            (blk_pack_lt hβ hβ_dvd hβ_le q.2 (by omega)) h2t
        have hdig : recDigit p σ u (blkOutFull x ⟨q.1 * β + j.1, blk_pack_lt hβ hβ_dvd hβ_le q.2 (by omega)⟩).2 =
            recDigit p σ u (blkOutFull x ⟨q.1 * β + (j.1 + 1), blk_pack_lt hβ hβ_dvd hβ_le q.2 (by omega)⟩).2 :=
          bitsToNat_injective h.2
        dsimp only [eq3]; rw [heq3_ok (q, j)]; simp [h.1, hdig]
    · rw [blkWOutFlag_eval assign x hc0, blkWOutFlag_eval assign x hc0]
      cases h1f : (blkOutFull x _).1
      · simp [hR4 q.1 (by omega) _ _ h1f]
      · simp
    · rw [blkWOutFlag_eval assign x hc0, blkWOutFlag_eval assign x hc0]
      exact beq_iff_eq.mpr (hnd5_ok q)
    · rw [blkWOutFlag_eval assign x hc0]
      change (!(nd5 q && (blkOutFull x _).1) || lt5 q) = true
      dsimp only [nd5, lt5]
      rw [hnd5_ok q]
      cases h1t : (blkOutFull x _).1
      · simp
      · cases hlf : (blkOutFull x _).1
        · cases h2t : (blkOutFull x _).1
          · simp
          · rw [hlt5_ok q]; simp [hR5 q.1 (by omega) _ _ _ h1t hlf h2t]
        · simp

private lemma blockRadixModNet_eval (k : Type) [Field k] (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (N_tag : TensorNet k (2 ^ (2 * σ + 1) * ((2 * σ + 1) + 2 * (u + 1))))
    (hTtriv : N_tag.isTrivalent) (hTeval : N_tag.eval = tagFun k (2 * σ + 1) (u + 1))
    (x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool)
    (hv : validDummies (decodeLeftTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x)) :
    (blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).eval x =
      if decodeRightTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x =
          canonBlockOut p σ β u hβ hβ_dvd hβ_le
            (decodeLeftTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x)
      then 1 else 0 := by
  let B₀ := 2 ^ (2 * σ)
  let B₂ := 2 ^ (2 * σ + 1)
  let b' := B₀ + 2 ^ σ * β
  let P := B₀ / β + 2 ^ σ
  have hgeom := blk_geom hβ hβ_dvd hβ_le
  have hb'_le : b' ≤ B₂ := hgeom.2.2.1
  let inBlk := decodeLeftTape B₀ b' u x
  let outTrunc := decodeRightTape B₀ b' u x
  let outFull := blkOutFull x
  obtain ⟨out₀, g₀, hval₀, hout₀_eq, _, _, _⟩ := canonBlockOut_spec p σ β u hβ hβ_dvd hβ_le inBlk hv
  have hout₀_full : outTrunc = canonBlockOut p σ β u hβ hβ_dvd hβ_le inBlk → outFull = out₀ := by
    intro htr; funext n
    by_cases hn : n.1 < b'
    · simp only [outFull, blkOutFull]; rw [dif_pos hn]; change outTrunc ⟨n.1, hn⟩ = _; rw [htr]
      exact (hout₀_eq ⟨n.1, hn⟩).symm
    · simp only [outFull, blkOutFull]; rw [dif_neg hn]; exact (hval₀.2.2.1 n (by omega)).symm
  let gBits₀ (n : Fin B₂) : Fin (2 * σ + 1) → Bool := natToBits (2 * σ + 1) (g₀ n).1
  let realKey₀ (n : Fin B₂) : Fin ((2 * σ + 1) + σ) → Bool :=
    Fin.append (gBits₀ n) (recDigit p σ u (out₀ n).2)
  let seenReal₀ : Fin (B₂ + 1) → Bool := fun j =>
    decide (∃ m : Fin B₂, m.1 < j.1 ∧ (out₀ m).1 = true)
  let lastReal₀ : Fin (B₂ + 1) → Fin ((2 * σ + 1) + σ) → Bool :=
    fun j => Nat.rec (fun _ => false)
      (fun m acc => if hm : m < B₂ then
          (if (out₀ ⟨m, hm⟩).1 then realKey₀ ⟨m, hm⟩ else acc) else acc) j.1
  let ltReal₀ (n : Fin B₂) : Bool :=
    decide (bitsToNat (lastReal₀ n.castSucc) < bitsToNat (realKey₀ n))
  let seenDum₀ : Fin (B₂ + 1) → Bool := fun j =>
    decide (∃ m : Fin B₂, m.1 < j.1 ∧ (out₀ m).1 = false)
  let lastDum₀ : Fin (B₂ + 1) → Fin (2 * σ + 1) → Bool :=
    fun j => Nat.rec (fun _ => false)
      (fun m acc => if hm : m < B₂ then
          (if (out₀ ⟨m, hm⟩).1 then acc else gBits₀ ⟨m, hm⟩) else acc) j.1
  let ltDum₀ (n : Fin B₂) : Bool :=
    decide (bitsToNat (lastDum₀ n.castSucc) < bitsToNat (gBits₀ n))
  let eqDig3₀ (qj : Fin P × Fin (β - 1)) : Bool :=
    let n0 : Fin B₂ := ⟨qj.1.1 * β + qj.2.1, blk_pack_lt hβ hβ_dvd hβ_le qj.1.2 (by omega)⟩
    let n1 : Fin B₂ := ⟨qj.1.1 * β + (qj.2.1 + 1), blk_pack_lt hβ hβ_dvd hβ_le qj.1.2 (by omega)⟩
    decide (recDigit p σ u (out₀ n0).2 = recDigit p σ u (out₀ n1).2)
  let pack5₀ (qf : Fin (P - 1) × Fin 2) : Bool :=
    let q := qf.1
    let n0 : Fin B₂ := ⟨q.1 * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by have hq : q.1 < (2 ^ (2 * σ) / β + 2 ^ σ) - 1 := q.2; omega) (show 0 < β by omega)⟩
    let nl : Fin B₂ := ⟨q.1 * β + (β - 1), blk_pack_lt hβ hβ_dvd hβ_le (show q.1 < 2 ^ (2 * σ) / β + 2 ^ σ by have hq : q.1 < (2 ^ (2 * σ) / β + 2 ^ σ) - 1 := q.2; omega) (by omega)⟩
    let n1 : Fin B₂ := ⟨(q.1 + 1) * β, by simpa using blk_pack_lt hβ hβ_dvd hβ_le (show q.1 + 1 < 2 ^ (2 * σ) / β + 2 ^ σ by have hq : q.1 < (2 ^ (2 * σ) / β + 2 ^ σ) - 1 := q.2; omega) (show 0 < β by omega)⟩
    if qf.2.1 = 0 then decide (recDigitNat p σ u (out₀ n0).2 < recDigitNat p σ u (out₀ n1).2)
    else (out₀ n0).1 && !(out₀ nl).1
  let assign₀ : BlkIntVar σ β → Bool :=
    Sum.elim (Sum.elim (fun _ => false) (fun q => gBits₀ q.1 q.2))
      (Sum.elim
        (Sum.elim seenReal₀ (Sum.elim (fun q => lastReal₀ q.1 q.2) ltReal₀))
        (Sum.elim
          (Sum.elim seenDum₀ (Sum.elim (fun q => lastDum₀ q.1 q.2) ltDum₀))
          (Sum.elim eqDig3₀ pack5₀)))
  have hsR0 : seenReal₀ 0 = false := by simp [seenReal₀]
  have hsRstep : ∀ n : Fin B₂, seenReal₀ n.succ = (seenReal₀ n.castSucc || (out₀ n).1) := by
    intro n; apply Bool.eq_iff_iff.mpr
    simp only [seenReal₀, Bool.or_eq_true, decide_eq_true_eq, Fin.val_succ, Fin.val_castSucc]
    exact ⟨fun ⟨m, hm, hmt⟩ => if h : m.1 < n.1 then Or.inl ⟨m, h, hmt⟩ else Or.inr ((show m = n from Fin.ext (by omega)) ▸ hmt),
      fun h => h.elim (fun ⟨m, hm, hmt⟩ => ⟨m, by omega, hmt⟩) (fun hnt => ⟨n, by omega, hnt⟩)⟩
  have hlRstep : ∀ n : Fin B₂, lastReal₀ n.succ = if (out₀ n).1 then realKey₀ n else lastReal₀ n.castSucc :=
    fun n => by simp [lastReal₀, n.2]
  have hsD0 : seenDum₀ 0 = false := by simp [seenDum₀]
  have hsDstep : ∀ n : Fin B₂, seenDum₀ n.succ = (seenDum₀ n.castSucc || !(out₀ n).1) := by
    intro n; apply Bool.eq_iff_iff.mpr
    simp only [seenDum₀, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Fin.val_succ, Fin.val_castSucc]
    exact ⟨fun ⟨m, hm, hmf⟩ => if h : m.1 < n.1 then Or.inl ⟨m, h, hmf⟩ else Or.inr ((show m = n from Fin.ext (by omega)) ▸ hmf),
      fun h => h.elim (fun ⟨m, hm, hmf⟩ => ⟨m, by omega, hmf⟩) (fun hnf => ⟨n, by omega, hnf⟩)⟩
  have hlDstep : ∀ n : Fin B₂, lastDum₀ n.succ = if !(out₀ n).1 then gBits₀ n else lastDum₀ n.castSucc :=
    fun n => by simp only [lastDum₀, Fin.val_succ, Fin.val_castSucc, n.2, ↓reduceDIte]; cases (out₀ n).1 <;> simp
  rw [AbstractModNet.eval]
  refine sum_eq_unique_ite assign₀ fun assign => ?_
  rw [Fintype.prod_sum_type]
  conv_lhs => arg 2; rw [Fintype.prod_sum_type]
  conv_lhs => arg 2; arg 2; rw [Fintype.prod_sum_type]
  by_cases hc0 : assign (Sum.inl (Sum.inl ())) = false
  · rw [blkMod_prod_tag k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv hTeval assign x hc0,
      blkMod_prod_real k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv assign x hc0,
      blkMod_prod_dum k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv assign x hc0,
      blkMod_prod_pack k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv assign x hc0]
    rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
    refine ite_one_zero_congr ?_
    let gBits (n : Fin B₂) (b : Fin (2 * σ + 1)) := assign (Sum.inl (Sum.inr (n, b)))
    let g (n : Fin B₂) : Fin B₂ := ⟨bitsToNat (gBits n), bitsToNat_lt _⟩
    let sR (j : Fin (B₂ + 1)) := assign (Sum.inr (Sum.inl (Sum.inl j)))
    let lR (j : Fin (B₂ + 1)) (b : Fin ((2 * σ + 1) + σ)) := assign (Sum.inr (Sum.inl (Sum.inr (Sum.inl (j, b)))))
    let ltR (n : Fin B₂) := assign (Sum.inr (Sum.inl (Sum.inr (Sum.inr n))))
    let sD (j : Fin (B₂ + 1)) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inl j))))
    let lD (j : Fin (B₂ + 1)) (b : Fin (2 * σ + 1)) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (j, b))))))
    let ltD (n : Fin B₂) := assign (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr n)))))
    constructor
    · rintro ⟨hTag, hReal, hDum, hPack⟩
      rcases hReal with ⟨hsR0', hlR0', hltR', hchkR', hsRs', hlRs'⟩
      rcases hDum with ⟨hsD0', hlD0', hltD', hchkD', hsDs', hlDs'⟩
      rcases hPack with ⟨heq3', hR3, hR4, hlt5', hnd5', hR5⟩
      dsimp only at hltR' hltD' heq3' hlt5' hnd5'
      have hval_cur : BlockRadixValid p σ β u inBlk outFull g := by
        refine ⟨hTag.1, hTag.2, ?_, ?_, ?_, hR3, hR4, hR5⟩
        · intro n hn
          unfold outFull blkOutFull
          rw [dif_neg (by omega)]
        · have hR1 := (scanStrictMono_iff (fun n => (outFull n).1)
            (fun n => Fin.append (gBits n) (recDigit p σ u (outFull n).2))
            sR lR hsR0' hsRs' hlRs').mp hchkR'
          intro n₁ n₂ hlt h1t h2t
          have := hR1 n₁ n₂ hlt h1t h2t
          rw [bitsToNat_append_lt_iff] at this
          simpa [recDigitNat, g, Fin.lt_def] using this
        · have hR2 := (scanStrictMono_iff (fun n => !(outFull n).1) gBits
            sD lD hsD0' hsDs' hlDs').mp hchkD'
          intro n₁ n₂ hlt h1f h2f
          have := hR2 n₁ n₂ hlt (by simp [h1f]) (by simp [h2f])
          simpa [g, Fin.lt_def] using this
      obtain ⟨hout_eq, hg_eq⟩ := blockRadix_unique p σ β u hβ hβ_dvd hβ_le inBlk outFull out₀ g g₀ hval_cur hval₀
      have htr_eq : outTrunc = canonBlockOut p σ β u hβ hβ_dvd hβ_le inBlk := funext fun n => by
        have h1 := congrFun hout_eq ⟨n.1, by omega⟩
        have hn2 : n.1 < 2 ^ (2 * σ) + 2 ^ σ * β := n.2
        simp only [outFull, blkOutFull, hn2, ↓reduceDIte] at h1
        exact h1.trans (hout₀_eq n)
      have hgB_eq : gBits = gBits₀ := funext fun n => by
        apply bitsToNat_injective; rw [bitsToNat_natToBits (g₀ n).2]
        exact congrArg Fin.val (congrFun hg_eq n)
      have hsr_eq := scanState_unique (fun n => (out₀ n).1) realKey₀ sR seenReal₀ lR lastReal₀
        (hsR0'.trans hsR0.symm) hlR0'
        (fun n => by rw [← hout_eq]; exact hsRs' n) hsRstep
        (fun n => by dsimp only [realKey₀]; rw [← hout_eq, ← hgB_eq]; exact hlRs' n) hlRstep
      have hsd_eq := scanState_unique (fun n => !(out₀ n).1) gBits₀ sD seenDum₀ lD lastDum₀
        (hsD0'.trans hsD0.symm) hlD0'
        (fun n => by rw [← hout_eq]; exact hsDs' n) hsDstep
        (fun n => by rw [← hout_eq, ← hgB_eq]; exact hlDs' n) hlDstep
      refine ⟨funext fun v => ?_, htr_eq⟩
      rcases v with (⟨⟩ | ⟨n, b⟩) | (j | ⟨j, b⟩ | n) | (j | ⟨j, b⟩ | n) | (qj | ⟨q, f⟩)
      · exact hc0
      · exact congrFun (congrFun hgB_eq n) b
      · exact congrFun hsr_eq.1 j
      · exact congrFun (congrFun hsr_eq.2 j) b
      · dsimp only [assign₀, ltReal₀, realKey₀]
        rw [hltR' n]
        change decide (bitsToNat (lR n.castSucc) < bitsToNat (Fin.append (gBits n) (recDigit p σ u (outFull n).2))) = _
        rw [hsr_eq.2, hgB_eq, hout_eq]; rfl
      · exact congrFun hsd_eq.1 j
      · exact congrFun (congrFun hsd_eq.2 j) b
      · dsimp only [assign₀, ltDum₀]
        rw [hltD' n]
        change decide (bitsToNat (lD n.castSucc) < bitsToNat (gBits n)) = _
        rw [hsd_eq.2, hgB_eq]; rfl
      · dsimp only [assign₀, eqDig3₀]
        rw [heq3' qj]
        change decide (recDigit p σ u (outFull _).2 = recDigit p σ u (outFull _).2) = _
        rw [hout_eq]; rfl
      · fin_cases f
        · dsimp only [assign₀, pack5₀]
          rw [hlt5' q]
          change decide (recDigitNat p σ u (outFull _).2 < recDigitNat p σ u (outFull _).2) = _
          rw [hout_eq]; rfl
        · dsimp only [assign₀, pack5₀]
          rw [hnd5' q]
          change ((outFull _).1 && !(outFull _).1) = _
          rw [hout_eq]; rfl
    · rintro ⟨rfl, htr_eq⟩
      have hout_eq : blkOutFull x = out₀ := hout₀_full htr_eq
      have hgb : ∀ n : Fin B₂, (⟨bitsToNat (gBits₀ n), bitsToNat_lt _⟩ : Fin B₂) = g₀ n :=
        fun n => Fin.ext (bitsToNat_natToBits (g₀ n).2)
      refine ⟨⟨?_, ?_⟩, ⟨hsR0, rfl, fun n => by rw [hout_eq]; rfl, ?_,
        fun n => by rw [hout_eq]; exact hsRstep n, fun n => by rw [hout_eq]; exact hlRstep n⟩,
        ⟨hsD0, rfl, fun _ => rfl, ?_,
        fun n => by rw [hout_eq]; exact hsDstep n, fun n => by rw [hout_eq]; exact hlDstep n⟩,
        ⟨fun qj => by rw [hout_eq]; rfl,
        fun q j hj h1 h2 => by rw [hout_eq]; exact hval₀.2.2.2.2.2.1 q j hj h1 h2,
        fun q hq h1 h2 => by rw [hout_eq]; exact hval₀.2.2.2.2.2.2.1 q hq h1 h2,
        fun q => by rw [hout_eq]; rfl, fun q => by rw [hout_eq]; rfl,
        fun q hq h1 hl h2 => by rw [hout_eq]; exact hval₀.2.2.2.2.2.2.2 q hq h1 hl h2⟩⟩
      · simp_rw [show ∀ n, (fun b => assign₀ (Sum.inl (Sum.inr (n, b)))) = gBits₀ n from fun _ => rfl, hgb]
        exact hval₀.1
      · intro n; rw [hout_eq]
        change out₀ n = blkExtIn inBlk ⟨bitsToNat (gBits₀ n), bitsToNat_lt _⟩
        rw [hgb n]; exact hval₀.2.1 n
      · intro n hsn hfn; rw [hout_eq] at hfn ⊢
        exact (scanStrictMono_iff (fun m => (out₀ m).1) realKey₀ seenReal₀ lastReal₀ hsR0 hsRstep hlRstep).mpr
          (fun n₁ n₂ hlt h1t h2t => by
            rw [bitsToNat_append_lt_iff]
            have h := hval₀.2.2.2.1 n₁ n₂ hlt h1t h2t
            have h1 : bitsToNat (gBits₀ n₁) = (g₀ n₁).1 := bitsToNat_natToBits (g₀ n₁).2
            have h2 : bitsToNat (gBits₀ n₂) = (g₀ n₂).1 := bitsToNat_natToBits (g₀ n₂).2
            rw [h1, h2]
            exact h.imp id fun ⟨he, hlt'⟩ => ⟨he, Fin.lt_def.mp hlt'⟩) n hsn hfn
      · intro n hsn hfn; rw [hout_eq] at hfn
        exact (scanStrictMono_iff (fun m => !(out₀ m).1) gBits₀ seenDum₀ lastDum₀ hsD0 hsDstep hlDstep).mpr
          (fun n₁ n₂ hlt h1f h2f => by
            have h := hval₀.2.2.2.2.1 n₁ n₂ hlt (by simpa using h1f) (by simpa using h2f)
            rw [bitsToNat_natToBits (g₀ n₁).2, bitsToNat_natToBits (g₀ n₂).2]
            exact Fin.lt_def.mp h)
          n hsn hfn
  · have hzero : (∏ m : Unit ⊕ Unit,
        ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).net (Sum.inl m)).eval
          (fun q => Sum.elim assign x
            ((blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv).wire (Sum.inl m) q))) = 0 := by
      simp only [Fintype.prod_sum_type, Fintype.prod_unique, blockRadixModNet,
        pinNet, primNet_eval, blkWC0, Sum.elim_inl, hc0]
      simp [boolInd]
    have hne : assign ≠ assign₀ := fun h => hc0 (by rw [h]; rfl)
    rw [hzero, zero_mul, if_neg (by simp [hne])]

private lemma blockRadixPassNet_exists (k : Type) [Field k] (p σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ) :
    ∃ N : TensorNet k ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)),
      N.isTrivalent ∧
      (∀ x : Fin ((2 ^ (2 * σ) + (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool,
        validDummies (decodeLeftTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x) →
        N.eval x =
          if decodeRightTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x =
              canonBlockOut p σ β u hβ hβ_dvd hβ_le
                (decodeLeftTape (2 ^ (2 * σ)) (2 ^ (2 * σ) + 2 ^ σ * β) u x)
          then 1 else 0) ∧
      N.size ≤ 3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) +
        3000 * 2 ^ (2 * σ + 1) * (u + σ + 1) := by
  obtain ⟨N_tag, hTtriv, hTeval, hTsize⟩ := tagFun_optimal k (2 * σ + 1) (u + 1)
  let M := blockRadixModNet k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv
  obtain ⟨Net, hNetTriv, hNetEval, hNetSize⟩ := M.compile_exists_size3
  refine ⟨Net, hNetTriv, fun x hv => by
    rw [hNetEval]; exact blockRadixModNet_eval k p σ β u hβ hβ_dvd hβ_le N_tag hTtriv hTeval x hv, ?_⟩
  let B₀ := 2 ^ (2 * σ)
  let B₂ := 2 ^ (2 * σ + 1)
  let b' := B₀ + 2 ^ σ * β
  let P := B₀ / β + 2 ^ σ
  have hgeom := blk_geom hβ hβ_dvd hβ_le
  have hB2_pos : 1 ≤ B₂ := Nat.two_pow_pos _
  have hPb : P * β = b' := hgeom.2.1
  have hb'_le : b' ≤ B₂ := hgeom.2.2.1
  have hB0_le : B₀ ≤ B₂ := by omega
  have hP_le : P ≤ B₂ := by
    have : P * 1 ≤ P * β := Nat.mul_le_mul_left P hβ
    omega
  have hPβ_le : P * (β - 1) ≤ B₂ := by
    have : P * (β - 1) ≤ P * β := Nat.mul_le_mul_left P (Nat.sub_le _ _)
    omega
  have hlt3 := ltGateNet_size k ((2 * σ + 1) + σ)
  have hlt2 := ltGateNet_size k (2 * σ + 1)
  have hlt1 := ltGateNet_size k σ
  have heq1 := eqGateNet_size k σ
  have hmux := muxBitNet_size k
  have hsum : ∑ m : BlkMod σ β, (M.net m).size ≤
      N_tag.size + 950 * B₂ * (σ + 1) := by
    simp only [Fintype.sum_sum_type, M, blockRadixModNet,
      Finset.sum_const, Finset.card_univ, Fintype.card_unique, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, one_mul, pinNet, pred2Net, gate3Net, pred3Net, primNet_size]
    have h1 : B₂ * (ltGateNet k ((2 * σ + 1) + σ)).size ≤ 240 * B₂ * (σ + 1) := by
      have : (ltGateNet k ((2 * σ + 1) + σ)).size ≤ 240 * (σ + 1) := by omega
      calc B₂ * (ltGateNet k ((2 * σ + 1) + σ)).size ≤ B₂ * (240 * (σ + 1)) := Nat.mul_le_mul_left _ this
        _ = 240 * B₂ * (σ + 1) := by ring
    have h2 : B₂ * ((2 * σ + 1) + σ) * (muxBitNet k).size ≤ 168 * B₂ * (σ + 1) := by
      calc B₂ * ((2 * σ + 1) + σ) * (muxBitNet k).size ≤ B₂ * (4 * (σ + 1)) * 42 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hmux
        _ = 168 * B₂ * (σ + 1) := by ring
    have h3 : B₂ * (ltGateNet k (2 * σ + 1)).size ≤ 180 * B₂ * (σ + 1) := by
      have : (ltGateNet k (2 * σ + 1)).size ≤ 180 * (σ + 1) := by omega
      calc B₂ * (ltGateNet k (2 * σ + 1)).size ≤ B₂ * (180 * (σ + 1)) := Nat.mul_le_mul_left _ this
        _ = 180 * B₂ * (σ + 1) := by ring
    have h4 : B₂ * (2 * σ + 1) * (muxBitNet k).size ≤ 126 * B₂ * (σ + 1) := by
      calc B₂ * (2 * σ + 1) * (muxBitNet k).size ≤ B₂ * (3 * (σ + 1)) * 42 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hmux
        _ = 126 * B₂ * (σ + 1) := by ring
    have h5 : P * (β - 1) * (eqGateNet k σ).size ≤ 30 * B₂ * (σ + 1) := by
      calc P * (β - 1) * (eqGateNet k σ).size ≤ B₂ * (30 * (σ + 1)) := Nat.mul_le_mul hPβ_le heq1
        _ = 30 * B₂ * (σ + 1) := by ring
    have h6 : (P - 1) * (ltGateNet k σ).size ≤ 60 * B₂ * (σ + 1) := by
      calc (P - 1) * (ltGateNet k σ).size ≤ B₂ * (60 * (σ + 1)) :=
            Nat.mul_le_mul (by omega) hlt1
        _ = 60 * B₂ * (σ + 1) := by ring
    have h7 : B₂ ≤ B₂ * (σ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h8 : σ + 1 ≤ B₂ * (σ + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h9 : (P - 1) ≤ B₂ := by omega
    dsimp only [B₂, P, B₀] at h1 h2 h3 h4 h5 h6 h7 h8 h9 hPβ_le hB2_pos ⊢
    nlinarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hPβ_le, hB2_pos]
  have hcard : Fintype.card (BlkIntVar σ β) ≤ 40 * B₂ * (σ + 1) := by
    simp only [BlkIntVar, Fintype.card_sum, Fintype.card_unique, Fintype.card_prod, Fintype.card_fin]
    have hB2_le : B₂ + 1 ≤ 2 * B₂ := by omega
    have h1 : B₂ * (2 * σ + 1) ≤ 3 * B₂ * (σ + 1) := by
      calc B₂ * (2 * σ + 1) ≤ B₂ * (3 * (σ + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * B₂ * (σ + 1) := by ring
    have h2 : (B₂ + 1) * ((2 * σ + 1) + σ) ≤ 8 * B₂ * (σ + 1) := by
      calc (B₂ + 1) * ((2 * σ + 1) + σ) ≤ (2 * B₂) * (4 * (σ + 1)) := Nat.mul_le_mul hB2_le (by omega)
        _ = 8 * B₂ * (σ + 1) := by ring
    have h3 : (B₂ + 1) * (2 * σ + 1) ≤ 6 * B₂ * (σ + 1) := by
      calc (B₂ + 1) * (2 * σ + 1) ≤ (2 * B₂) * (3 * (σ + 1)) := Nat.mul_le_mul hB2_le (by omega)
        _ = 6 * B₂ * (σ + 1) := by ring
    have h4 : B₂ ≤ B₂ * (σ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h5 : (P - 1) * 2 ≤ 2 * B₂ := by omega
    dsimp only [B₂, P, B₀] at h1 h2 h3 h4 h5 hB2_le hPβ_le hB2_pos ⊢
    nlinarith only [h1, h2, h3, h4, h5, hB2_le, hPβ_le, hB2_pos]
  have hext : (B₀ + b') * (u + 1) ≤ 2 * B₂ * (u + σ + 1) := by
    calc (B₀ + b') * (u + 1) ≤ (2 * B₂) * (u + σ + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * B₂ * (u + σ + 1) := by ring
  have hσ_le : B₂ * (σ + 1) ≤ B₂ * (u + σ + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [hTsize] at hsum
  calc Net.size
      ≤ 3 * (∑ m : BlkMod σ β, (M.net m).size) + Fintype.card (BlkIntVar σ β) + (B₀ + b') * (u + 1) := hNetSize
    _ ≤ 3 * (netVol k (tagFun k (2 * σ + 1) (u + 1)) + 950 * B₂ * (σ + 1)) +
          40 * B₂ * (σ + 1) + 2 * B₂ * (u + σ + 1) := by omega
    _ ≤ 3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * B₂ * (u + σ + 1) := by
        nlinarith only [hσ_le]

/-! ### Section 6.3.2: Trivalent pack sorting network (`packSortNet_exists`) -/

private lemma packSortNet_exists (k : Type) [Field k] (p σ β u M : ℕ)
    (hβ : 1 ≤ β) (hM : 1 ≤ M) :
    ∃ N : TensorNet k ((M * β + M * β) * (u + 1)),
      N.isTrivalent ∧
      (∀ x : Fin ((M * β + M * β) * (u + 1)) → Bool,
        validDummies (decodeLeftTape (M * β) (M * β) u x) →
        N.eval x =
          if decodeRightTape (M * β) (M * β) u x =
              canonPackSort p σ β u M hβ (decodeLeftTape (M * β) (M * β) u x)
          then 1 else 0) ∧
      N.size ≤
        if M = 1 then 20 * (β * (u + 1) + 1)
        else 3 * netVol k (sortFun k (Nat.clog 2 M) (σ + 1) (β * (u + 1))) +
          40 * 2 ^ (Nat.clog 2 M) * (σ + 1 + β * (u + 1)) := by
  by_cases hM1 : M = 1
  · subst hM1
    let A : AbstractModNet k ((1 * β + 1 * β) * (u + 1)) Empty (Fin β × Fin (u + 1)) :=
      { arity _ := 2
        net _ := eqBitNet k
        triv _ := primNet_isTrivalent 2 (by omega) _
        wire
          | (j, b), ⟨0, _⟩ => Sum.inr (finProdFinEquiv (⟨j.1, by omega⟩, b))
          | (j, b), ⟨1, _⟩ => Sum.inr (finProdFinEquiv (⟨1 * β + j.1, by omega⟩, b)) }
    obtain ⟨Net, htriv, heval, hsize⟩ := A.compile_exists_size3
    refine ⟨Net, htriv, ?_, ?_⟩
    · intro x _
      rw [heval, AbstractModNet.eval]
      have huniq : ∀ f : Empty → Bool, f = Empty.elim := fun f => funext fun e => e.elim
      rw [sum_eq_single_univ Empty.elim (fun f hf => absurd (huniq f) hf)]
      simp only [A, eqBitNet, primNet_eval, Sum.elim_inr, prod_boolInd]
      refine ite_one_zero_congr ?_
      have hπ1 : ∀ (inTape : Fin (1 * β) → Slot u), canonPackSort p σ β u 1 hβ inTape = inTape := by
        intro inTape; funext idx
        have h1 := canonPackSort_pack p σ β u 1 hβ inTape ⟨0, by omega⟩ ⟨idx.1, by omega⟩
        have hπ0 : canonPackSortPerm p σ β u 1 hβ inTape ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
          Fin.ext (by omega)
        rw [hπ0] at h1; simpa using h1
      rw [hπ1]
      constructor
      · intro hall; funext idx; apply slotBit_injective; funext b
        rw [decodeRightTape_slotBit, decodeLeftTape_slotBit]
        have h := beq_iff_eq.mp (hall (⟨idx.1, by omega⟩, b))
        exact h.symm
      · rintro heq ⟨j, b⟩
        have h := decodeRightTape_slotBit (1 * β) (1 * β) u x ⟨j.1, by omega⟩ b
        have h' := decodeLeftTape_slotBit (1 * β) (1 * β) u x ⟨j.1, by omega⟩ b
        rw [heq] at h
        exact beq_iff_eq.mpr (by rw [← h, ← h'])
    · simp only [↓reduceIte]
      have hsum : ∑ _ : Fin β × Fin (u + 1), (eqBitNet k).size = 3 * (β * (u + 1)) := by
        simp [eqBitNet, primNet_size]; ring
      simp only [A, Fintype.card_empty] at hsize
      rw [hsum] at hsize
      have hext : (1 * β + 1 * β) * (u + 1) = 2 * (β * (u + 1)) := by ring
      omega
  · -- Case `M ≥ 2`
    have hM2 : 2 ≤ M := by omega
    let h' := Nat.clog 2 M
    have hh'_pos : 1 ≤ h' := Nat.clog_pos (by omega) (by omega)
    let N' := 2 ^ h'
    have hM_le_N' : M ≤ N' := Nat.le_pow_clog (by omega) M
    have hN'_lt : N' < 2 * M := by
      have hpred : 2 ^ (h' - 1) < M := Nat.pow_pred_clog_lt_self (by omega) (by omega)
      have hEq : N' = 2 * 2 ^ (h' - 1) := by
        dsimp only [N']; rw [← pow_succ', Nat.sub_add_cancel hh'_pos]
      omega
    let lkey := σ + 1
    let vPay := β * (u + 1)
    let w := lkey + vPay
    obtain ⟨N_sort, hStriv, hSeval, hSsize⟩ := sortFun_optimal k h' lkey vPay
    -- `IntVar`: `Fin 2` (`c0=false, c1=true`) ⊕ `Fin M` (`notFlag`) ⊕ `(Fin N' × Fin lkey)` (`outKey`) ⊕ `(Fin (N' - M) × Fin vPay)` (`padOutPay`)
    let wireInKey (q : Fin N') (b : Fin lkey) :
        (Fin 2 ⊕ Fin M ⊕ (Fin N' × Fin lkey) ⊕ (Fin (N' - M) × Fin vPay)) ⊕
          Fin ((M * β + M * β) * (u + 1)) :=
      if hq : q.1 < M then
        if hb : b.1 < σ then
          if hru : p * σ + b.1 < u then
            Sum.inr (finProdFinEquiv (⟨q.1 * β, by have := mul_add_lt_mul_of_lt hq (show 0 < β by omega); omega⟩,
              ⟨p * σ + b.1 + 1, by omega⟩))
          else Sum.inl (Sum.inl 0)
        else Sum.inl (Sum.inr (Sum.inl ⟨q.1, hq⟩))
      else
        if b.1 < σ then Sum.inl (Sum.inl 0)
        else Sum.inl (Sum.inl 1)
    let wireInPay (q : Fin N') (r : Fin vPay) :
        (Fin 2 ⊕ Fin M ⊕ (Fin N' × Fin lkey) ⊕ (Fin (N' - M) × Fin vPay)) ⊕
          Fin ((M * β + M * β) * (u + 1)) :=
      if hq : q.1 < M then
        let jb := finProdFinEquiv.symm r
        Sum.inr (finProdFinEquiv (⟨q.1 * β + jb.1.1, by have := mul_add_lt_mul_of_lt hq jb.1.2; omega⟩, jb.2))
      else Sum.inl (Sum.inl 0)
    let wireOutPay (q : Fin N') (r : Fin vPay) :
        (Fin 2 ⊕ Fin M ⊕ (Fin N' × Fin lkey) ⊕ (Fin (N' - M) × Fin vPay)) ⊕
          Fin ((M * β + M * β) * (u + 1)) :=
      if hq : q.1 < M then
        let jb := finProdFinEquiv.symm r
        Sum.inr (finProdFinEquiv (⟨M * β + (q.1 * β + jb.1.1), by have := mul_add_lt_mul_of_lt hq jb.1.2; omega⟩, jb.2))
      else Sum.inl (Sum.inr (Sum.inr (Sum.inr (⟨q.1 - M, by omega⟩, r))))
    let A : AbstractModNet k ((M * β + M * β) * (u + 1))
        (Fin 2 ⊕ Fin M ⊕ (Fin N' × Fin lkey) ⊕ (Fin (N' - M) × Fin vPay))
        (Unit ⊕ Fin 2 ⊕ Fin M) :=
      { arity
          | Sum.inl () => N' * (2 * w)
          | Sum.inr (Sum.inl _) => 1
          | Sum.inr (Sum.inr _) => 2
        net
          | Sum.inl () => N_sort
          | Sum.inr (Sum.inl ⟨0, _⟩) => pinNet k false
          | Sum.inr (Sum.inl ⟨_ + 1, _⟩) => pinNet k true
          | Sum.inr (Sum.inr _) => pred2Net k (fun a b => b == !a)
        triv
          | Sum.inl () => hStriv
          | Sum.inr (Sum.inl ⟨0, _⟩) => primNet_isTrivalent 1 (by omega) _
          | Sum.inr (Sum.inl ⟨_ + 1, _⟩) => primNet_isTrivalent 1 (by omega) _
          | Sum.inr (Sum.inr _) => primNet_isTrivalent 2 (by omega) _
        wire
          | Sum.inl (), idx =>
              let qb := finProdFinEquiv.symm idx
              if h1 : qb.2.1 < lkey then wireInKey qb.1 ⟨qb.2.1, h1⟩
              else if h2 : qb.2.1 < w then wireInPay qb.1 ⟨qb.2.1 - lkey, by omega⟩
              else if h3 : qb.2.1 < w + lkey then Sum.inl (Sum.inr (Sum.inr (Sum.inl (qb.1, ⟨qb.2.1 - w, by omega⟩))))
              else wireOutPay qb.1 ⟨qb.2.1 - (w + lkey), by omega⟩
          | Sum.inr (Sum.inl c), _ => Sum.inl (Sum.inl c)
          | Sum.inr (Sum.inr q), ⟨0, _⟩ =>
              Sum.inr (finProdFinEquiv (⟨q.1 * β, by have := mul_add_lt_mul_of_lt q.2 (show 0 < β by omega); omega⟩, ⟨0, by omega⟩))
          | Sum.inr (Sum.inr q), ⟨1, _⟩ => Sum.inl (Sum.inr (Sum.inl q)) }
    obtain ⟨Net, hNetTriv, hNetEval, hNetSize⟩ := A.compile_exists_size3
    refine ⟨Net, hNetTriv, ?_, ?_⟩
    · intro x hv
      rw [hNetEval, AbstractModNet.eval]
      let inTape := decodeLeftTape (M * β) (M * β) u x
      let outTape := decodeRightTape (M * β) (M * β) u x
      let π := canonPackSortPerm p σ β u M hβ inTape
      let π' : Fin N' ≃ Fin N' :=
        { toFun := fun q => if hq : q.1 < M then ⟨(π ⟨q.1, hq⟩).1, by omega⟩ else q
          invFun := fun q => if hq : q.1 < M then ⟨(π.symm ⟨q.1, hq⟩).1, by omega⟩ else q
          left_inv := fun q => by
            by_cases hq : q.1 < M
            · simp [hq]
            · simp [hq]
          right_inv := fun q => by
            by_cases hq : q.1 < M
            · simp [hq]
            · simp [hq] }
      let inKey₀ (q : Fin N') : Fin lkey → Bool := fun b =>
        if hq : q.1 < M then
          if hb : b.1 < σ then recDigit p σ u (inTape ⟨q.1 * β, mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩).2 ⟨b.1, hb⟩
          else !(inTape ⟨q.1 * β, mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩).1
        else if b.1 < σ then false else true
      let inPay₀ (q : Fin N') : Fin vPay → Bool := fun r =>
        if hq : q.1 < M then
          let jb := finProdFinEquiv.symm r
          slotBit (inTape ⟨q.1 * β + jb.1.1, mul_add_lt_mul_of_lt hq jb.1.2⟩) jb.2
        else false
      have hinKey_val : ∀ q : Fin N', bitsToNat (inKey₀ q) =
          if hq : q.1 < M then
            packSortKey p σ β u hβ (fun j : Fin β => inTape ⟨q.1 * β + j.1, mul_add_lt_mul_of_lt hq j.2⟩)
          else 2 ^ σ := by
        intro q
        have happ := bitsToNat_append_ite (fun b : Fin σ => inKey₀ q ⟨b.1, by omega⟩)
          (fun _ : Fin 1 => inKey₀ q ⟨σ, by omega⟩)
        have h1 : bitsToNat (inKey₀ q) =
            bitsToNat (fun b : Fin (σ + 1) =>
              if hb : b.1 < σ then (fun c : Fin σ => inKey₀ q ⟨c.1, by omega⟩) ⟨b.1, hb⟩
              else (fun _ : Fin 1 => inKey₀ q ⟨σ, by omega⟩) ⟨b.1 - σ, by omega⟩) :=
          bitsToNat_congr_len rfl _ _ fun m hm1 _ => by
            by_cases hb : m < σ
            · simp [hb]
            · have hms : m = σ := by omega
              subst hms; simp
        rw [h1.trans happ]
        have h1bit : ∀ fl : Bool, bitsToNat (fun _ : Fin 1 => fl) = if fl then 1 else 0 := fun fl => by
          simp [bitsToNat]
        rw [h1bit]
        by_cases hq : q.1 < M
        · simp only [hq, ↓reduceDIte, packSortKey_eq]
          have h0 : (⟨q.1 * β + 0, mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩ : Fin (M * β)) =
              ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩ := Fin.ext (by dsimp only; omega)
          have hlow : (fun c : Fin σ => inKey₀ q ⟨c.1, by omega⟩) =
              recDigit p σ u (inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩).2 :=
            funext fun c => by simp [inKey₀, hq, c.2]
          have hhi : inKey₀ q ⟨σ, by omega⟩ = !(inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩).1 := by
            simp [inKey₀, hq]
          rw [hlow, hhi, h0]
          cases hf : (inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩).1
          · have hrec0 : (inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩).2 =
                fun _ => false := hv ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩ hf
            have hdig0 : recDigit p σ u (inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩).2 =
                fun _ => false := funext fun b => by unfold recDigit; split_ifs <;> simp [hrec0]
            unfold recDigitNat; rw [hdig0, bitsToNat_const_false]; simp
          · simp [recDigitNat]
        · simp only [hq, ↓reduceDIte]
          have hlow : (fun c : Fin σ => inKey₀ q ⟨c.1, by omega⟩) = fun _ => false :=
            funext fun c => by simp [inKey₀, hq, c.2]
          have hhi : inKey₀ q ⟨σ, by omega⟩ = true := by simp [inKey₀, hq]
          rw [hlow, hhi, bitsToNat_const_false]; simp
      have hπ'_ord : ∀ q₁ q₂ : Fin N', q₁ < q₂ →
          bitsToNat (inKey₀ (π' q₁)) < bitsToNat (inKey₀ (π' q₂)) ∨
          (bitsToNat (inKey₀ (π' q₁)) = bitsToNat (inKey₀ (π' q₂)) ∧ π' q₁ < π' q₂) := by
        intro q₁ q₂ hlt
        by_cases h1 : q₁.1 < M
        · by_cases h2 : q₂.1 < M
          · have hsp := canonPackSortPerm_spec p σ β u M hβ inTape ⟨q₁.1, h1⟩ ⟨q₂.1, h2⟩ hlt
            have hk1 := hinKey_val (π' q₁)
            have hk2 := hinKey_val (π' q₂)
            simp only [π', Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, Fin.is_lt] at hk1 hk2 ⊢
            rw [hk1, hk2]
            rcases hsp with h | ⟨he, hi⟩
            · exact Or.inl h
            · exact Or.inr ⟨he, hi⟩
          · have hk1 := hinKey_val (π' q₁)
            have hk2 := hinKey_val (π' q₂)
            simp only [π', Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, Fin.is_lt] at hk1 hk2 ⊢
            rw [hk1, hk2]
            have hle : packSortKey p σ β u hβ (fun j => inTape ⟨(π ⟨q₁.1, h1⟩).1 * β + j.1,
                mul_add_lt_mul_of_lt (π ⟨q₁.1, h1⟩).2 j.2⟩) ≤ 2 ^ σ := by
              rw [packSortKey_eq]
              have hidx0 : (⟨(π ⟨q₁.1, h1⟩).1 * β + 0,
                  mul_add_lt_mul_of_lt (π ⟨q₁.1, h1⟩).2 (show 0 < β by omega)⟩ : Fin (M * β)) =
                  ⟨(π ⟨q₁.1, h1⟩).1 * β, by simpa using mul_add_lt_mul_of_lt (π ⟨q₁.1, h1⟩).2 (show 0 < β by omega)⟩ :=
                Fin.ext (Nat.add_zero _)
              dsimp only
              rw [hidx0]
              cases hf : (inTape ⟨(π ⟨q₁.1, h1⟩).1 * β, by simpa using mul_add_lt_mul_of_lt (π ⟨q₁.1, h1⟩).2 (show 0 < β by omega)⟩).1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hrec0 : (inTape ⟨(π ⟨q₁.1, h1⟩).1 * β, by simpa using mul_add_lt_mul_of_lt (π ⟨q₁.1, h1⟩).2 (show 0 < β by omega)⟩).2 = fun _ => false :=
                  hv _ hf
                have hdig0 : recDigit p σ u (inTape ⟨(π ⟨q₁.1, h1⟩).1 * β, by simpa using mul_add_lt_mul_of_lt (π ⟨q₁.1, h1⟩).2 (show 0 < β by omega)⟩).2 = fun _ => false :=
                  funext fun b => by unfold recDigit; split_ifs <;> simp [hrec0]
                unfold recDigitNat; rw [hdig0, bitsToNat_const_false, zero_add]
              · simp only [↓reduceIte, add_zero]
                exact le_of_lt (recDigitNat_lt _ _ _ _)
            rcases eq_or_lt_of_le hle with heq | hlt'
            · exact Or.inr ⟨heq, show (π ⟨q₁.1, h1⟩).1 < q₂.1 by omega⟩
            · exact Or.inl hlt'
        · have h2 : ¬ (q₂.1 < M) := by omega
          have hk1 := hinKey_val (π' q₁); have hk2 := hinKey_val (π' q₂)
          simp only [π', Equiv.coe_fn_mk, h1, h2, ↓reduceDIte] at hk1 hk2 ⊢
          rw [hk1, hk2]; exact Or.inr ⟨rfl, hlt⟩
      let assign₀ : (Fin 2 ⊕ Fin M ⊕ (Fin N' × Fin lkey) ⊕ (Fin (N' - M) × Fin vPay)) → Bool :=
        Sum.elim (fun c => decide (c.1 = 1))
          (Sum.elim (fun q => !(inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt q.2 (show 0 < β by omega)⟩).1)
            (Sum.elim (fun qb => inKey₀ (π' qb.1) qb.2) (fun _ => false)))
      refine sum_eq_unique_ite assign₀ fun assign => ?_
      simp only [Fintype.prod_sum_type, Fintype.prod_unique, A, hSeval, Fin.prod_univ_two,
        pinNet, pred2Net, primNet_eval, Sum.elim_inl, Sum.elim_inr]
      simp only [prod_boolInd]
      simp only [boolInd_eq_ite]
      rw [mul_ite_one_zero, mul_ite_one_zero]
      -- Pull `c0, c1, notFlag` constraints first
      by_cases hfix :
          assign (Sum.inl 0) = false ∧
          assign (Sum.inl 1) = true ∧
          ∀ q : Fin M, assign (Sum.inr (Sum.inl q)) =
            !(inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt q.2 (show 0 < β by omega)⟩).1
      · have hfix_iff :
            (((assign (Sum.inl 0) == false) = true ∧
              (assign (Sum.inl 1) == true) = true) ∧
              ∀ q : Fin M, (assign (Sum.inr (Sum.inl q)) ==
                !x (finProdFinEquiv (⟨q.1 * β, by have := mul_add_lt_mul_of_lt q.2 (show 0 < β by omega); omega⟩, ⟨0, by omega⟩))) = true) := by
          refine ⟨⟨by simp [hfix.1], by simp [hfix.2.1]⟩, fun q => ?_⟩
          have hfl : x (finProdFinEquiv (⟨q.1 * β, by have := mul_add_lt_mul_of_lt q.2 (show 0 < β by omega); omega⟩, ⟨0, by omega⟩)) =
              (inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt q.2 (show 0 < β by omega)⟩).1 := by
            have := decodeLeftTape_slotBit (M * β) (M * β) u x ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt q.2 (show 0 < β by omega)⟩ ⟨0, by omega⟩
            simpa [slotBit, inTape] using this.symm
          rw [hfl, hfix.2.2 q]; simp
        -- Rewrite `sortFun` on the wired input
        have hsort_rew : sortFun k h' lkey vPay (fun idx => Sum.elim assign x (
              let qb := finProdFinEquiv.symm idx
              if h1 : qb.2.1 < lkey then wireInKey qb.1 ⟨qb.2.1, h1⟩
              else if h2 : qb.2.1 < w then wireInPay qb.1 ⟨qb.2.1 - lkey, by omega⟩
              else if h3 : qb.2.1 < w + lkey then Sum.inl (Sum.inr (Sum.inr (Sum.inl (qb.1, ⟨qb.2.1 - w, by omega⟩))))
              else wireOutPay qb.1 ⟨qb.2.1 - (w + lkey), by omega⟩)) =
            if (∀ q : Fin N', ∀ b : Fin lkey, assign (Sum.inr (Sum.inr (Sum.inl (q, b)))) = inKey₀ (π' q) b) ∧
               (∀ q : Fin (N' - M), ∀ r : Fin vPay, assign (Sum.inr (Sum.inr (Sum.inr (q, r)))) = false) ∧
               outTape = canonPackSort p σ β u M hβ inTape then 1 else 0 := by
          unfold sortFun; dsimp only; refine ite_one_zero_congr ?_
          let outKeyA (q : Fin N') (b : Fin lkey) : Bool := assign (Sum.inr (Sum.inr (Sum.inl (q, b))))
          let outPayA (q : Fin N') (r : Fin vPay) : Bool :=
            if hq : q.1 < M then
              let jb := finProdFinEquiv.symm r
              slotBit (outTape ⟨q.1 * β + jb.1.1, mul_add_lt_mul_of_lt hq jb.1.2⟩) jb.2
            else assign (Sum.inr (Sum.inr (Sum.inr (⟨q.1 - M, by omega⟩, r))))
          have hinR : ∀ q : Fin N', (fun b : Fin (lkey + vPay) => Sum.elim assign x (
              let qb := finProdFinEquiv.symm (finProdFinEquiv (q, (⟨b.1, by omega⟩ : Fin (2 * (lkey + vPay)))))
              if h1 : qb.2.1 < lkey then wireInKey qb.1 ⟨qb.2.1, h1⟩
              else if h2 : qb.2.1 < w then wireInPay qb.1 ⟨qb.2.1 - lkey, by omega⟩
              else if h3 : qb.2.1 < w + lkey then Sum.inl (Sum.inr (Sum.inr (Sum.inl (qb.1, ⟨qb.2.1 - w, by omega⟩))))
              else wireOutPay qb.1 ⟨qb.2.1 - (w + lkey), by omega⟩)) =
              fun b => if hb : b.1 < lkey then inKey₀ q ⟨b.1, hb⟩ else inPay₀ q ⟨b.1 - lkey, by omega⟩ := by
            intro q; funext b; simp only [Equiv.symm_apply_apply]
            by_cases hb : b.1 < lkey
            · simp only [hb, ↓reduceDIte, wireInKey, inKey₀]
              by_cases hq : q.1 < M
              · simp only [hq, ↓reduceDIte]
                by_cases hs : b.1 < σ
                · simp only [hs, ↓reduceDIte, recDigit]
                  by_cases hru : p * σ + b.1 < u
                  · simp only [hru, ↓reduceDIte, Sum.elim_inr]
                    have := decodeLeftTape_slotBit (M * β) (M * β) u x
                      ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt hq (show 0 < β by omega)⟩ ⟨p * σ + b.1 + 1, by omega⟩
                    simpa [slotBit, inTape] using this.symm
                  · simp [hru, hfix.1]
                · simp [hs, hfix.2.2 ⟨q.1, hq⟩]
              · simp only [hq, ↓reduceDIte]
                by_cases hs : b.1 < σ
                · simp [hs, hfix.1]
                · simp [hs, hfix.2.1]
            · simp only [hb, show b.1 < w from b.2, ↓reduceDIte, wireInPay, inPay₀]
              by_cases hq : q.1 < M
              · simp only [hq, ↓reduceDIte, Sum.elim_inr]
                dsimp only [inTape]
                exact (decodeLeftTape_slotBit (M * β) (M * β) u x
                  ⟨q.1 * β + (finProdFinEquiv.symm ⟨b.1 - lkey, by omega⟩).1.1,
                   mul_add_lt_mul_of_lt hq (finProdFinEquiv.symm ⟨b.1 - lkey, by omega⟩).1.2⟩
                  (finProdFinEquiv.symm ⟨b.1 - lkey, by omega⟩).2).symm
              · simp [hq, hfix.1]
          have houtR : ∀ q : Fin N', (fun b : Fin (lkey + vPay) => Sum.elim assign x (
              let qb := finProdFinEquiv.symm (finProdFinEquiv (q, (⟨lkey + vPay + b.1, by omega⟩ : Fin (2 * (lkey + vPay)))))
              if h1 : qb.2.1 < lkey then wireInKey qb.1 ⟨qb.2.1, h1⟩
              else if h2 : qb.2.1 < w then wireInPay qb.1 ⟨qb.2.1 - lkey, by omega⟩
              else if h3 : qb.2.1 < w + lkey then Sum.inl (Sum.inr (Sum.inr (Sum.inl (qb.1, ⟨qb.2.1 - w, by omega⟩))))
              else wireOutPay qb.1 ⟨qb.2.1 - (w + lkey), by omega⟩)) =
              fun b => if hb : b.1 < lkey then outKeyA q ⟨b.1, hb⟩ else outPayA q ⟨b.1 - lkey, by omega⟩ := by
            intro q; funext b; simp only [Equiv.symm_apply_apply]
            simp only [show ¬ (lkey + vPay + b.1 < lkey) by omega, show ¬ (lkey + vPay + b.1 < w) by dsimp only [w]; omega, ↓reduceDIte]
            by_cases hb : b.1 < lkey
            · simp only [show lkey + vPay + b.1 < w + lkey by dsimp only [w]; omega, hb, ↓reduceDIte, Sum.elim_inl, outKeyA]
              have hsub : (⟨lkey + vPay + b.1 - w, by omega⟩ : Fin lkey) = ⟨b.1, hb⟩ := Fin.ext (by dsimp only [w]; omega)
              rw [hsub]
            · simp only [show ¬ (lkey + vPay + b.1 < w + lkey) by dsimp only [w]; omega, hb, ↓reduceDIte, wireOutPay, outPayA]
              have hsub : (⟨lkey + vPay + b.1 - (w + lkey), by omega⟩ : Fin vPay) = ⟨b.1 - lkey, by omega⟩ := Fin.ext (by dsimp only [w]; omega)
              rw [hsub]
              by_cases hq : q.1 < M
              · simp only [hq, ↓reduceDIte, Sum.elim_inr]
                dsimp only [outTape]
                exact (decodeRightTape_slotBit (M * β) (M * β) u x
                  ⟨q.1 * β + (finProdFinEquiv.symm ⟨b.1 - lkey, by omega⟩).1.1,
                   mul_add_lt_mul_of_lt hq (finProdFinEquiv.symm ⟨b.1 - lkey, by omega⟩).1.2⟩
                  (finProdFinEquiv.symm ⟨b.1 - lkey, by omega⟩).2).symm
              · simp [hq]
          have houtK : ∀ q : Fin N', (fun b : Fin lkey => Sum.elim assign x (
              let qb := finProdFinEquiv.symm (finProdFinEquiv (q, (⟨lkey + vPay + b.1, by omega⟩ : Fin (2 * (lkey + vPay)))))
              if h1 : qb.2.1 < lkey then wireInKey qb.1 ⟨qb.2.1, h1⟩
              else if h2 : qb.2.1 < w then wireInPay qb.1 ⟨qb.2.1 - lkey, by omega⟩
              else if h3 : qb.2.1 < w + lkey then Sum.inl (Sum.inr (Sum.inr (Sum.inl (qb.1, ⟨qb.2.1 - w, by omega⟩))))
              else wireOutPay qb.1 ⟨qb.2.1 - (w + lkey), by omega⟩)) = outKeyA q := fun q => funext fun b => by
            have h := congrFun (houtR q) ⟨b.1, by omega⟩
            simpa [b.2] using h
          simp_rw [hinR, houtR, houtK]
          constructor
          · rintro ⟨π₂, hrec, hord⟩
            have hkey_eq : ∀ q : Fin N', outKeyA q = inKey₀ (π₂ q) := fun q => funext fun b => by
              have h := congrFun (hrec q) ⟨b.1, by omega⟩; simpa [b.2] using h
            have hpay_eq : ∀ q : Fin N', outPayA q = inPay₀ (π₂ q) := fun q => funext fun r => by
              have h := congrFun (hrec q) ⟨lkey + r.1, by omega⟩
              simp only [show ¬ (lkey + r.1 < lkey) by omega, ↓reduceDIte] at h
              have hsub : (⟨lkey + r.1 - lkey, by omega⟩ : Fin vPay) = r := Fin.ext (by dsimp only; omega)
              rwa [hsub] at h
            have hπ₂_eq : π₂ = π' := strictMono_range_unique (fun q => bitsToNat (inKey₀ q)) π₂ π'
              (fun q₁ q₂ hlt => by rw [← hkey_eq q₁, ← hkey_eq q₂]; exact hord q₁ q₂ hlt) hπ'_ord
            subst hπ₂_eq
            refine ⟨fun q b => congrFun (hkey_eq q) b, fun q r => ?_, ?_⟩
            · have h := congrFun (hpay_eq ⟨M + q.1, by omega⟩) r
              simp only [outPayA, inPay₀, π', Equiv.coe_fn_mk, show ¬ (M + q.1 < M) by omega, ↓reduceDIte] at h
              have hsub : (⟨M + q.1 - M, by omega⟩ : Fin (N' - M)) = q := Fin.ext (by dsimp only; omega)
              rwa [hsub] at h
            · funext idx
              let q : Fin M := ⟨idx.1 / β, Nat.div_lt_of_lt_mul (mul_comm M β ▸ idx.2)⟩
              let j : Fin β := ⟨idx.1 % β, Nat.mod_lt _ (by omega)⟩
              have hdiv : q.1 * β + j.1 = idx.1 := by rw [mul_comm]; exact Nat.div_add_mod idx.1 β
              have hidx : (⟨q.1 * β + j.1, mul_add_lt_mul_of_lt q.2 j.2⟩ : Fin (M * β)) = idx := Fin.ext hdiv
              rw [← hidx, canonPackSort_pack]
              apply slotBit_injective; funext b
              have h := congrFun (hpay_eq ⟨q.1, by omega⟩) (finProdFinEquiv (j, b))
              simp only [outPayA, inPay₀, π', Equiv.coe_fn_mk, q.2, Fin.is_lt, ↓reduceDIte,
                Equiv.symm_apply_apply] at h
              exact h
          · rintro ⟨hk, hp, hout⟩
            refine ⟨π', fun q => funext fun b => ?_, fun q₁ q₂ hlt => ?_⟩
            · by_cases hb : b.1 < lkey
              · simp only [hb, ↓reduceDIte]; exact hk q ⟨b.1, hb⟩
              · simp only [hb, ↓reduceDIte]
                by_cases hq : q.1 < M
                · simp only [outPayA, inPay₀, π', Equiv.coe_fn_mk, hq, Fin.is_lt, ↓reduceDIte, hout]
                  exact congrArg (fun s => slotBit s (finProdFinEquiv.symm ⟨b.1 - lkey, by omega⟩).2)
                    (canonPackSort_pack p σ β u M hβ inTape ⟨q.1, hq⟩
                      (finProdFinEquiv.symm ⟨b.1 - lkey, by omega⟩).1)
                · simp only [outPayA, inPay₀, π', Equiv.coe_fn_mk, hq, ↓reduceDIte]
                  exact hp ⟨q.1 - M, by omega⟩ ⟨b.1 - lkey, by omega⟩
            · have hk1 : outKeyA q₁ = inKey₀ (π' q₁) := funext (hk q₁)
              have hk2 : outKeyA q₂ = inKey₀ (π' q₂) := funext (hk q₂)
              rw [hk1, hk2]; exact hπ'_ord q₁ q₂ hlt
        rw [hsort_rew, mul_ite_one_zero]
        refine ite_one_zero_congr ?_
        constructor
        · rintro ⟨⟨hk, hp, hout⟩, _⟩
          refine ⟨funext fun v => ?_, hout⟩
          rcases v with c | q | ⟨q, b⟩ | ⟨q, r⟩
          · fin_cases c
            · exact hfix.1
            · exact hfix.2.1
          · exact hfix.2.2 q
          · exact hk q b
          · exact hp q r
        · rintro ⟨rfl, hout⟩
          exact ⟨⟨fun _ _ => rfl, fun _ _ => rfl, hout⟩, hfix_iff⟩
      · have hnot : ¬ (((assign (Sum.inl 0) == false) = true ∧
            (assign (Sum.inl 1) == true) = true) ∧
            ∀ q : Fin M, (assign (Sum.inr (Sum.inl q)) ==
              !x (finProdFinEquiv (⟨q.1 * β, by have := mul_add_lt_mul_of_lt q.2 (show 0 < β by omega); omega⟩, ⟨0, by omega⟩))) = true) := by
          intro h; apply hfix
          refine ⟨beq_iff_eq.mp h.1.1, beq_iff_eq.mp h.1.2, fun q => ?_⟩
          have hfl : x (finProdFinEquiv (⟨q.1 * β, by have := mul_add_lt_mul_of_lt q.2 (show 0 < β by omega); omega⟩, ⟨0, by omega⟩)) =
              (inTape ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt q.2 (show 0 < β by omega)⟩).1 := by
            have := decodeLeftTape_slotBit (M * β) (M * β) u x ⟨q.1 * β, by simpa using mul_add_lt_mul_of_lt q.2 (show 0 < β by omega)⟩ ⟨0, by omega⟩
            simpa [slotBit, inTape] using this.symm
          rw [← hfl]; exact beq_iff_eq.mp (h.2 q)
        have hne : assign ≠ assign₀ := by
          rintro rfl; exact hfix ⟨rfl, rfl, fun _ => rfl⟩
        rw [if_neg hnot, mul_zero, if_neg (by simp [hne])]
    · -- Size bound for `M ≥ 2`
      rw [if_neg hM1]
      have hsum : ∑ m : Unit ⊕ Fin 2 ⊕ Fin M, (A.net m).size = N_sort.size + 4 + 3 * M := by
        simp only [Fintype.sum_sum_type, Fin.sum_univ_two, A,
          Finset.sum_const, Finset.card_univ, Fintype.card_unique, Fintype.card_fin, smul_eq_mul,
          one_mul, pinNet, pred2Net, primNet_size]
        ring
      have hcard : Fintype.card (Fin 2 ⊕ Fin M ⊕ (Fin N' × Fin lkey) ⊕ (Fin (N' - M) × Fin vPay)) ≤
          2 + M + N' * lkey + N' * vPay := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        have : (N' - M) * vPay ≤ N' * vPay := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        omega
      have hext : (M * β + M * β) * (u + 1) ≤ 2 * N' * vPay := by
        calc (M * β + M * β) * (u + 1) = 2 * M * vPay := by dsimp only [vPay]; ring
          _ ≤ 2 * N' * vPay := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM_le_N')
      have hN'_pos : 1 ≤ N' := Nat.two_pow_pos _
      have h1 : N' ≤ N' * (lkey + vPay) := Nat.le_mul_of_pos_right _ (by dsimp only [lkey]; omega)
      rw [hsum, hSsize] at hNetSize
      have hdist : N' * (lkey + vPay) = N' * lkey + N' * vPay := by ring
      have h40 : 40 * N' * (lkey + vPay) = 40 * (N' * (lkey + vPay)) := by ring
      have h2 : 2 * N' * vPay = 2 * (N' * vPay) := by ring
      dsimp only [h', N', lkey, vPay] at hNetSize hcard hext hM_le_N' hN'_pos h1 hdist h40 h2 ⊢
      nlinarith only [hNetSize, hcard, hext, hM_le_N', hN'_pos, h1, hdist, h40, h2]

/-! ### Section 6.3.3: Trivalent network for one complete radix pass (`oneRadixPassNet_exists`) -/

private lemma oneRadixPassNet_exists (k : Type) [Field k] (p σ β u L : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ) (hL : 1 ≤ L) :
    ∃ N : TensorNet k ((L + ((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)),
      N.isTrivalent ∧
      (∀ x : Fin ((L + ((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) + 2 ^ σ * β)) * (u + 1)) → Bool,
        validDummies (decodeLeftTape L (((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) + 2 ^ σ * β)) u x) →
        N.eval x =
          if decodeRightTape L (((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) + 2 ^ σ * β)) u x =
              canonRadixPass p σ β u L hβ hβ_dvd hβ_le
                (decodeLeftTape L (((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) + 2 ^ σ * β)) u x)
          then 1 else 0) ∧
      N.size ≤
        3 * ((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) *
          (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
        3 * (if ((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) / β + 2 ^ σ) = 1 then
               20 * (β * (u + 1) + 1)
             else 3 * netVol k (sortFun k (Nat.clog 2 (((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) / β + 2 ^ σ))) (σ + 1) (β * (u + 1))) +
               40 * 2 ^ (Nat.clog 2 (((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) / β + 2 ^ σ))) * (σ + 1 + β * (u + 1))) +
        10 * (L + ((L + 2 ^ (2 * σ) - 1) / 2 ^ (2 * σ)) * (2 ^ (2 * σ) + 2 ^ σ * β) + 1) * (u + 1) := by
  let B₀ := 2 ^ (2 * σ)
  let b' := B₀ + 2 ^ σ * β
  let P := B₀ / β + 2 ^ σ
  let m₀ := (L + B₀ - 1) / B₀
  let L' := m₀ * b'
  let M := m₀ * P
  have hB0_pos : 0 < B₀ := Nat.two_pow_pos _
  have hb'_pos : 0 < b' := by omega
  have hgeom := blk_geom hβ hβ_dvd hβ_le
  have hPb : P * β = b' := hgeom.2.1
  have hML : M * β = L' := by dsimp only [M, L']; rw [mul_assoc, hPb]
  have hm₀_pos : 1 ≤ m₀ := by
    dsimp only [m₀]; rw [Nat.le_div_iff_mul_le hB0_pos]; omega
  have hM_pos : 1 ≤ M := Nat.mul_le_mul hm₀_pos hgeom.2.2.2
  obtain ⟨N_blk, hBtriv, hBeval, hBsize⟩ := blockRadixPassNet_exists k p σ β u hβ hβ_dvd hβ_le
  obtain ⟨N_ps, hPtriv, hPeval, hPsize⟩ := packSortNet_exists k p σ β u M hβ hM_pos
  let A : AbstractModNet k ((L + L') * (u + 1))
      (Unit ⊕ (Fin L' × Fin (u + 1))) (Unit ⊕ Fin m₀ ⊕ Unit) :=
    { arity
        | Sum.inl () => 1
        | Sum.inr (Sum.inl _) => (B₀ + b') * (u + 1)
        | Sum.inr (Sum.inr ()) => (M * β + M * β) * (u + 1)
      net
        | Sum.inl () => pinNet k false
        | Sum.inr (Sum.inl _) => N_blk
        | Sum.inr (Sum.inr ()) => N_ps
      triv
        | Sum.inl () => primNet_isTrivalent 1 (by omega) _
        | Sum.inr (Sum.inl _) => hBtriv
        | Sum.inr (Sum.inr ()) => hPtriv
      wire
        | Sum.inl (), _ => Sum.inl (Sum.inl ())
        | Sum.inr (Sum.inl m), q =>
            let ib := finProdFinEquiv.symm q
            if hi : ib.1.1 < B₀ then
              if hlt : m.1 * B₀ + ib.1.1 < L then
                Sum.inr (finProdFinEquiv (⟨m.1 * B₀ + ib.1.1, by omega⟩, ib.2))
              else Sum.inl (Sum.inl ())
            else
              Sum.inl (Sum.inr (⟨m.1 * b' + (ib.1.1 - B₀), by
                have := mul_add_lt_mul_of_lt m.2 (show ib.1.1 - B₀ < b' by omega); omega⟩, ib.2))
        | Sum.inr (Sum.inr ()), q =>
            let ib := finProdFinEquiv.symm q
            if hi : ib.1.1 < M * β then
              Sum.inl (Sum.inr (⟨ib.1.1, hML ▸ hi⟩, ib.2))
            else
              Sum.inr (finProdFinEquiv (⟨L + (ib.1.1 - M * β), by omega⟩, ib.2)) }
  obtain ⟨Net, hNetTriv, hNetEval, hNetSize⟩ := A.compile_exists_size3
  refine ⟨Net, hNetTriv, ?_, ?_⟩
  · intro x hv
    rw [hNetEval, AbstractModNet.eval]
    let inTape := decodeLeftTape L L' u x
    let outTape := decodeRightTape L L' u x
    let mid₀ := canonRadixMid p σ β u L hβ hβ_dvd hβ_le inTape
    let assign₀ : (Unit ⊕ (Fin L' × Fin (u + 1))) → Bool :=
      Sum.elim (fun _ => false) (fun ib => slotBit (mid₀ ib.1) ib.2)
    refine sum_eq_unique_ite assign₀ fun assign => ?_
    simp only [Fintype.prod_sum_type, Fintype.prod_unique, A, pinNet, primNet_eval, Sum.elim_inl]
    by_cases hc0 : assign (Sum.inl ()) = false
    · have hpin : boolInd k (assign (Sum.inl ()) == false) = 1 := by simp [hc0, boolInd]
      rw [hpin, one_mul]
      let midA : Fin L' → Slot u := fun i => bitsToSlot fun b => assign (Sum.inr (i, b))
      have hblk_ev : ∀ m : Fin m₀,
          N_blk.eval (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inl m)) q)) =
          if (fun r : Fin b' => midA ⟨m.1 * b' + r.1, mul_add_lt_mul_of_lt m.2 r.2⟩) =
              canonBlockOut p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape m.1)
          then 1 else 0 := by
        intro m
        have hL_eq : decodeLeftTape B₀ b' u (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inl m)) q)) =
            padBlockSlice σ inTape m.1 := by
          funext i; apply slotBit_injective; funext b
          rw [decodeLeftTape_slotBit]
          dsimp only [A]; simp only [Equiv.symm_apply_apply]
          simp only [i.2, ↓reduceDIte, padBlockSlice]
          by_cases hlt : m.1 * B₀ + i.1 < L
          · dsimp only [B₀] at hlt ⊢
            simp only [hlt, ↓reduceDIte, Sum.elim_inr]
            exact (decodeLeftTape_slotBit L L' u x ⟨m.1 * 2 ^ (2 * σ) + i.1, hlt⟩ b).symm
          · dsimp only [B₀] at hlt ⊢
            simp only [hlt, ↓reduceDIte, Sum.elim_inl, hc0]
            by_cases hb0 : b.1 = 0 <;> simp [slotBit, hb0]
        have hR_eq : decodeRightTape B₀ b' u (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inl m)) q)) =
            fun r : Fin b' => midA ⟨m.1 * b' + r.1, mul_add_lt_mul_of_lt m.2 r.2⟩ := by
          funext r; apply slotBit_injective; funext b
          rw [decodeRightTape_slotBit]
          dsimp only [A]; simp only [Equiv.symm_apply_apply]
          simp only [show ¬ (B₀ + r.1 < B₀) by omega, ↓reduceDIte, Sum.elim_inl]
          have hsub : B₀ + r.1 - B₀ = r.1 := by omega
          simp only [hsub, midA, slotBit_bitsToSlot]
        have h := hBeval (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inl m)) q))
          (by rw [hL_eq]; exact padBlockSlice_validDummies σ inTape hv m.1)
        rw [hL_eq, hR_eq] at h; exact h
      have hprod_blk : (∏ m : Fin m₀, N_blk.eval (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inl m)) q))) =
          if ∀ m : Fin m₀, (fun r : Fin b' => midA ⟨m.1 * b' + r.1, mul_add_lt_mul_of_lt m.2 r.2⟩) =
              canonBlockOut p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape m.1)
          then 1 else 0 := by
        simp_rw [hblk_ev]; exact (prod_ite_one_zero _).trans (ite_one_zero_congr Iff.rfl)
      change (∏ m : Fin m₀, N_blk.eval (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inl m)) q))) *
          N_ps.eval (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inr ())) q)) = _
      rw [hprod_blk]
      by_cases hmid : midA = mid₀
      · have hall_blk : ∀ m : Fin m₀,
            (fun r : Fin b' => midA ⟨m.1 * b' + r.1, mul_add_lt_mul_of_lt m.2 r.2⟩) =
              canonBlockOut p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape m.1) := by
          intro m; funext r; rw [hmid]; dsimp only [mid₀, canonRadixMid]
          have hdiv : (m.1 * b' + r.1) / b' = m.1 := by
            rw [mul_comm m.1 b', Nat.mul_add_div hb'_pos, Nat.div_eq_of_lt r.2, add_zero]
          have hmod : (m.1 * b' + r.1) % b' = r.1 := by
            rw [mul_comm m.1 b', Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
          rw [hdiv]; congr 1; exact Fin.ext hmod
        rw [if_pos hall_blk, one_mul]
        have hps_L : decodeLeftTape (M * β) (M * β) u (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inr ())) q)) =
            fun idx : Fin (M * β) => mid₀ ⟨idx.1, by change idx.1 < L'; rw [← hML]; exact idx.2⟩ := by
          funext idx; apply slotBit_injective; funext b
          rw [decodeLeftTape_slotBit]
          dsimp only [A]; simp only [Equiv.symm_apply_apply]
          simp only [idx.2, ↓reduceDIte, Sum.elim_inl]
          have h := congrArg (fun s => slotBit s b) (congrFun hmid ⟨idx.1, by rw [← hML]; exact idx.2⟩)
          simpa [midA, slotBit_bitsToSlot] using h
        have hps_R : decodeRightTape (M * β) (M * β) u (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inr ())) q)) =
            fun idx : Fin (M * β) => outTape ⟨idx.1, by rw [← hML]; exact idx.2⟩ := by
          funext idx; apply slotBit_injective; funext b
          rw [decodeRightTape_slotBit]
          dsimp only [A]; simp only [Equiv.symm_apply_apply]
          simp only [show ¬ (M * β + idx.1 < M * β) by omega, ↓reduceDIte, Sum.elim_inr]
          have hsub : M * β + idx.1 - M * β = idx.1 := by omega
          simp only [hsub]
          exact (decodeRightTape_slotBit L L' u x ⟨idx.1, by rw [← hML]; exact idx.2⟩ b).symm
        have hmid_vd := (canonRadixMid_spec p σ β u L hβ hβ_dvd hβ_le inTape hv).1
        have hps_ev := hPeval (fun q => Sum.elim assign x (A.wire (Sum.inr (Sum.inr ())) q))
          (by rw [hps_L]; exact hmid_vd)
        rw [hps_L, hps_R] at hps_ev
        rw [hps_ev]
        refine ite_one_zero_congr ?_
        have hassign_eq : assign = assign₀ := by
          funext v; rcases v with ⟨⟩ | ⟨i, b⟩
          · exact hc0
          · have h1 := congrFun hmid i
            have h2 := congrArg (fun s => slotBit s b) h1
            simpa [midA, slotBit_bitsToSlot, assign₀] using h2
        rw [hassign_eq]; simp only [true_and]
        constructor
        · intro heq; funext i
          have h := congrFun heq ⟨i.1, by rw [hML]; exact i.2⟩
          simpa [canonRadixPass, mid₀] using h
        · intro heq; funext idx
          have h := congrFun heq ⟨idx.1, by change idx.1 < L'; rw [← hML]; exact idx.2⟩
          simpa [canonRadixPass, mid₀] using h
      · have hnot_blk : ¬ (∀ m : Fin m₀,
            (fun r : Fin b' => midA ⟨m.1 * b' + r.1, mul_add_lt_mul_of_lt m.2 r.2⟩) =
              canonBlockOut p σ β u hβ hβ_dvd hβ_le (padBlockSlice σ inTape m.1)) := by
          intro hall; apply hmid; funext idx
          let m : Fin m₀ := ⟨idx.1 / b', Nat.div_lt_of_lt_mul (mul_comm m₀ b' ▸ idx.2)⟩
          let r : Fin b' := ⟨idx.1 % b', Nat.mod_lt _ hb'_pos⟩
          have hdiv : m.1 * b' + r.1 = idx.1 := by rw [mul_comm]; exact Nat.div_add_mod idx.1 b'
          have h1 := congrFun (hall m) r
          have hidx : (⟨m.1 * b' + r.1, mul_add_lt_mul_of_lt m.2 r.2⟩ : Fin L') = idx := Fin.ext hdiv
          rw [hidx] at h1; exact h1
        have hne : assign ≠ assign₀ := by
          rintro rfl; apply hmid; funext i; exact bitsToSlot_slotBit (mid₀ i)
        rw [if_neg hnot_blk, zero_mul, if_neg (by simp [hne])]
    · have hpin : boolInd k (assign (Sum.inl ()) == false) = 0 := by simp [hc0, boolInd]
      have hne : assign ≠ assign₀ := fun h => hc0 (by rw [h]; rfl)
      rw [hpin, zero_mul, if_neg (by simp [hne])]
  · -- Size bound
    have hsum : ∑ m : Unit ⊕ Fin m₀ ⊕ Unit, (A.net m).size = 2 + m₀ * N_blk.size + N_ps.size := by
      simp only [Fintype.sum_sum_type, A, Finset.sum_const, Finset.card_univ,
        Fintype.card_unique, Fintype.card_fin, smul_eq_mul, one_mul, pinNet, primNet_size]
      ring
    have hcard : Fintype.card (Unit ⊕ (Fin L' × Fin (u + 1))) = 1 + L' * (u + 1) := by simp
    rw [hsum, hcard] at hNetSize
    have h1 : 3 * (m₀ * N_blk.size) ≤
        3 * m₀ * (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) := by
      calc 3 * (m₀ * N_blk.size) = (3 * m₀) * N_blk.size := by ring
        _ ≤ (3 * m₀) * _ := Nat.mul_le_mul_left _ hBsize
    have h2 : 3 * N_ps.size ≤ 3 * (if M = 1 then 20 * (β * (u + 1) + 1)
        else 3 * netVol k (sortFun k (Nat.clog 2 M) (σ + 1) (β * (u + 1))) +
          40 * 2 ^ (Nat.clog 2 M) * (σ + 1 + β * (u + 1))) :=
      Nat.mul_le_mul_left 3 hPsize
    have h3 : 7 + L' * (u + 1) + (L + L') * (u + 1) ≤ 10 * (L + L' + 1) * (u + 1) := by
      have hL' : L' * (u + 1) ≤ (L + L' + 1) * (u + 1) := Nat.mul_le_mul_right _ (by omega)
      have hLL' : (L + L') * (u + 1) ≤ (L + L' + 1) * (u + 1) := Nat.mul_le_mul_right _ (by omega)
      have h7 : 7 ≤ 7 * (L + L' + 1) * (u + 1) := by
        have hpos : 1 ≤ (L + L' + 1) * (u + 1) := Nat.mul_pos (by omega) (by omega)
        rw [mul_assoc]; omega
      nlinarith only [hL', hLL', h7]
    dsimp only [m₀, M, L', b', B₀, P] at h1 h2 h3 hNetSize ⊢
    omega

/-! ### Section 6.3.4: Multi-pass radix network for `Tag(h, v)` -/

private lemma finalTape_scan_helpers {h v n_p σ Lfin : ℕ} (_hnp : h + 1 ≤ n_p * σ)
    (finalTape : Fin Lfin → Slot (n_p * σ + v))
    (hreals_len : (realsList finalTape).length = 2 ^ (h + 1)) :
    let realCnt (k : ℕ) : ℕ := ((List.finRange Lfin).take k |>.filter (fun m => (finalTape m).1)).length
    let cnt₀ (k : Fin (Lfin + 1)) : Fin (h + 1) → Bool := natToBits (h + 1) (realCnt k.1 % 2 ^ (h + 1))
    let lastPay₀ (k : Fin (Lfin + 1)) : Fin v → Bool :=
      Nat.rec (fun _ => false)
        (fun m acc => if hm : m < Lfin then
            (if (finalTape ⟨m, hm⟩).1 then (fun b => (finalTape ⟨m, hm⟩).2 ⟨n_p * σ + b.1, by omega⟩)
             else acc) else acc) k.1
    (∀ n : Fin Lfin, realCnt (n.1 + 1) = if (finalTape n).1 then realCnt n.1 + 1 else realCnt n.1) ∧
    (∀ n : Fin Lfin, (finalTape n).1 = true → realCnt n.1 < 2 ^ (h + 1)) ∧
    (∀ n : Fin Lfin, cnt₀ n.succ =
      if (finalTape n).1 then natToBits (h + 1) ((bitsToNat (cnt₀ n.castSucc) + 1) % 2 ^ (h + 1))
      else cnt₀ n.castSucc) ∧
    (∀ m n : Fin Lfin, m < n → (finalTape m).1 = true → realCnt m.1 + 1 = realCnt n.1 →
      lastPay₀ n.castSucc = fun b => (finalTape m).2 ⟨n_p * σ + b.1, by omega⟩) ∧
    (∀ n : Fin Lfin, 0 < realCnt n.1 →
      ∃ m : Fin Lfin, m < n ∧ (finalTape m).1 = true ∧ realCnt m.1 + 1 = realCnt n.1 ∧
        lastPay₀ n.castSucc = fun b => (finalTape m).2 ⟨n_p * σ + b.1, by omega⟩) := by
  dsimp only
  let realCnt (k : ℕ) : ℕ := ((List.finRange Lfin).take k |>.filter (fun m => (finalTape m).1)).length
  let cnt₀ (k : Fin (Lfin + 1)) : Fin (h + 1) → Bool := natToBits (h + 1) (realCnt k.1 % 2 ^ (h + 1))
  let lastPay₀ (k : Fin (Lfin + 1)) : Fin v → Bool :=
    Nat.rec (fun _ => false)
      (fun m acc => if hm : m < Lfin then
          (if (finalTape ⟨m, hm⟩).1 then (fun b => (finalTape ⟨m, hm⟩).2 ⟨n_p * σ + b.1, by omega⟩)
           else acc) else acc) k.1
  have hstep : ∀ n : Fin Lfin, realCnt (n.1 + 1) = if (finalTape n).1 then realCnt n.1 + 1 else realCnt n.1 := by
    intro n; dsimp only [realCnt]
    have htk : (List.finRange Lfin).take (n.1 + 1) = (List.finRange Lfin).take n.1 ++ [n] := by
      rw [List.take_succ_eq_append_getElem (by simp)]; simp
    rw [htk, List.filter_append, List.length_append]
    cases hf : (finalTape n).1 <;> simp [hf]
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ Lfin → realCnt a ≤ realCnt b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_refl _
      · have hprev := ih (by omega) (by omega)
        have hs := hstep ⟨b, by omega⟩
        dsimp only at hs
        split_ifs at hs <;> omega
  have hlt_real : ∀ n : Fin Lfin, (finalTape n).1 = true → realCnt n.1 < 2 ^ (h + 1) := by
    intro n hnt
    have hsp := list_take_split_getElem (List.finRange Lfin) (n := n.1) (by simp)
    have hget : (List.finRange Lfin)[n.1]'(by simp) = n := by simp
    rw [hget] at hsp
    have hlen_tot : ((List.finRange Lfin).filter (fun m => (finalTape m).1)).length = 2 ^ (h + 1) := by
      simpa [realsList] using hreals_len
    have h1 : ((List.finRange Lfin).filter (fun m => (finalTape m).1)).length =
        realCnt n.1 + 1 + ((List.finRange Lfin).drop (n.1 + 1) |>.filter (fun m => (finalTape m).1)).length := by
      conv_lhs => rw [hsp]
      rw [List.filter_append, List.filter_cons, hnt]; simp [realCnt]; omega
    omega
  have hcnt_step : ∀ n : Fin Lfin, cnt₀ n.succ =
      if (finalTape n).1 then natToBits (h + 1) ((bitsToNat (cnt₀ n.castSucc) + 1) % 2 ^ (h + 1))
      else cnt₀ n.castSucc := by
    intro n
    have hs := hstep n
    have hmod_lt : realCnt n.1 % 2 ^ (h + 1) < 2 ^ (h + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    dsimp only [cnt₀]; simp only [Fin.val_succ, Fin.val_castSucc]
    rw [hs, bitsToNat_natToBits hmod_lt]
    cases hf : (finalTape n).1
    · simp
    · simp only [↓reduceIte]
      have heq : (realCnt n.1 + 1) % 2 ^ (h + 1) = (realCnt n.1 % 2 ^ (h + 1) + 1) % 2 ^ (h + 1) := by
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [heq]
  have hlp_prev : ∀ m n : Fin Lfin, m < n → (finalTape m).1 = true → realCnt m.1 + 1 = realCnt n.1 →
      lastPay₀ n.castSucc = fun b => (finalTape m).2 ⟨n_p * σ + b.1, by omega⟩ := by
    intro m n hmn hmt hrc
    have hzero_between : ∀ t : Fin Lfin, m.1 < t.1 → t.1 < n.1 → (finalTape t).1 = false := by
      intro t hmt' htn'
      by_contra ht
      have htt : (finalTape t).1 = true := by cases h' : (finalTape t).1 <;> simp_all
      have h1 := hstep m; rw [if_pos hmt] at h1
      have h2 := hmono (m.1 + 1) t.1 (by omega) (by omega)
      have h3 := hstep t; rw [if_pos htt] at h3
      have h4 := hmono (t.1 + 1) n.1 (by omega) (by omega)
      omega
    have hind : ∀ d : ℕ, ∀ hd : m.1 + 1 + d ≤ n.1,
        lastPay₀ ⟨m.1 + 1 + d, by omega⟩ = fun b => (finalTape m).2 ⟨n_p * σ + b.1, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _; dsimp only [lastPay₀]; simp [m.2, hmt]
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        let t : Fin Lfin := ⟨m.1 + 1 + d, by omega⟩
        have htf := hzero_between t (by dsimp only [t]; omega) (by dsimp only [t]; omega)
        have h1 : lastPay₀ ⟨m.1 + 1 + (d + 1), by omega⟩ = lastPay₀ ⟨(m.1 + 1 + d) + 1, by omega⟩ := rfl
        rw [h1]; dsimp only [lastPay₀]; simp only [show m.1 + 1 + d < Lfin by omega, ↓reduceDIte]
        have htf' : (finalTape ⟨m.1 + 1 + d, by omega⟩).1 = false := htf
        rw [htf']; exact hprev
    have hfin := hind (n.1 - (m.1 + 1)) (by omega)
    have hidx : (⟨m.1 + 1 + (n.1 - (m.1 + 1)), by omega⟩ : Fin (Lfin + 1)) = n.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rwa [hidx] at hfin
  have hlp_ex : ∀ k (hk : k ≤ Lfin), 0 < realCnt k →
      ∃ m : Fin Lfin, m.1 < k ∧ (finalTape m).1 = true ∧ realCnt m.1 + 1 = realCnt k ∧
        lastPay₀ ⟨k, by omega⟩ = fun b => (finalTape m).2 ⟨n_p * σ + b.1, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _ hpos; simp [realCnt] at hpos
    | succ k ih =>
      intro hk hpos
      let t : Fin Lfin := ⟨k, by omega⟩
      have hs := hstep t
      cases htf : (finalTape t).1
      · rw [htf] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        dsimp only [t] at hs
        have hpos' : 0 < realCnt k := by omega
        obtain ⟨m, hm, hmt, hmc, hlp⟩ := ih (by omega) hpos'
        refine ⟨m, by omega, hmt, by omega, ?_⟩
        dsimp only [lastPay₀]; simp only [show k < Lfin by omega, ↓reduceDIte]
        have htf' : (finalTape ⟨k, by omega⟩).1 = false := htf
        rw [htf']; exact hlp
      · rw [htf] at hs; simp only [↓reduceIte] at hs
        refine ⟨t, by dsimp only [t]; omega, htf, hs.symm, ?_⟩
        dsimp only [lastPay₀]; simp only [show k < Lfin by omega, ↓reduceDIte]
        have htf' : (finalTape ⟨k, by omega⟩).1 = true := htf
        rw [htf']; rfl
  exact ⟨hstep, hlt_real, hcnt_step, hlp_prev, fun n hpos => hlp_ex n.1 (by omega) hpos⟩

private noncomputable def canonRadixIter (h σ β u : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (tape0 : Fin (tapeLen h σ β 0) → Slot u) :
    (r : ℕ) → Fin (tapeLen h σ β r) → Slot u
  | 0 => tape0
  | r + 1 => canonRadixPass r σ β u (tapeLen h σ β r) hβ hβ_dvd hβ_le
      (canonRadixIter h σ β u hβ hβ_dvd hβ_le tape0 r)

private lemma radixTagNet_exists (k : Type) [Field k] (h v σ β n_p : ℕ)
    (hβ : 1 ≤ β) (hβ_dvd : β ∣ 2 ^ (2 * σ)) (hβ_le : β ≤ 2 ^ σ)
    (hnp1 : 1 ≤ n_p) (hnp : h + 1 ≤ n_p * σ) :
    let u := n_p * σ + v
    let B₀ := 2 ^ (2 * σ)
    let P := B₀ / β + 2 ^ σ
    let L (r : ℕ) := tapeLen h σ β r
    let m₀ (r : ℕ) := (L r + B₀ - 1) / B₀
    let M (r : ℕ) := m₀ r * P
    let passBound (r : ℕ) :=
      3 * m₀ r * (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
      3 * (if M r = 1 then 20 * (β * (u + 1) + 1)
           else 3 * netVol k (sortFun k (Nat.clog 2 (M r)) (σ + 1) (β * (u + 1))) +
             40 * 2 ^ (Nat.clog 2 (M r)) * (σ + 1 + β * (u + 1))) +
      10 * (L r + L (r + 1) + 1) * (u + 1)
    netVol k (tagFun k h v) ≤
      3 * (∑ r : Fin n_p, passBound r.1) +
      (∑ r : Fin n_p, L (r.1 + 1) * (u + 1)) +
      2000 * L n_p * (h + v + 1) +
      2 ^ h * (h + 2 * v) := by
  dsimp only
  let u := n_p * σ + v
  let B₀ := 2 ^ (2 * σ)
  let P := B₀ / β + 2 ^ σ
  let L (r : ℕ) := tapeLen h σ β r
  let Lfin := L n_p
  let rLast : Fin n_p := ⟨n_p - 1, by omega⟩
  have hrLast : rLast.1 + 1 = n_p := by dsimp only [rLast]; omega
  -- Pick `n_p` radix-pass networks
  have hpass : ∀ r : Fin n_p,
      ∃ N : TensorNet k ((L r.1 + L (r.1 + 1)) * (u + 1)),
        N.isTrivalent ∧
        (∀ x : Fin ((L r.1 + L (r.1 + 1)) * (u + 1)) → Bool,
          validDummies (decodeLeftTape (L r.1) (L (r.1 + 1)) u x) →
          N.eval x =
            if decodeRightTape (L r.1) (L (r.1 + 1)) u x =
                canonRadixPass r.1 σ β u (L r.1) hβ hβ_dvd hβ_le
                  (decodeLeftTape (L r.1) (L (r.1 + 1)) u x)
            then 1 else 0) ∧
        N.size ≤
          3 * ((L r.1 + B₀ - 1) / B₀) *
            (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
          3 * (if ((L r.1 + B₀ - 1) / B₀) * P = 1 then 20 * (β * (u + 1) + 1)
               else 3 * netVol k (sortFun k (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) (σ + 1) (β * (u + 1))) +
                 40 * 2 ^ (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) * (σ + 1 + β * (u + 1))) +
          10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) :=
    fun r => by
      obtain ⟨N, htr, hev, hsz⟩ := oneRadixPassNet_exists k r.1 σ β u (L r.1) hβ hβ_dvd hβ_le (tapeLen_pos h σ β r.1)
      exact ⟨N, htr, fun x hv => (hev x hv).trans (ite_one_zero_congr Iff.rfl), hsz⟩
  let passNet (r : Fin n_p) := (hpass r).choose
  have hP_triv : ∀ r, (passNet r).isTrivalent := fun r => (hpass r).choose_spec.1
  have hP_eval := fun r => (hpass r).choose_spec.2.1
  have hP_size := fun r => (hpass r).choose_spec.2.2
  -- Define `IntVar` and `Mod` for the full multi-pass network
  let IV := Fin 2 ⊕ ((r : Fin n_p) × (Fin (L (r.1 + 1)) × Fin (u + 1))) ⊕
    (Fin (Lfin + 1) × Fin (h + 1)) ⊕ (Fin (Lfin + 1) × Fin v) ⊕ Fin Lfin
  let wC0 : IV ⊕ Fin (2 ^ h * (h + 2 * v)) := Sum.inl (Sum.inl 0)
  let wC1 : IV ⊕ Fin (2 ^ h * (h + 2 * v)) := Sum.inl (Sum.inl 1)
  let wInit (i : Fin (L 0)) (b : Fin (u + 1)) : IV ⊕ Fin (2 ^ h * (h + 2 * v)) :=
    if hb0 : b.1 = 0 then wC1
    else if hi : i.1 < 2 ^ h then
      let b' := b.1 - 1
      if h0 : b' = 0 then wC0
      else if h1 : b' < h + 1 then Sum.inr (finProdFinEquiv (⟨i.1, hi⟩, ⟨b' - 1, by omega⟩))
      else if h2 : b' < n_p * σ then wC0
      else Sum.inr (finProdFinEquiv (⟨i.1, hi⟩, ⟨h + (b' - n_p * σ), by omega⟩))
    else
      let b' := b.1 - 1
      if h0 : b' = 0 then wC1
      else if h1 : b' < h + 1 then
        if natToBits h (i.1 - 2 ^ h) ⟨b' - 1, by omega⟩ then wC1 else wC0
      else if h2 : b' < n_p * σ then wC0
      else Sum.inr (finProdFinEquiv (⟨i.1 - 2 ^ h, by have hi_lt : i.1 < 2 * 2 ^ h := i.2; omega⟩,
        ⟨h + v + (b' - n_p * σ), by omega⟩))
  let wTape (r : ℕ) (hr : r ≤ n_p) : Fin (L r) → Fin (u + 1) → IV ⊕ Fin (2 ^ h * (h + 2 * v)) :=
    match r with
    | 0 => wInit
    | r' + 1 => fun i b => Sum.inl (Sum.inr (Sum.inl ⟨⟨r', by omega⟩, (i, b)⟩))
  let wFin (n : Fin Lfin) (b : Fin (u + 1)) : IV ⊕ Fin (2 ^ h * (h + 2 * v)) :=
    Sum.inl (Sum.inr (Sum.inl ⟨rLast, (⟨n.1, by rw [hrLast]; exact n.2⟩, b)⟩))
  let wFinFlag (n : Fin Lfin) := wFin n ⟨0, by omega⟩
  let ModT := (Fin 2 ⊕ Fin n_p) ⊕
    (Fin (h + 1) ⊕ Fin v ⊕ Fin Lfin ⊕ (Fin Lfin × Fin v)) ⊕
    ((Fin Lfin × Fin (h + 1)) ⊕ Fin Lfin ⊕ (Fin Lfin × Fin v))
  let A : AbstractModNet k (2 ^ h * (h + 2 * v)) IV ModT :=
    { arity
        | Sum.inl (Sum.inl _) => 1
        | Sum.inl (Sum.inr r) => (L r.1 + L (r.1 + 1)) * (u + 1)
        | Sum.inr (Sum.inl (Sum.inl _)) => 1
        | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => 1
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl _)))) => 1 + 2 * (h + 1)
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr _)))) => 4
        | Sum.inr (Sum.inr (Sum.inl _)) => 3
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 3
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 3
      net
        | Sum.inl (Sum.inl ⟨0, _⟩) => pinNet k false
        | Sum.inl (Sum.inl ⟨_ + 1, _⟩) => pinNet k true
        | Sum.inl (Sum.inr r) => passNet r
        | Sum.inr (Sum.inl (Sum.inl _)) => pinNet k false
        | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => pinNet k false
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl _)))) => incOrKeepNet k (h + 1)
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr _)))) => muxBitNet k
        | Sum.inr (Sum.inr (Sum.inl _)) => pred3Net k (fun fl kb cb => !fl || (kb == cb))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => gate3Net k (· && ·)
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => pred3Net k (fun chk pb lb => !chk || (pb == lb))
      triv m := by
        rcases m with (⟨⟨_ | _, _⟩⟩ | r) | (_ | _ | _ | _) | (_ | _ | _)
        · exact primNet_isTrivalent 1 (by omega) _
        · exact primNet_isTrivalent 1 (by omega) _
        · exact hP_triv r
        · exact primNet_isTrivalent 1 (by omega) _
        · exact primNet_isTrivalent 1 (by omega) _
        · exact incOrKeepNet_isTrivalent k (h + 1)
        · exact muxBitNet_isTrivalent k
        · exact primNet_isTrivalent 3 (by omega) _
        · exact primNet_isTrivalent 3 (by omega) _
        · exact primNet_isTrivalent 3 (by omega) _
      wire
        | Sum.inl (Sum.inl c), _ => Sum.inl (Sum.inl c)
        | Sum.inl (Sum.inr r), q =>
            let ib := finProdFinEquiv.symm q
            if hi : ib.1.1 < L r.1 then wTape r.1 (by omega) ⟨ib.1.1, hi⟩ ib.2
            else Sum.inl (Sum.inr (Sum.inl ⟨r, (⟨ib.1.1 - L r.1, by omega⟩, ib.2)⟩))
        | Sum.inr (Sum.inl (Sum.inl b)), _ => Sum.inl (Sum.inr (Sum.inr (Sum.inl (0, b))))
        | Sum.inr (Sum.inl (Sum.inr (Sum.inl b))), _ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, b)))))
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl n)))), q =>
            if hq0 : q.1 = 0 then wFinFlag n
            else if hq1 : q.1 < 1 + (h + 1) then
              Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨q.1 - 1, by omega⟩))))
            else Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.succ, ⟨q.1 - (1 + (h + 1)), by have hq : q.1 < 1 + 2 * (h + 1) := q.2; omega⟩))))
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (n, b))))), ⟨0, _⟩ => wFinFlag n
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (n, b))))), ⟨1, _⟩ =>
            wFin n ⟨n_p * σ + b.1 + 1, by omega⟩
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (n, b))))), ⟨2, _⟩ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (n.castSucc, b)))))
        | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (n, b))))), ⟨3, _⟩ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (n.succ, b)))))
        | Sum.inr (Sum.inr (Sum.inl (n, b))), ⟨0, _⟩ => wFinFlag n
        | Sum.inr (Sum.inr (Sum.inl (n, b))), ⟨1, _⟩ => wFin n ⟨b.1 + 1, by omega⟩
        | Sum.inr (Sum.inr (Sum.inl (n, b))), ⟨2, _⟩ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, b))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl n))), ⟨0, _⟩ => wFinFlag n
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl n))), ⟨1, _⟩ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨0, by omega⟩))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl n))), ⟨2, _⟩ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr n))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b)))), ⟨0, _⟩ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr n))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b)))), ⟨1, _⟩ =>
            wFin n ⟨n_p * σ + b.1 + 1, by omega⟩
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (n, b)))), ⟨2, _⟩ =>
            Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (n.castSucc, b))))) }
  -- Prove `A.eval = tagFun k h v`
  have heval : A.eval = tagFun k h v := by
    funext input
    rw [AbstractModNet.eval]
    let tagBits (i : Fin (2 ^ h)) (b : Fin h) : Bool := input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    let xPay (i : Fin (2 ^ h)) (b : Fin v) : Bool := input (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))
    let yPay (j : Fin (2 ^ h)) (b : Fin v) : Bool := input (finProdFinEquiv (j, ⟨h + v + b.1, by omega⟩))
    let recIn (i : Fin (2 ^ h)) : Fin u → Bool := fun b =>
      if h0 : b.1 = 0 then false
      else if h1 : b.1 < h + 1 then tagBits i ⟨b.1 - 1, by omega⟩
      else if h2 : b.1 < n_p * σ then false
      else xPay i ⟨b.1 - n_p * σ, by omega⟩
    let recOut (j : Fin (2 ^ h)) : Fin u → Bool := fun b =>
      if h0 : b.1 = 0 then true
      else if h1 : b.1 < h + 1 then natToBits h j.1 ⟨b.1 - 1, by omega⟩
      else if h2 : b.1 < n_p * σ then false
      else yPay j ⟨b.1 - n_p * σ, by omega⟩
    let initReals : List (Fin u → Bool) :=
      (List.finRange (2 ^ h)).map recIn ++ (List.finRange (2 ^ h)).map recOut
    let tape0 : Fin (L 0) → Slot u := fun i =>
      if hi : i.1 < 2 ^ h then (true, recIn ⟨i.1, hi⟩)
      else (true, recOut ⟨i.1 - 2 ^ h, by have hi_lt : i.1 < 2 * 2 ^ h := i.2; omega⟩)
    let canonTape : (r : ℕ) → Fin (L r) → Slot u :=
      canonRadixIter h σ β u hβ hβ_dvd hβ_le tape0
    have hcanon_prop : ∀ r : ℕ, validDummies (canonTape r) ∧
        realsList (canonTape r) =
          Nat.rec initReals (fun p acc => bucketSort (2 ^ σ) (recDigitNat p σ u) acc) r := by
      intro r
      induction r with
      | zero =>
        refine ⟨fun i hf => by dsimp only [canonTape, canonRadixIter, tape0] at hf; split_ifs at hf, ?_⟩
        dsimp only [canonTape, canonRadixIter]; unfold realsList
        have hall_t : ∀ i : Fin (L 0), (tape0 i).1 = true := fun i => by dsimp only [tape0]; split_ifs <;> rfl
        have hfil : (List.finRange (L 0)).filter (fun i => (tape0 i).1) = List.finRange (L 0) :=
          List.filter_eq_self.mpr fun i _ => hall_t i
        rw [hfil]
        have hsplit : List.finRange (L 0) =
            (List.finRange (2 ^ h)).map (fun i : Fin (2 ^ h) => (⟨i.1, by dsimp only [L, tapeLen]; omega⟩ : Fin (L 0))) ++
            (List.finRange (2 ^ h)).map (fun j : Fin (2 ^ h) => (⟨2 ^ h + j.1, by dsimp only [L, tapeLen]; omega⟩ : Fin (L 0))) := by
          refine List.ext_getElem (by
            rw [List.length_finRange, List.length_append, List.length_map, List.length_map, List.length_finRange]
            dsimp only [L, tapeLen]; omega) fun m hm1 hm2 => ?_
          by_cases hm : m < 2 ^ h
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]; simp; omega
        rw [hsplit, List.map_append, List.map_map, List.map_map]
        congr 1
        · refine List.map_congr_left fun i _ => by simp [tape0, i.2]
        · refine List.map_congr_left fun j _ => by
            simp only [Function.comp_def, tape0, show ¬ (2 ^ h + j.1 < 2 ^ h) by omega, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
      | succ r ih =>
        have hsp := canonRadixPass_spec r σ β u (L r) hβ hβ_dvd hβ_le (canonTape r) ih.1
        exact ⟨hsp.1, hsp.2.trans (congrArg (bucketSort (2 ^ σ) (recDigitNat r σ u)) ih.2)⟩
    let finalTape : Fin Lfin → Slot u := canonTape n_p
    have hreals_fin : realsList finalTape = bucketSort (2 ^ (n_p * σ)) (lowBitsNat (n_p * σ) u) initReals :=
      (hcanon_prop n_p).2.trans (multiPass_bucketSort σ u initReals n_p)
    have hreals_len : (realsList finalTape).length = 2 ^ (h + 1) := by
      rw [hreals_fin, bucketSort_length _ _ _ (fun _ _ => lowBitsNat_lt _ _ _)]
      simp [initReals, pow_succ']; omega
    have hscan_h := finalTape_scan_helpers hnp finalTape hreals_len
    dsimp only at hscan_h
    obtain ⟨hrc_step, hrc_lt, hcnt_step, hlp_prev, hlp_ex⟩ := hscan_h
    let realCnt (m : ℕ) : ℕ := ((List.finRange Lfin).take m |>.filter (fun t => (finalTape t).1)).length
    let cnt₀ (m : Fin (Lfin + 1)) : Fin (h + 1) → Bool := natToBits (h + 1) (realCnt m.1 % 2 ^ (h + 1))
    let lastPay₀ (m : Fin (Lfin + 1)) : Fin v → Bool :=
      Nat.rec (fun _ => false)
        (fun t acc => if ht : t < Lfin then
            (if (finalTape ⟨t, ht⟩).1 then (fun b => (finalTape ⟨t, ht⟩).2 ⟨n_p * σ + b.1, by omega⟩)
             else acc) else acc) m.1
    let chkPay₀ (n : Fin Lfin) : Bool := (finalTape n).1 && cnt₀ n.castSucc ⟨0, by omega⟩
    let assign₀ : IV → Bool :=
      Sum.elim (fun c => decide (c.1 = 1))
        (Sum.elim (fun p => slotBit (canonTape (p.1.1 + 1) p.2.1) p.2.2)
          (Sum.elim (fun p => cnt₀ p.1 p.2)
            (Sum.elim (fun p => lastPay₀ p.1 p.2) chkPay₀)))
    have htag_iff : (Function.Bijective (fun i : Fin (2 ^ h) =>
          (⟨bitsToNat (tagBits i), bitsToNat_lt _⟩ : Fin (2 ^ h))) ∧
          ∀ i : Fin (2 ^ h), yPay ⟨bitsToNat (tagBits i), bitsToNat_lt _⟩ = xPay i) ↔
        (∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
          (∀ i : Fin (2 ^ h), bitsToNat (tagBits i) = (π i).1) ∧
          (∀ i : Fin (2 ^ h), yPay (π i) = xPay i)) := by
      constructor
      · rintro ⟨hbij, hpay⟩
        let π := Equiv.ofBijective (fun i : Fin (2 ^ h) =>
          (⟨bitsToNat (tagBits i), bitsToNat_lt _⟩ : Fin (2 ^ h))) hbij
        exact ⟨π, fun _ => rfl, hpay⟩
      · rintro ⟨π, htag, hpay⟩
        have heq : (fun i : Fin (2 ^ h) => (⟨bitsToNat (tagBits i), bitsToNat_lt _⟩ : Fin (2 ^ h))) = π :=
          funext fun i => Fin.ext (htag i)
        refine ⟨heq ▸ π.bijective, fun i => ?_⟩
        have h1 : (⟨bitsToNat (tagBits i), bitsToNat_lt _⟩ : Fin (2 ^ h)) = π i := Fin.ext (htag i)
        rw [h1]; exact hpay i
    change (∑ assign : IV → Bool, _) = _
    unfold tagFun; dsimp only
    rw [ite_one_zero_congr (dQ := Classical.propDecidable _) htag_iff]
    rw [← ite_one_zero_congr (dP := Classical.propDecidable _)
      (finalScan_iff_tagFun hnp tagBits xPay yPay finalTape hreals_fin)]
    refine sum_eq_unique_ite assign₀ fun assign => ?_
    rw [Fintype.prod_sum_type]
    conv_lhs => arg 2; rw [Fintype.prod_sum_type]
    -- Factor branch 1 (`cBit` + `passNet`)
    by_cases hcb : assign (Sum.inl 0) = false ∧ assign (Sum.inl 1) = true
    · have hw0 : ∀ (i : Fin (L 0)) (b : Fin (u + 1)),
          Sum.elim assign input (wInit i b) = slotBit (tape0 i) b := by
        intro i b; dsimp only [wInit, wC0, wC1, tape0]
        by_cases hb0 : b.1 = 0
        · simp only [hb0, ↓reduceDIte, Sum.elim_inl, hcb.2, slotBit]; split_ifs <;> rfl
        · simp only [hb0, ↓reduceDIte]
          by_cases hi : i.1 < 2 ^ h
          · simp only [hi, ↓reduceDIte, slotBit, hb0, recIn]
            by_cases h0 : b.1 - 1 = 0
            · simp [h0, hcb.1]
            · by_cases h1 : b.1 - 1 < h + 1
              · simp [h0, h1, tagBits]
              · by_cases h2 : b.1 - 1 < n_p * σ
                · simp [h0, h1, h2, hcb.1]
                · simp [h0, h1, h2, xPay]
          · simp only [hi, ↓reduceDIte, slotBit, hb0, recOut]
            by_cases h0 : b.1 - 1 = 0
            · simp [h0, hcb.2]
            · by_cases h1 : b.1 - 1 < h + 1
              · simp only [h0, h1, ↓reduceDIte]
                cases natToBits h (i.1 - 2 ^ h) ⟨b.1 - 1 - 1, by omega⟩ <;> simp [hcb.1, hcb.2]
              · by_cases h2 : b.1 - 1 < n_p * σ
                · simp [h0, h1, h2, hcb.1]
                · simp [h0, h1, h2, yPay]
      let tapeA (r : Fin n_p) : Fin (L (r.1 + 1)) → Slot u :=
        fun i => bitsToSlot fun b => assign (Sum.inr (Sum.inl ⟨r, (i, b)⟩))
      have hb1 : (∏ m : Fin 2 ⊕ Fin n_p,
            (A.net (Sum.inl m)).eval (fun q => Sum.elim assign input (A.wire (Sum.inl m) q))) =
          if ∀ r : Fin n_p, tapeA r = canonTape (r.1 + 1) then 1 else 0 := by
        rw [Fintype.prod_sum_type]
        have hc_prod : (∏ c : Fin 2, (A.net (Sum.inl (Sum.inl c))).eval
            (fun q => Sum.elim assign input (A.wire (Sum.inl (Sum.inl c)) q))) = 1 := by
          rw [Fin.prod_univ_two]; simp [A, pinNet, primNet_eval, hcb.1, hcb.2, boolInd]
        rw [hc_prod, one_mul]
        by_cases hall : ∀ r : Fin n_p, tapeA r = canonTape (r.1 + 1)
        · rw [if_pos hall]
          refine Finset.prod_eq_one fun r _ => ?_
          have hL_eq : decodeLeftTape (L r.1) (L (r.1 + 1)) u
              (fun q => Sum.elim assign input (A.wire (Sum.inl (Sum.inr r)) q)) = canonTape r.1 := by
            rcases r with ⟨_ | r', hr_lt⟩
            · funext i; apply slotBit_injective; funext b
              rw [decodeLeftTape_slotBit]; dsimp only [A]; simp only [Equiv.symm_apply_apply, i.2, ↓reduceDIte]
              simpa [wTape, canonTape, canonRadixIter] using hw0 i b
            · funext i; apply slotBit_injective; funext b
              rw [decodeLeftTape_slotBit]; dsimp only [A]; simp only [Equiv.symm_apply_apply, i.2, ↓reduceDIte]
              have hprev := hall ⟨r', by omega⟩
              have h1 := congrArg (fun s => slotBit s b) (congrFun hprev i)
              simpa [wTape, tapeA, slotBit_bitsToSlot] using h1
          have hR_eq : decodeRightTape (L r.1) (L (r.1 + 1)) u
              (fun q => Sum.elim assign input (A.wire (Sum.inl (Sum.inr r)) q)) = canonTape (r.1 + 1) := by
            funext i; apply slotBit_injective; funext b
            rw [decodeRightTape_slotBit]; dsimp only [A]
            simp only [Equiv.symm_apply_apply, show ¬ (L r.1 + i.1 < L r.1) by omega, ↓reduceDIte, Sum.elim_inl]
            have hsub : (⟨L r.1 + i.1 - L r.1, by omega⟩ : Fin (L (r.1 + 1))) = i := Fin.ext (by dsimp only; omega)
            rw [hsub]
            have h1 := congrArg (fun s => slotBit s b) (congrFun (hall r) i)
            simpa [tapeA, slotBit_bitsToSlot] using h1
          have hev := hP_eval r (fun q => Sum.elim assign input (A.wire (Sum.inl (Sum.inr r)) q))
            (by rw [hL_eq]; exact (hcanon_prop r.1).1)
          have hstep_eq : canonTape (r.1 + 1) =
              canonRadixPass r.1 σ β u (L r.1) hβ hβ_dvd hβ_le (canonTape r.1) := rfl
          rw [hL_eq, hR_eq] at hev; rw [hev, if_pos hstep_eq]
        · rw [if_neg hall]
          have hex : ∃ m : ℕ, ∃ hm : m < n_p,
              tapeA ⟨m, hm⟩ ≠ canonTape (m + 1) ∧ ∀ j < m, ∀ hj : j < n_p, tapeA ⟨j, hj⟩ = canonTape (j + 1) := by
            classical
            have hne_set : ∃ m : ℕ, ∃ hm : m < n_p, tapeA ⟨m, hm⟩ ≠ canonTape (m + 1) := by
              by_contra hnone; push Not at hnone
              exact hall fun r => hnone r.1 r.2
            let m₀ := Nat.find hne_set
            have hm₀ := Nat.find_spec hne_set
            exact ⟨m₀, hm₀.choose, hm₀.choose_spec, fun j hj hjlt => by
              by_contra hne; exact Nat.find_min hne_set hj ⟨hjlt, hne⟩⟩
          obtain ⟨m, hm, hm_ne, hm_prev⟩ := hex
          let r : Fin n_p := ⟨m, hm⟩
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          have hL_eq_aux : ∀ (m' : ℕ) (hm' : m' < n_p),
              (∀ j < m', ∀ hj : j < n_p, tapeA ⟨j, hj⟩ = canonTape (j + 1)) →
              decodeLeftTape (L m') (L (m' + 1)) u
                (fun q => Sum.elim assign input (A.wire (Sum.inl (Sum.inr ⟨m', hm'⟩)) q)) = canonTape m' := by
            intro m'
            cases m' with
            | zero =>
              intro hm' _
              funext i; apply slotBit_injective; funext b
              rw [decodeLeftTape_slotBit]; dsimp only [A]; simp only [Equiv.symm_apply_apply, i.2, ↓reduceDIte]
              simpa [wTape, canonTape, canonRadixIter] using hw0 i b
            | succ r' =>
              intro hm' hprev'
              funext i; apply slotBit_injective; funext b
              rw [decodeLeftTape_slotBit]; dsimp only [A]; simp only [Equiv.symm_apply_apply, i.2, ↓reduceDIte]
              have hprev := hprev' r' (by omega) (by omega)
              have h1 := congrArg (fun s => slotBit s b) (congrFun hprev i)
              simpa [wTape, tapeA, slotBit_bitsToSlot] using h1
          have hL_eq : decodeLeftTape (L r.1) (L (r.1 + 1)) u
              (fun q => Sum.elim assign input (A.wire (Sum.inl (Sum.inr r)) q)) = canonTape r.1 :=
            hL_eq_aux m hm hm_prev
          have hR_eq : decodeRightTape (L r.1) (L (r.1 + 1)) u
              (fun q => Sum.elim assign input (A.wire (Sum.inl (Sum.inr r)) q)) = tapeA r := by
            funext i; apply slotBit_injective; funext b
            rw [decodeRightTape_slotBit]; dsimp only [A]
            simp only [Equiv.symm_apply_apply, show ¬ (L r.1 + i.1 < L r.1) by omega, ↓reduceDIte, Sum.elim_inl]
            have hsub : (⟨L r.1 + i.1 - L r.1, by omega⟩ : Fin (L (r.1 + 1))) = i := Fin.ext (by dsimp only; omega)
            rw [hsub]; dsimp only [tapeA]
            exact (congrFun (slotBit_bitsToSlot fun b' => assign (Sum.inr (Sum.inl ⟨r, (i, b')⟩))) b).symm
          have hev := hP_eval r (fun q => Sum.elim assign input (A.wire (Sum.inl (Sum.inr r)) q))
            (by rw [hL_eq]; exact (hcanon_prop r.1).1)
          have hne_r : tapeA r ≠ canonRadixPass r.1 σ β u (L r.1) hβ hβ_dvd hβ_le (canonTape r.1) := hm_ne
          rw [hL_eq, hR_eq] at hev; rw [hev, if_neg hne_r]
      rw [hb1]
      by_cases hall : ∀ r : Fin n_p, tapeA r = canonTape (r.1 + 1)
      · rw [if_pos hall, one_mul]
        have hwFin : ∀ (n : Fin Lfin) (b : Fin (u + 1)),
            Sum.elim assign input (wFin n b) = slotBit (finalTape n) b := by
          intro n b
          have hlast := hall rLast
          have h1 := congrArg (fun s => slotBit s b) (congrFun hlast ⟨n.1, by rw [hrLast]; exact n.2⟩)
          have hcast_eq : ∀ {a₁ a₂ : ℕ} (hab : a₁ = a₂) (m : Fin (L a₂)),
              canonTape a₁ ⟨m.1, hab ▸ m.2⟩ = canonTape a₂ m := fun hab m => by subst hab; rfl
          have h2 : canonTape (rLast.1 + 1) ⟨n.1, by rw [hrLast]; exact n.2⟩ = finalTape n :=
            hcast_eq hrLast n
          rw [h2] at h1
          simpa [wFin, tapeA, slotBit_bitsToSlot] using h1
        have hwFinFlag : ∀ n : Fin Lfin, Sum.elim assign input (wFinFlag n) = (finalTape n).1 := fun n => by
          unfold wFinFlag; rw [hwFin n ⟨0, by omega⟩]; simp [slotBit]
        let cntA (m : Fin (Lfin + 1)) (b : Fin (h + 1)) := assign (Sum.inr (Sum.inr (Sum.inl (m, b))))
        let lpA (m : Fin (Lfin + 1)) (b : Fin v) := assign (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, b)))))
        let chkA (n : Fin Lfin) := assign (Sum.inr (Sum.inr (Sum.inr (Sum.inr n))))
        have hb2 : (∏ m : Fin (h + 1) ⊕ Fin v ⊕ Fin Lfin ⊕ (Fin Lfin × Fin v),
              (A.net (Sum.inr (Sum.inl m))).eval
                (fun q => Sum.elim assign input (A.wire (Sum.inr (Sum.inl m)) q))) =
            if cntA = cnt₀ ∧ lpA = lastPay₀ then 1 else 0 := by
          simp only [Fintype.prod_sum_type, A, pinNet, incOrKeepNet_eval, muxBitNet_eval_boolInd,
            primNet_eval, Sum.elim_inl]
          simp only [prod_boolInd, prod_ite_one_zero]
          rw [mul_ite_one_zero, mul_ite_one_zero, mul_ite_one_zero]
          refine ite_one_zero_congr ?_
          have hinc_s : ∀ n : Fin Lfin,
              ((fun i : Fin (h + 1) => Sum.elim assign input (
                  if hq0 : 1 + (h + 1) + i.1 = 0 then wFinFlag n
                  else if hq1 : 1 + (h + 1) + i.1 < 1 + (h + 1) then
                    Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨1 + (h + 1) + i.1 - 1, by omega⟩))))
                  else Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.succ, ⟨1 + (h + 1) + i.1 - (1 + (h + 1)), by omega⟩)))))) =
                if Sum.elim assign input (
                    if hq0 : (0 : Fin (1 + 2 * (h + 1))).1 = 0 then wFinFlag n
                    else if hq1 : (0 : Fin (1 + 2 * (h + 1))).1 < 1 + (h + 1) then
                      Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨(0 : Fin (1 + 2 * (h + 1))).1 - 1, by omega⟩))))
                    else Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.succ, ⟨(0 : Fin (1 + 2 * (h + 1))).1 - (1 + (h + 1)), by omega⟩))))) = true then
                  natToBits (h + 1) ((bitsToNat (fun i : Fin (h + 1) => Sum.elim assign input (
                    if hq0 : 1 + i.1 = 0 then wFinFlag n
                    else if hq1 : 1 + i.1 < 1 + (h + 1) then
                      Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨1 + i.1 - 1, by omega⟩))))
                    else Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.succ, ⟨1 + i.1 - (1 + (h + 1)), by omega⟩)))))) + 1) % 2 ^ (h + 1))
                else fun i : Fin (h + 1) => Sum.elim assign input (
                    if hq0 : 1 + i.1 = 0 then wFinFlag n
                    else if hq1 : 1 + i.1 < 1 + (h + 1) then
                      Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨1 + i.1 - 1, by omega⟩))))
                    else Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.succ, ⟨1 + i.1 - (1 + (h + 1)), by omega⟩)))))) ↔
              (cntA n.succ = if (finalTape n).1 then natToBits (h + 1) ((bitsToNat (cntA n.castSucc) + 1) % 2 ^ (h + 1))
                else cntA n.castSucc) := by
            intro n
            have h0' : Sum.elim assign input (
                if hq0 : (0 : Fin (1 + 2 * (h + 1))).1 = 0 then wFinFlag n
                else if hq1 : (0 : Fin (1 + 2 * (h + 1))).1 < 1 + (h + 1) then
                  Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨(0 : Fin (1 + 2 * (h + 1))).1 - 1, by omega⟩))))
                else Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.succ, ⟨(0 : Fin (1 + 2 * (h + 1))).1 - (1 + (h + 1)), by omega⟩))))) =
                (finalTape n).1 := by simp [hwFinFlag n]
            have h1' : (fun i : Fin (h + 1) => Sum.elim assign input (
                if hq0 : 1 + i.1 = 0 then wFinFlag n
                else if hq1 : 1 + i.1 < 1 + (h + 1) then
                  Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨1 + i.1 - 1, by omega⟩))))
                else Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.succ, ⟨1 + i.1 - (1 + (h + 1)), by omega⟩)))))) = cntA n.castSucc :=
              funext fun i => by
                simp only [show ¬ (1 + i.1 = 0) by omega, show 1 + i.1 < 1 + (h + 1) by omega, ↓reduceDIte, Sum.elim_inl]
                have hsub : (⟨1 + i.1 - 1, by omega⟩ : Fin (h + 1)) = i := Fin.ext (by dsimp only; omega)
                rw [hsub]
            have h2' : (fun i : Fin (h + 1) => Sum.elim assign input (
                if hq0 : 1 + (h + 1) + i.1 = 0 then wFinFlag n
                else if hq1 : 1 + (h + 1) + i.1 < 1 + (h + 1) then
                  Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.castSucc, ⟨1 + (h + 1) + i.1 - 1, by omega⟩))))
                else Sum.inl (Sum.inr (Sum.inr (Sum.inl (n.succ, ⟨1 + (h + 1) + i.1 - (1 + (h + 1)), by omega⟩)))))) = cntA n.succ :=
              funext fun i => by
                simp only [show ¬ (1 + (h + 1) + i.1 = 0) by omega, show ¬ (1 + (h + 1) + i.1 < 1 + (h + 1)) by omega,
                  ↓reduceDIte, Sum.elim_inl]
                have hsub : (⟨1 + (h + 1) + i.1 - (1 + (h + 1)), by omega⟩ : Fin (h + 1)) = i := Fin.ext (by dsimp only; omega)
                rw [hsub]
            rw [h0', h1', h2']
          constructor
          · rintro ⟨hc0, hl0, hinc, hmux⟩
            constructor
            · funext m
              rcases m with ⟨t, ht⟩
              induction t with
              | zero => funext b; exact (beq_iff_eq.mp (hc0 b)).trans (by simp [cnt₀, realCnt, natToBits])
              | succ t ih =>
                have hprev : cntA ⟨t, by omega⟩ = cnt₀ ⟨t, by omega⟩ := ih (by omega)
                let n : Fin Lfin := ⟨t, by omega⟩
                have hs1 := (hinc_s n).mp (hinc n)
                have hs2 := hcnt_step n
                have hp' : cntA n.castSucc = cnt₀ n.castSucc := hprev
                exact hs1.trans (by rw [hp']; exact hs2.symm)
            · funext m
              rcases m with ⟨t, ht⟩
              induction t with
              | zero => funext b; exact beq_iff_eq.mp (hl0 b)
              | succ t ih =>
                have hprev : lpA ⟨t, by omega⟩ = lastPay₀ ⟨t, by omega⟩ := ih (by omega)
                let n : Fin Lfin := ⟨t, by omega⟩
                funext b
                have hm := beq_iff_eq.mp (hmux (n, b))
                rw [hwFinFlag n, hwFin n ⟨n_p * σ + b.1 + 1, by omega⟩] at hm
                have hpayb : slotBit (finalTape n) ⟨n_p * σ + b.1 + 1, by omega⟩ =
                    (finalTape n).2 ⟨n_p * σ + b.1, by omega⟩ := by simp [slotBit]
                rw [hpayb] at hm
                have hp' : lpA n.castSucc b = lastPay₀ n.castSucc b := congrFun hprev b
                change lpA n.succ b = lastPay₀ n.succ b
                have hstep_lp : lastPay₀ n.succ =
                    if (finalTape n).1 then (fun b => (finalTape n).2 ⟨n_p * σ + b.1, by omega⟩)
                    else lastPay₀ n.castSucc := by
                  dsimp only [lastPay₀]; simp [n.2]
                rw [hstep_lp]
                cases hf : (finalTape n).1 <;> simpa [hf, lpA, hp'] using hm
          · rintro ⟨hce, hle⟩
            refine ⟨fun b => by change (cntA 0 b == false) = true; rw [hce]; simp [cnt₀, realCnt, natToBits],
              fun b => by change (lpA 0 b == false) = true; rw [hle]; rfl,
              fun n => (hinc_s n).mpr (by rw [hce]; exact hcnt_step n),
              fun ⟨n, b⟩ => ?_⟩
            rw [hwFinFlag n, hwFin n ⟨n_p * σ + b.1 + 1, by omega⟩]
            have hpayb : slotBit (finalTape n) ⟨n_p * σ + b.1 + 1, by omega⟩ =
                (finalTape n).2 ⟨n_p * σ + b.1, by omega⟩ := by simp [slotBit]
            rw [hpayb]
            apply beq_iff_eq.mpr
            change lpA n.succ b = if (finalTape n).1 = true then (finalTape n).2 ⟨n_p * σ + b.1, by omega⟩ else lpA n.castSucc b
            have hstep_lp : lastPay₀ n.succ =
                if (finalTape n).1 then (fun b => (finalTape n).2 ⟨n_p * σ + b.1, by omega⟩)
                else lastPay₀ n.castSucc := by
              dsimp only [lastPay₀]; simp [n.2]
            rw [hle, hstep_lp]
            cases (finalTape n).1 <;> rfl
        have hb3 : (∏ m : (Fin Lfin × Fin (h + 1)) ⊕ Fin Lfin ⊕ (Fin Lfin × Fin v),
              (A.net (Sum.inr (Sum.inr m))).eval
                (fun q => Sum.elim assign input (A.wire (Sum.inr (Sum.inr m)) q))) =
            if (∀ n : Fin Lfin, (finalTape n).1 = true → ∀ b : Fin (h + 1),
                (finalTape n).2 ⟨b.1, by omega⟩ = cntA n.castSucc b) ∧
               (∀ n : Fin Lfin, chkA n = ((finalTape n).1 && cntA n.castSucc ⟨0, by omega⟩)) ∧
               (∀ n : Fin Lfin, chkA n = true → ∀ b : Fin v,
                (finalTape n).2 ⟨n_p * σ + b.1, by omega⟩ = lpA n.castSucc b)
            then 1 else 0 := by
          simp only [Fintype.prod_sum_type, A, pred3Net, gate3Net, primNet_eval, Sum.elim_inl]
          simp only [prod_boolInd]
          rw [mul_ite_one_zero, mul_ite_one_zero]
          refine ite_one_zero_congr ?_
          have hkeyb : ∀ (n : Fin Lfin) (b : Fin (h + 1)),
              Sum.elim assign input (wFin n ⟨b.1 + 1, by omega⟩) = (finalTape n).2 ⟨b.1, by omega⟩ := fun n b => by
            rw [hwFin n ⟨b.1 + 1, by omega⟩]; simp [slotBit]
          have hpayb : ∀ (n : Fin Lfin) (b : Fin v),
              Sum.elim assign input (wFin n ⟨n_p * σ + b.1 + 1, by omega⟩) =
                (finalTape n).2 ⟨n_p * σ + b.1, by omega⟩ := fun n b => by
            rw [hwFin n ⟨n_p * σ + b.1 + 1, by omega⟩]; simp [slotBit]
          simp_rw [hwFinFlag, hkeyb, hpayb]
          constructor
          · rintro ⟨hk, hc, hp⟩
            refine ⟨fun n hnt b => ?_, fun n => beq_iff_eq.mp (hc n), fun n hct b => ?_⟩
            · have h := hk (n, b); dsimp only at h; rw [hnt] at h; simpa using h
            · have h := hp (n, b); dsimp only at h; dsimp only [chkA] at hct; rw [hct] at h; simpa using h
          · rintro ⟨hk, hc, hp⟩
            refine ⟨fun ⟨n, b⟩ => ?_, fun n => beq_iff_eq.mpr (hc n), fun ⟨n, b⟩ => ?_⟩
            · change (!(finalTape n).1 || ((finalTape n).2 ⟨b.1, by omega⟩ == cntA n.castSucc b)) = true
              cases hf : (finalTape n).1
              · simp
              · simp [hk n hf b]
            · change (!chkA n || ((finalTape n).2 ⟨n_p * σ + b.1, by omega⟩ == lpA n.castSucc b)) = true
              cases hct : chkA n
              · simp
              · simp [hp n hct b]
        rw [hb2, hb3, mul_ite_one_zero]
        refine ite_one_zero_congr ?_
        constructor
        · rintro ⟨⟨hce, hle⟩, ⟨hkey, hchk, hpay⟩⟩
          have hass : assign = assign₀ := by
            funext x
            rcases x with c | ⟨r, i, b⟩ | ⟨m, b⟩ | ⟨m, b⟩ | n
            · fin_cases c
              · exact hcb.1
              · exact hcb.2
            · have h1 := congrArg (fun s => slotBit s b) (congrFun (hall r) i)
              simpa [tapeA, slotBit_bitsToSlot, assign₀] using h1
            · exact congrFun (congrFun hce m) b
            · exact congrFun (congrFun hle m) b
            · rw [show assign _ = chkA n from rfl, hchk n, hce]; rfl
          refine ⟨hass, fun n hnt => ?_⟩
          have hlt : realCnt n.1 < 2 ^ (h + 1) := hrc_lt n hnt
          have hcnt_n : cnt₀ n.castSucc = natToBits (h + 1) (realCnt n.1) := by
            dsimp only [cnt₀]; simp only [Fin.val_castSucc, Nat.mod_eq_of_lt hlt]
          refine ⟨fun b => by rw [hkey n hnt b, hce, hcnt_n], fun hodd m hmn hmt hmc b => ?_⟩
          have hodd' : realCnt n.1 % 2 = 1 := hodd
          have hbit0 : cnt₀ n.castSucc ⟨0, by omega⟩ = true := by
            rw [hcnt_n]; simp [natToBits, Nat.testBit_zero, hodd']
          have hchkt : chkA n = true := by rw [hchk n, hnt, hce, hbit0]; rfl
          have hp := hpay n hchkt b
          have hlp_eq : lastPay₀ n.castSucc = fun b => (finalTape m).2 ⟨n_p * σ + b.1, by omega⟩ :=
            hlp_prev m n hmn hmt hmc
          rw [hle, hlp_eq] at hp
          exact hp
        · rintro ⟨rfl, hscan⟩
          refine ⟨⟨rfl, rfl⟩, ⟨fun n hnt b => ?_, fun _ => rfl, fun n hct b => ?_⟩⟩
          · have hlt : realCnt n.1 < 2 ^ (h + 1) := hrc_lt n hnt
            have hcnt_n : cnt₀ n.castSucc = natToBits (h + 1) (realCnt n.1) := by
              dsimp only [cnt₀]; simp only [Fin.val_castSucc, Nat.mod_eq_of_lt hlt]
            rw [show cntA n.castSucc b = cnt₀ n.castSucc b from rfl, hcnt_n]
            exact (hscan n hnt).1 b
          · change ((finalTape n).1 && cnt₀ n.castSucc ⟨0, by omega⟩) = true at hct
            rw [Bool.and_eq_true] at hct
            have hnt := hct.1
            have hlt : realCnt n.1 < 2 ^ (h + 1) := hrc_lt n hnt
            have hcnt_n : cnt₀ n.castSucc = natToBits (h + 1) (realCnt n.1) := by
              dsimp only [cnt₀]; simp only [Fin.val_castSucc, Nat.mod_eq_of_lt hlt]
            have hodd : realCnt n.1 % 2 = 1 := by
              have h0 := hct.2; rw [hcnt_n] at h0; simpa [natToBits, Nat.testBit_zero] using h0
            obtain ⟨m, hmn, hmt, hmc, hlp⟩ := hlp_ex n (show 0 < realCnt n.1 by omega)
            have hlp' : lastPay₀ n.castSucc = fun b => (finalTape m).2 ⟨n_p * σ + b.1, by omega⟩ := hlp
            rw [show lpA n.castSucc b = lastPay₀ n.castSucc b from rfl, hlp']
            exact (hscan n hnt).2 hodd m hmn hmt hmc b
      · have hne : assign ≠ assign₀ := by
          rintro rfl; apply hall; intro r; funext i; exact bitsToSlot_slotBit _
        rw [if_neg hall, zero_mul, if_neg (by simp [hne])]
    · have hb1_zero : (∏ m : Fin 2 ⊕ Fin n_p,
          (A.net (Sum.inl m)).eval (fun q => Sum.elim assign input (A.wire (Sum.inl m) q))) = 0 := by
        rw [Fintype.prod_sum_type, Fin.prod_univ_two]
        simp only [A, pinNet, primNet_eval, Sum.elim_inl, boolInd_eq_ite]
        rw [mul_ite_one_zero]
        have hnot : ¬ ((assign (Sum.inl 0) == false) = true ∧
            (assign (Sum.inl 1) == true) = true) := by
          intro hc; exact hcb ⟨beq_iff_eq.mp hc.1, beq_iff_eq.mp hc.2⟩
        rw [if_neg hnot, zero_mul]
      have hne : assign ≠ assign₀ := by rintro rfl; exact hcb ⟨rfl, rfl⟩
      rw [hb1_zero, zero_mul, if_neg (by simp [hne])]
  -- Size bound via `A.netVol_le heval`
  have hvol := A.netVol_le heval
  have hLfin_pos : 1 ≤ Lfin := tapeLen_pos h σ β n_p
  have hsum : ∑ m : ModT, (A.net m).size ≤
      (∑ r : Fin n_p, (passNet r).size) + 300 * Lfin * (h + v + 1) := by
    simp only [ModT, Fintype.sum_sum_type, A, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, pinNet, pred3Net, gate3Net, primNet_size]
    have hinc := incOrKeepNet_size k (h + 1)
    have hmux := muxBitNet_size k
    have h1 : Lfin * (incOrKeepNet k (h + 1)).size ≤ 80 * Lfin * (h + v + 1) := by
      have : (incOrKeepNet k (h + 1)).size ≤ 80 * (h + v + 1) := by omega
      calc Lfin * (incOrKeepNet k (h + 1)).size ≤ Lfin * (80 * (h + v + 1)) := Nat.mul_le_mul_left _ this
        _ = 80 * Lfin * (h + v + 1) := by ring
    have h2 : Lfin * v * (muxBitNet k).size ≤ 42 * Lfin * (h + v + 1) := by
      calc Lfin * v * (muxBitNet k).size ≤ Lfin * (h + v + 1) * 42 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hmux
        _ = 42 * Lfin * (h + v + 1) := by ring
    have h3 : Lfin * (h + 1) ≤ Lfin * (h + v + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : Lfin * v ≤ Lfin * (h + v + 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : Lfin ≤ Lfin * (h + v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h6 : h + v + 1 ≤ Lfin * (h + v + 1) := Nat.le_mul_of_pos_left _ hLfin_pos
    have h7 : 1 ≤ Lfin * (h + v + 1) := Nat.mul_pos hLfin_pos (by omega)
    nlinarith only [h1, h2, h3, h4, h5, h6, h7]
  have hsum_pass : ∑ r : Fin n_p, (passNet r).size ≤
      ∑ r : Fin n_p, (
        3 * ((L r.1 + B₀ - 1) / B₀) *
          (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
        3 * (if ((L r.1 + B₀ - 1) / B₀) * P = 1 then 20 * (β * (u + 1) + 1)
             else 3 * netVol k (sortFun k (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) (σ + 1) (β * (u + 1))) +
               40 * 2 ^ (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) * (σ + 1 + β * (u + 1))) +
        10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1)) :=
    Finset.sum_le_sum fun r _ => hP_size r
  have hcard : Fintype.card IV ≤
      (∑ r : Fin n_p, L (r.1 + 1) * (u + 1)) + 10 * Lfin * (h + v + 1) := by
    simp only [IV, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    have h1 : (Lfin + 1) * (h + 1) ≤ 2 * Lfin * (h + v + 1) := by
      calc (Lfin + 1) * (h + 1) ≤ (2 * Lfin) * (h + v + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * Lfin * (h + v + 1) := by ring
    have h2 : (Lfin + 1) * v ≤ 2 * Lfin * (h + v + 1) := by
      calc (Lfin + 1) * v ≤ (2 * Lfin) * (h + v + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * Lfin * (h + v + 1) := by ring
    have h3 : Lfin ≤ Lfin * (h + v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : 1 ≤ Lfin * (h + v + 1) := Nat.mul_pos hLfin_pos (by omega)
    nlinarith only [h1, h2, h3, h4]
  dsimp only [Lfin, L, B₀, P, u] at hvol hsum hsum_pass hcard ⊢
  nlinarith only [hvol, hsum, hsum_pass, hcard]

/-! ### Section 6.4: Asymptotic analysis for Step 2 (`subquadTag_large_h` and `subquadTag_and_sort`) -/

private lemma subquadTag_large_h (k : Type) [Field k]
    (a B : ℕ) (C_a C_B : ℝ) (ha : 2 ≤ a) (hB : 2 ≤ B) (hCa : 0 < C_a) (hCB : 0 < C_B)
    (hWideA : ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
      (netVol k (tagFun k h w) : ℝ) ≤ C_a * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ))
    (hWideB : ∀ h w : ℕ, 1 ≤ h → h ^ B ≤ w →
      (netVol k (tagFun k h w) : ℝ) ≤ C_B * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) :
    ∃ h₀ : ℕ, 16 ≤ h₀ ∧
      ∀ c : ℕ, 1 ≤ c →
        ∃ C_big : ℝ, 0 < C_big ∧
          ∀ h v : ℕ, h₀ ≤ h → v ≤ c * h →
            (netVol k (tagFun k h v) : ℝ) ≤
              C_big * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by
  obtain ⟨h₀, hh₀16, hpar⟩ := exists_radix_params a B ha hB
  refine ⟨h₀, hh₀16, fun c hc => ?_⟩
  let C_pass : ℝ := (126 * C_a + 648 * C_B + 300000) * ((c + 4 : ℕ) : ℝ)
  let C_big : ℝ := 36 * C_pass + 12 * 6 * ((c + 4 : ℕ) : ℝ) + 20000 * ((c + 4 : ℕ) : ℝ)
  have hCp_pos : 0 < C_pass := by positivity
  refine ⟨C_big, by positivity, fun h v hh hv => ?_⟩
  have hp := hpar h hh
  dsimp only at hp
  obtain ⟨hσ2, h2σ1_a, _, hhB36, hβ_lo, _, hβ_le_2σ, hβ_dvd, h2npβ, hnp22σ, hnp1, hnp_lo, hnp_hi, hnp_real⟩ := hp
  set σ := Nat.floor ((h : ℝ) ^ ((a : ℝ)⁻¹) / 3)
  set β := 2 ^ (Nat.clog 2 (h ^ (B - 1)))
  set n_p := (h + σ) / σ
  have hβ1 : 1 ≤ β := Nat.two_pow_pos _
  have hL_bd := tapeLen_bound h σ β n_p h2npβ hnp22σ
  let u := n_p * σ + v
  let B₀ := 2 ^ (2 * σ)
  let P := B₀ / β + 2 ^ σ
  let L (r : ℕ) := tapeLen h σ β r
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hζ_pos : (0 : ℝ) < 1 / (2 * (a : ℝ)) := by positivity
  have hζ_nn : (0 : ℝ) ≤ 1 / (2 * (a : ℝ)) := le_of_lt hζ_pos
  have hκ_pos : (0 : ℝ) < 1 - 1 / (2 * (a : ℝ)) := by
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have : 1 / (2 * (a : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1_le_hζ : (1 : ℝ) ≤ (h : ℝ) ^ (1 / (2 * (a : ℝ))) := Real.one_le_rpow hh_ge1 hζ_nn
  have h1_le_hκ : (1 : ℝ) ≤ (h : ℝ) ^ (1 - 1 / (2 * (a : ℝ))) := Real.one_le_rpow hh_ge1 (le_of_lt hκ_pos)
  have hσ_le_h : σ ≤ h := by
    have h1 : σ ≤ (2 * σ + 1) ^ 1 := by rw [pow_one]; omega
    have h2 : (2 * σ + 1) ^ 1 ≤ (2 * σ + 1) ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hu_le : u + σ + 1 ≤ (c + 4) * h := by
    have h1 : u + σ + 1 ≤ (h + σ) + c * h + σ + 1 := by dsimp only [u]; omega
    have h2 : (c + 4) * h = c * h + 4 * h := by ring
    omega
  have hu_leR : ((u + 1 : ℕ) : ℝ) ≤ ((c + 4 : ℕ) : ℝ) * (h : ℝ) := by
    have : u + 1 ≤ (c + 4) * h := by omega
    exact_mod_cast this
  have huσ_leR : ((u + σ + 1 : ℕ) : ℝ) ≤ ((c + 4 : ℕ) : ℝ) * (h : ℝ) := by exact_mod_cast hu_le
  -- Bound `(2*σ + 1)^(1/2) ≤ h^(1/(2*a))`
  have hblk_rpow : (((2 * σ + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
    have h1 : (((2 * σ + 1 : ℕ) : ℝ) ^ (a : ℝ)) ≤ (h : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast h2σ1_a
    have h2 := Real.rpow_le_rpow (by positivity) h1 hζ_nn
    rw [← Real.rpow_mul (by positivity)] at h2
    have hexp : (a : ℝ) * (1 / (2 * (a : ℝ))) = 1 / 2 := by
      have hane : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
      field_simp [hane]
    rwa [hexp] at h2
  -- Bound each pass `r : Fin n_p`
  have hpass_bd : ∀ r : Fin n_p,
      let m₀ := (L r.1 + B₀ - 1) / B₀
      let M := m₀ * P
      ((3 * m₀ * (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
        3 * (if M = 1 then 20 * (β * (u + 1) + 1)
             else 3 * netVol k (sortFun k (Nat.clog 2 M) (σ + 1) (β * (u + 1))) +
               40 * 2 ^ (Nat.clog 2 M) * (σ + 1 + β * (u + 1))) +
        10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) : ℕ) : ℝ) ≤
      C_pass * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
    intro r
    dsimp only
    let m₀ := (L r.1 + B₀ - 1) / B₀
    let M := m₀ * P
    have hLr : L r.1 ≤ 6 * 2 ^ h := hL_bd r.1 (by omega)
    have hLr1 : L (r.1 + 1) ≤ 6 * 2 ^ h := hL_bd (r.1 + 1) (by omega)
    have hB0_le : B₀ ≤ 2 ^ h := by
      have : 1 * B₀ ≤ n_p * B₀ := Nat.mul_le_mul_right B₀ hnp1
      dsimp only [B₀] at this ⊢; omega
    have hm₀B₀ : m₀ * B₀ ≤ 7 * 2 ^ h := by
      have h1 : m₀ * B₀ ≤ L r.1 + B₀ - 1 := by dsimp only [m₀]; rw [mul_comm]; exact Nat.mul_div_le _ _
      omega
    have hm₀B₂ : (m₀ : ℝ) * (2 ^ (2 * σ + 1) : ℝ) ≤ 14 * (2 ^ h : ℝ) := by
      have h1 : m₀ * 2 ^ (2 * σ + 1) ≤ 14 * 2 ^ h := by
        have h2 : 2 ^ (2 * σ + 1) = 2 * B₀ := by dsimp only [B₀]; rw [pow_succ']
        rw [h2]; nlinarith only [hm₀B₀]
      exact_mod_cast h1
    -- Term 1: block routing via `hWideA`
    have hTagBlk := hWideA (2 * σ + 1) (u + 1) (by omega) (by dsimp only [u]; omega)
    have hTerm1 : ((3 * m₀ * (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) +
          3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) : ℕ) : ℝ) ≤
        (126 * C_a + 126000) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
      have hA : (m₀ : ℝ) * (netVol k (tagFun k (2 * σ + 1) (u + 1)) : ℝ) ≤
          14 * C_a * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
        calc (m₀ : ℝ) * (netVol k (tagFun k (2 * σ + 1) (u + 1)) : ℝ)
            ≤ (m₀ : ℝ) * (C_a * (2 ^ (2 * σ + 1) : ℝ) * ((u + 1 : ℕ) : ℝ) *
                (((2 * σ + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [Nat.cast_add, Nat.cast_mul] using hTagBlk
          _ = C_a * ((m₀ : ℝ) * (2 ^ (2 * σ + 1) : ℝ)) * ((u + 1 : ℕ) : ℝ) *
                (((2 * σ + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by ring
          _ ≤ C_a * (14 * (2 ^ h : ℝ)) * (((c + 4 : ℕ) : ℝ) * (h : ℝ)) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
              refine mul_le_mul ?_ hblk_rpow (by positivity) (by positivity)
              refine mul_le_mul ?_ hu_leR (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hm₀B₂ (le_of_lt hCa)
          _ = 14 * C_a * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by ring
      have hB' : (m₀ : ℝ) * ((2 ^ (2 * σ + 1) : ℝ) * ((u + σ + 1 : ℕ) : ℝ)) ≤
          14 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
        calc (m₀ : ℝ) * ((2 ^ (2 * σ + 1) : ℝ) * ((u + σ + 1 : ℕ) : ℝ))
            = ((m₀ : ℝ) * (2 ^ (2 * σ + 1) : ℝ)) * ((u + σ + 1 : ℕ) : ℝ) * 1 := by ring
          _ ≤ (14 * (2 ^ h : ℝ)) * (((c + 4 : ℕ) : ℝ) * (h : ℝ)) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
              refine mul_le_mul ?_ h1_le_hζ (by norm_num) (by positivity)
              exact mul_le_mul hm₀B₂ huσ_leR (by positivity) (by positivity)
          _ = 14 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by ring
      have hLHS : ((3 * m₀ * (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) +
            3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) : ℕ) : ℝ) =
          9 * ((m₀ : ℝ) * (netVol k (tagFun k (2 * σ + 1) (u + 1)) : ℝ)) +
          9000 * ((m₀ : ℝ) * ((2 ^ (2 * σ + 1) : ℝ) * ((u + σ + 1 : ℕ) : ℝ))) := by
        push_cast; ring
      have hRHS : (126 * C_a + 126000) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) =
          9 * (14 * C_a * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) +
          9000 * (14 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) := by
        ring
      rw [hLHS, hRHS]
      linarith [hA, hB']
    -- Term 2: pack sort via `sortFun_le_tagFun` + `hWideB`
    have hTerm2 : ((3 * (if M = 1 then 20 * (β * (u + 1) + 1)
          else 3 * netVol k (sortFun k (Nat.clog 2 M) (σ + 1) (β * (u + 1))) +
            40 * 2 ^ (Nat.clog 2 M) * (σ + 1 + β * (u + 1))) : ℕ) : ℝ) ≤
        (648 * C_B + 140000) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
      have hgeom := blk_geom hβ1 hβ_dvd hβ_le_2σ
      have hML : M * β = L (r.1 + 1) := by
        dsimp only [M, m₀, P, L, tapeLen, B₀]; rw [mul_assoc, hgeom.2.1]
      by_cases hM1 : M = 1
      · rw [if_pos hM1]
        have hβ_le_L : β ≤ 6 * 2 ^ h := by rw [hM1, one_mul] at hML; omega
        have h1 : 3 * (20 * (β * (u + 1) + 1)) ≤ 120 * (6 * 2 ^ h) * ((c + 4) * h) := by
          have h2 : β * (u + 1) ≤ (6 * 2 ^ h) * ((c + 4) * h) := Nat.mul_le_mul hβ_le_L (by omega)
          have h3 : 1 ≤ (6 * 2 ^ h) * ((c + 4) * h) := Nat.mul_pos (by have := Nat.two_pow_pos h; omega) (by omega)
          nlinarith only [h2, h3]
        have h1R : ((3 * (20 * (β * (u + 1) + 1)) : ℕ) : ℝ) ≤
            720 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
          have : 120 * (6 * 2 ^ h) * ((c + 4) * h) = 720 * (c + 4) * 2 ^ h * h := by ring
          rw [this] at h1; exact_mod_cast h1
        have h2R : (720 : ℝ) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * 1 ≤
            (648 * C_B + 140000) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
          refine mul_le_mul ?_ h1_le_hζ (by norm_num) (by positivity)
          have hpos : 0 ≤ ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by positivity
          have hCB_nn : 0 ≤ 648 * C_B * (((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) := by positivity
          have hR1 : (648 * C_B + 140000) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) =
              648 * C_B * (((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) +
              140000 * (((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) := by ring
          have hL1 : (720 : ℝ) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) =
              720 * (((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) := by ring
          rw [hL1, hR1]; linarith
        linarith
      · rw [if_neg hM1]
        have hm₀_pos : 1 ≤ m₀ := by
          dsimp only [m₀]; rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
          have := tapeLen_pos h σ β r.1; dsimp only [L] at this ⊢; omega
        have hM_ge2 : 2 ≤ M := by
          have : 1 ≤ M := Nat.mul_le_mul hm₀_pos hgeom.2.2.2; omega
        let h' := Nat.clog 2 M
        have hh'_pos : 1 ≤ h' := Nat.clog_pos (by omega) (by omega)
        have hM_le_2h : M ≤ 2 ^ h := by
          have h36 : 36 ≤ β := le_trans hhB36 hβ_lo
          have h1 : M * 36 ≤ M * β := Nat.mul_le_mul_left M h36
          omega
        have hh'_le_h : h' ≤ h := (Nat.clog_le_iff_le_pow (by omega)).mpr hM_le_2h
        have h2h'_lt : 2 ^ h' < 2 * M := by
          have hpred : 2 ^ (h' - 1) < M := Nat.pow_pred_clog_lt_self (by omega) (by omega)
          have hEq : 2 ^ h' = 2 * 2 ^ (h' - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh'_pos]
          omega
        let w_s := (σ + 1) + β * (u + 1)
        have hh'B_le : h' ^ B ≤ w_s := by
          have h1 : h' ^ B ≤ h ^ B := Nat.pow_le_pow_left hh'_le_h B
          have h2 : h ^ B = h ^ (B - 1) * h := by
            rw [mul_comm, ← pow_succ', Nat.sub_add_cancel (by omega)]
          have h3 : h ^ (B - 1) * h ≤ β * (u + 1) := Nat.mul_le_mul hβ_lo (by dsimp only [u]; omega)
          dsimp only [w_s]; omega
        obtain ⟨N_s, hNst, hNse, hNss⟩ := sortFun_le_tagFun k h' (σ + 1) (β * (u + 1))
        have hsort_vol : netVol k (sortFun k h' (σ + 1) (β * (u + 1))) ≤
            3 * netVol k (tagFun k h' w_s) + 200 * 2 ^ h' * (h' + w_s + 1) := by
          have hassoc : h' + (σ + 1) + β * (u + 1) + 1 = h' + w_s + 1 := by dsimp only [w_s]; ring
          rw [hassoc] at hNss
          exact (netVol_le_of_exists N_s hNst hNse).trans hNss
        have hTagS := hWideB h' w_s hh'_pos hh'B_le
        have hws_le : w_s ≤ 2 * (β * (u + 1)) := by
          have h1 : σ + 1 ≤ u + 1 := by dsimp only [u]; omega
          have h2 : 1 * (u + 1) ≤ β * (u + 1) := Nat.mul_le_mul_right _ hβ1
          dsimp only [w_s]; omega
        have h2h'ws : 2 ^ h' * w_s ≤ 24 * (c + 4) * 2 ^ h * h := by
          calc 2 ^ h' * w_s ≤ (2 * M) * (2 * (β * (u + 1))) := Nat.mul_le_mul (by omega) hws_le
            _ = 4 * (M * β) * (u + 1) := by ring
            _ = 4 * L (r.1 + 1) * (u + 1) := by rw [hML]
            _ ≤ 4 * (6 * 2 ^ h) * ((c + 4) * h) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hLr1) (by omega)
            _ = 24 * (c + 4) * 2 ^ h * h := by ring
        have h2h'wsR : (2 ^ h' : ℝ) * (w_s : ℝ) ≤ 24 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
          exact_mod_cast h2h'ws
        have hh'w_le : h' + w_s + 1 ≤ 3 * w_s := by
          have h1 : h' ≤ u + 1 := by dsimp only [u]; omega
          have h2 : 1 * (u + 1) ≤ β * (u + 1) := Nat.mul_le_mul_right _ hβ1
          dsimp only [w_s]; omega
        have hlinS : 2 ^ h' * (h' + w_s + 1) ≤ 72 * (c + 4) * 2 ^ h * h := by
          calc 2 ^ h' * (h' + w_s + 1) ≤ 2 ^ h' * (3 * w_s) := Nat.mul_le_mul_left _ hh'w_le
            _ = 3 * (2 ^ h' * w_s) := by ring
            _ ≤ 3 * (24 * (c + 4) * 2 ^ h * h) := Nat.mul_le_mul_left 3 h2h'ws
            _ = 72 * (c + 4) * 2 ^ h * h := by ring
        have hlinSR : ((2 ^ h' * (h' + w_s + 1) : ℕ) : ℝ) ≤
            72 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by exact_mod_cast hlinS
        have hh'_rpow : (h' : ℝ) ^ (1 / (2 * (a : ℝ))) ≤ (h : ℝ) ^ (1 / (2 * (a : ℝ))) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh'_le_h) hζ_nn
        have hTagSR : (netVol k (tagFun k h' w_s) : ℝ) ≤
            24 * C_B * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
          calc (netVol k (tagFun k h' w_s) : ℝ)
              ≤ C_B * ((2 ^ h' : ℝ) * (w_s : ℝ)) * (h' : ℝ) ^ (1 / (2 * (a : ℝ))) := by linarith [hTagS]
            _ ≤ C_B * (24 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ)) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h2h'wsR (le_of_lt hCB)) hh'_rpow (by positivity) (by positivity)
            _ = 24 * C_B * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by ring
        have hsortR : (netVol k (sortFun k h' (σ + 1) (β * (u + 1))) : ℝ) ≤
            3 * (netVol k (tagFun k h' w_s) : ℝ) + 200 * ((2 ^ h' * (h' + w_s + 1) : ℕ) : ℝ) := by
          have hcast : ((3 * netVol k (tagFun k h' w_s) + 200 * 2 ^ h' * (h' + w_s + 1) : ℕ) : ℝ) =
              3 * (netVol k (tagFun k h' w_s) : ℝ) + 200 * ((2 ^ h' * (h' + w_s + 1) : ℕ) : ℝ) := by
            push_cast; ring
          rw [← hcast]; exact_mod_cast hsort_vol
        have hmul_pos : 0 ≤ ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by positivity
        have h2h'ws_rpow : (2 ^ h' : ℝ) * (w_s : ℝ) ≤
            24 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
          have : 24 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * 1 ≤
              24 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) :=
            mul_le_mul_of_nonneg_left h1_le_hζ (by positivity)
          linarith
        have hlin_rpow : ((2 ^ h' * (h' + w_s + 1) : ℕ) : ℝ) ≤
            72 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
          have : 72 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * 1 ≤
              72 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) :=
            mul_le_mul_of_nonneg_left h1_le_hζ (by positivity)
          linarith
        have hgoal_cast : ((3 * (3 * netVol k (sortFun k h' (σ + 1) (β * (u + 1))) +
              40 * 2 ^ h' * (σ + 1 + β * (u + 1))) : ℕ) : ℝ) =
            9 * (netVol k (sortFun k h' (σ + 1) (β * (u + 1))) : ℝ) +
              120 * ((2 ^ h' : ℝ) * (w_s : ℝ)) := by
          dsimp only [w_s]; push_cast; ring
        change ((3 * (3 * netVol k (sortFun k h' (σ + 1) (β * (u + 1))) +
              40 * 2 ^ h' * (σ + 1 + β * (u + 1))) : ℕ) : ℝ) ≤ _
        rw [hgoal_cast]
        have hpos_rhs : 0 ≤ ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by positivity
        have hRHS : (648 * C_B + 140000) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) =
            27 * (24 * C_B * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) +
            140000 * (((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) := by ring
        have hL1 : 1800 * (72 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) +
            120 * (24 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) =
            132480 * (((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) := by ring
        rw [hRHS]; linarith [hsortR, hTagSR, hlin_rpow, h2h'ws_rpow, hpos_rhs, hL1]
    -- Term 3: tape wiring overhead `10 * (L r + L (r+1) + 1) * (u + 1)`
    have hTerm3 : ((10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) : ℕ) : ℝ) ≤
        130 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by
      have h1 : 10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) ≤ 130 * (c + 4) * 2 ^ h * h := by
        have h2 : L r.1 + L (r.1 + 1) + 1 ≤ 13 * 2 ^ h := by have := Nat.two_pow_pos h; omega
        calc 10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1)
            ≤ 10 * (13 * 2 ^ h) * ((c + 4) * h) := Nat.mul_le_mul (Nat.mul_le_mul_left 10 h2) (by omega)
          _ = 130 * (c + 4) * 2 ^ h * h := by ring
      have h1R : ((10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) : ℕ) : ℝ) ≤
          130 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by exact_mod_cast h1
      have h2R : 130 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * 1 ≤
          130 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) :=
        mul_le_mul_of_nonneg_left h1_le_hζ (by positivity)
      linarith
    have hsum_cast : ((3 * m₀ * (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
        3 * (if M = 1 then 20 * (β * (u + 1) + 1)
             else 3 * netVol k (sortFun k (Nat.clog 2 M) (σ + 1) (β * (u + 1))) +
               40 * 2 ^ (Nat.clog 2 M) * (σ + 1 + β * (u + 1))) +
        10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) : ℕ) : ℝ) =
        ((3 * m₀ * (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) : ℕ) : ℝ) +
        ((3 * (if M = 1 then 20 * (β * (u + 1) + 1)
             else 3 * netVol k (sortFun k (Nat.clog 2 M) (σ + 1) (β * (u + 1))) +
               40 * 2 ^ (Nat.clog 2 M) * (σ + 1 + β * (u + 1))) : ℕ) : ℝ) +
        ((10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [hsum_cast]
    have hpos_rhs : 0 ≤ ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := by positivity
    have hRHS : C_pass * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) =
        (126 * C_a + 126000) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) +
        (648 * C_B + 140000) * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) +
        130 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) +
        33870 * (((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) := by
      dsimp only [C_pass]; ring
    rw [hRHS]; linarith [hTerm1, hTerm2, hTerm3, hpos_rhs]
  -- Combine `radixTagNet_exists` with `hpass_bd` and `n_p ≤ 12 * h^(1 - 1/a)`
  have hnet := radixTagNet_exists k h v σ β n_p hβ1 hβ_dvd hβ_le_2σ hnp1 hnp_lo
  dsimp only at hnet
  have hnetR : (netVol k (tagFun k h v) : ℝ) ≤
      3 * (∑ r : Fin n_p,
        ((3 * ((L r.1 + B₀ - 1) / B₀) *
            (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
          3 * (if ((L r.1 + B₀ - 1) / B₀) * P = 1 then 20 * (β * (u + 1) + 1)
               else 3 * netVol k (sortFun k (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) (σ + 1) (β * (u + 1))) +
                 40 * 2 ^ (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) * (σ + 1 + β * (u + 1))) +
          10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) : ℕ) : ℝ)) +
      (∑ r : Fin n_p, ((L (r.1 + 1) * (u + 1) : ℕ) : ℝ)) +
      ((2000 * L n_p * (h + v + 1) + 2 ^ h * (h + 2 * v) : ℕ) : ℝ) := by
    have hcast : ((3 * (∑ r : Fin n_p,
        (3 * ((L r.1 + B₀ - 1) / B₀) *
            (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
          3 * (if ((L r.1 + B₀ - 1) / B₀) * P = 1 then 20 * (β * (u + 1) + 1)
               else 3 * netVol k (sortFun k (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) (σ + 1) (β * (u + 1))) +
                 40 * 2 ^ (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) * (σ + 1 + β * (u + 1))) +
          10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1))) +
        (∑ r : Fin n_p, L (r.1 + 1) * (u + 1)) +
        2000 * L n_p * (h + v + 1) + 2 ^ h * (h + 2 * v) : ℕ) : ℝ) =
        3 * (∑ r : Fin n_p,
          ((3 * ((L r.1 + B₀ - 1) / B₀) *
              (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
            3 * (if ((L r.1 + B₀ - 1) / B₀) * P = 1 then 20 * (β * (u + 1) + 1)
                 else 3 * netVol k (sortFun k (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) (σ + 1) (β * (u + 1))) +
                   40 * 2 ^ (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) * (σ + 1 + β * (u + 1))) +
            10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) : ℕ) : ℝ)) +
        (∑ r : Fin n_p, ((L (r.1 + 1) * (u + 1) : ℕ) : ℝ)) +
        ((2000 * L n_p * (h + v + 1) + 2 ^ h * (h + 2 * v) : ℕ) : ℝ) := by
      push_cast; ring
    rw [← hcast]; exact_mod_cast hnet
  have hrpow_mul : (h : ℝ) ^ (1 - 1 / (a : ℝ)) * ((h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) =
      (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by
    calc (h : ℝ) ^ (1 - 1 / (a : ℝ)) * ((h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))))
        = (h : ℝ) ^ (1 - 1 / (a : ℝ)) * ((h : ℝ) ^ (1 : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) := by
            rw [Real.rpow_one]
      _ = (h : ℝ) ^ ((1 - 1 / (a : ℝ)) + (1 + 1 / (2 * (a : ℝ)))) := by
            rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]
      _ = (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by
            congr 1; field_simp [ne_of_gt ha_pos]; ring
  have hsum1 : (∑ r : Fin n_p,
      ((3 * ((L r.1 + B₀ - 1) / B₀) *
          (3 * netVol k (tagFun k (2 * σ + 1) (u + 1)) + 3000 * 2 ^ (2 * σ + 1) * (u + σ + 1)) +
        3 * (if ((L r.1 + B₀ - 1) / B₀) * P = 1 then 20 * (β * (u + 1) + 1)
             else 3 * netVol k (sortFun k (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) (σ + 1) (β * (u + 1))) +
               40 * 2 ^ (Nat.clog 2 (((L r.1 + B₀ - 1) / B₀) * P)) * (σ + 1 + β * (u + 1))) +
        10 * (L r.1 + L (r.1 + 1) + 1) * (u + 1) : ℕ) : ℝ)) ≤
      12 * C_pass * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by
    calc _ ≤ ∑ _r : Fin n_p, C_pass * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) :=
          Finset.sum_le_sum fun r _ => hpass_bd r
      _ = (n_p : ℝ) * (C_pass * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (h : ℝ) ^ (1 - 1 / (a : ℝ))) *
            (C_pass * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) :=
          mul_le_mul_of_nonneg_right hnp_real (by positivity)
      _ = 12 * C_pass * (2 ^ h : ℝ) *
            ((h : ℝ) ^ (1 - 1 / (a : ℝ)) * ((h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))))) := by ring
      _ = 12 * C_pass * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by rw [hrpow_mul]
  have hsum2 : (∑ r : Fin n_p, ((L (r.1 + 1) * (u + 1) : ℕ) : ℝ)) ≤
      12 * 6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by
    have hterm : ∀ r : Fin n_p, ((L (r.1 + 1) * (u + 1) : ℕ) : ℝ) ≤
        6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) := fun r => by
      have h1 : L (r.1 + 1) * (u + 1) ≤ 6 * (c + 4) * 2 ^ h * h := by
        calc L (r.1 + 1) * (u + 1) ≤ (6 * 2 ^ h) * ((c + 4) * h) :=
              Nat.mul_le_mul (hL_bd (r.1 + 1) (by omega)) (by omega)
          _ = 6 * (c + 4) * 2 ^ h * h := by ring
      have h1R : ((L (r.1 + 1) * (u + 1) : ℕ) : ℝ) ≤ 6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
        exact_mod_cast h1
      have h2R := mul_le_mul_of_nonneg_left h1_le_hζ (show 0 ≤ 6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) by positivity)
      linarith
    calc _ ≤ ∑ _r : Fin n_p, 6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))) :=
          Finset.sum_le_sum fun r _ => hterm r
      _ = (n_p : ℝ) * (6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (h : ℝ) ^ (1 - 1 / (a : ℝ))) *
            (6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ)))) :=
          mul_le_mul_of_nonneg_right hnp_real (by positivity)
      _ = 12 * 6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) *
            ((h : ℝ) ^ (1 - 1 / (a : ℝ)) * ((h : ℝ) * (h : ℝ) ^ (1 / (2 * (a : ℝ))))) := by ring
      _ = 12 * 6 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by rw [hrpow_mul]
  have htail : ((2000 * L n_p * (h + v + 1) + 2 ^ h * (h + 2 * v) : ℕ) : ℝ) ≤
      20000 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by
    have h1 : 2000 * L n_p * (h + v + 1) + 2 ^ h * (h + 2 * v) ≤ 20000 * (c + 4) * 2 ^ h * h := by
      have hLn := hL_bd n_p (le_refl n_p)
      have ha' : h + v + 1 ≤ (c + 4) * h := by omega
      have hb' : h + 2 * v ≤ 2 * (c + 4) * h := by
        have : 2 * (c + 4) * h = 2 * (c * h) + 8 * h := by ring
        omega
      have h1a : 2000 * L n_p * (h + v + 1) ≤ 12000 * (c + 4) * 2 ^ h * h := by
        calc 2000 * L n_p * (h + v + 1) ≤ 2000 * (6 * 2 ^ h) * ((c + 4) * h) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2000 hLn) ha'
          _ = 12000 * (c + 4) * 2 ^ h * h := by ring
      have h1b : 2 ^ h * (h + 2 * v) ≤ 2 * (c + 4) * 2 ^ h * h := by
        calc 2 ^ h * (h + 2 * v) ≤ 2 ^ h * (2 * (c + 4) * h) := Nat.mul_le_mul_left _ hb'
          _ = 2 * (c + 4) * 2 ^ h * h := by ring
      nlinarith only [h1a, h1b]
    have h1R : ((2000 * L n_p * (h + v + 1) + 2 ^ h * (h + 2 * v) : ℕ) : ℝ) ≤
        20000 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by exact_mod_cast h1
    have hpow_le : (h : ℝ) ≤ (h : ℝ) ^ (1 + (1 - 1 / (2 * (a : ℝ)))) := by
      rw [Real.rpow_add hh_pos, Real.rpow_one]
      calc (h : ℝ) = (h : ℝ) * 1 := (mul_one _).symm
        _ ≤ (h : ℝ) * (h : ℝ) ^ (1 - 1 / (2 * (a : ℝ))) := mul_le_mul_of_nonneg_left h1_le_hκ (by positivity)
    have h2R := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 20000 * ((c + 4 : ℕ) : ℝ) * (2 ^ h : ℝ) by positivity)
    linarith
  dsimp only [C_big]
  linarith [hnetR, hsum1, hsum2, htail]

private lemma subquadTag_and_sort (k : Type) [Field k]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ c : ℕ, 1 ≤ c →
        ∃ C : ℝ, 0 < C ∧
          ∀ h : ℕ, 1 ≤ h →
            (∀ w : ℕ, w ≤ c * h →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) ∧
            (∀ lkey v : ℕ, lkey + v ≤ c * h →
              (netVol k (sortFun k h lkey v) : ℝ) ≤ C * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) := by
  obtain ⟨a, C_a, ha, hCa, hWideA⟩ := hWide (1 / 2) (by norm_num)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  obtain ⟨B, C_B, hB, hCB, hWideB⟩ := hWide (1 / (2 * (a : ℝ))) (by positivity)
  let κ : ℝ := 1 - 1 / (2 * (a : ℝ))
  have hκ0 : 0 < κ := by
    dsimp only [κ]
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have : 1 / (2 * (a : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hκ1 : κ < 1 := by
    dsimp only [κ]
    have : (0 : ℝ) < 1 / (2 * (a : ℝ)) := by positivity
    linarith
  obtain ⟨h₀, hh₀16, hLarge⟩ := subquadTag_large_h k a B C_a C_B ha hB hCa hCB hWideA hWideB
  refine ⟨κ, hκ0, hκ1, fun c hc => ?_⟩
  obtain ⟨C_big, hCbig, hTagLarge⟩ := hLarge c hc
  let M_sm : ℝ := ((c * h₀ + h₀ ^ a : ℕ) : ℝ)
  let C_sm : ℝ := 3 * C_a * M_sm * ((h₀ : ℝ) ^ (1 / 2 : ℝ)) + 20 * ((h₀ : ℝ) + M_sm + 1)
  have hCsm : 0 < C_sm := by positivity
  let C_tag : ℝ := max C_sm C_big
  have hCtag : 0 < C_tag := lt_of_lt_of_le hCsm (le_max_left _ _)
  let C : ℝ := max C_tag (3 * C_tag + 200 * ((c + 2 : ℕ) : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le hCtag (le_max_left _ _)
  have hTagAll : ∀ h : ℕ, 1 ≤ h → ∀ w : ℕ, w ≤ c * h →
      (netVol k (tagFun k h w) : ℝ) ≤ C_tag * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    intro h hh w hw
    by_cases hbig : h₀ ≤ h
    · have h1 := hTagLarge h w hbig hw
      have hle : C_big ≤ C_tag := le_max_right _ _
      have hpos : 0 ≤ (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
      calc (netVol k (tagFun k h w) : ℝ)
          ≤ C_big * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := h1
        _ ≤ C_tag * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by nlinarith only [hle, hpos]
    · have hlt : h < h₀ := by omega
      let w₁ := max w (h ^ a)
      have hpad := tagFun_pad_le k h w w₁ (le_max_left _ _)
      have hW1 := hWideA h w₁ hh (le_max_right _ _)
      have hw₁_le : (w₁ : ℝ) ≤ M_sm := by
        have h1 : w₁ ≤ c * h₀ + h₀ ^ a := by
          dsimp only [w₁]; refine max_le ?_ ?_
          · have : c * h ≤ c * h₀ := Nat.mul_le_mul_left c (by omega); omega
          · have : h ^ a ≤ h₀ ^ a := Nat.pow_le_pow_left (by omega) a; omega
        dsimp only [M_sm]; exact_mod_cast h1
      have hh_le_h₀ : (h : ℝ) ≤ (h₀ : ℝ) := by exact_mod_cast (show h ≤ h₀ by omega)
      have hhrpow : (h : ℝ) ^ (1 / 2 : ℝ) ≤ (h₀ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hh_le_h₀ (by norm_num)
      have h1_le_pow : (1 : ℝ) ≤ (h : ℝ) ^ (1 + κ) :=
        Real.one_le_rpow (by exact_mod_cast hh) (by linarith)
      have hpadR : (netVol k (tagFun k h w) : ℝ) ≤
          3 * (netVol k (tagFun k h w₁) : ℝ) + 20 * (2 ^ h : ℝ) * ((h : ℝ) + (w₁ : ℝ) + 1) := by
        exact_mod_cast hpad
      have hW1' : (netVol k (tagFun k h w₁) : ℝ) ≤
          C_a * (2 ^ h : ℝ) * M_sm * (h₀ : ℝ) ^ (1 / 2 : ℝ) := by
        calc (netVol k (tagFun k h w₁) : ℝ)
            ≤ C_a * (2 ^ h : ℝ) * (w₁ : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) := hW1
          _ ≤ C_a * (2 ^ h : ℝ) * M_sm * (h₀ : ℝ) ^ (1 / 2 : ℝ) := by
              refine mul_le_mul ?_ hhrpow (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hw₁_le (by positivity)
      have h20' : 20 * (2 ^ h : ℝ) * ((h : ℝ) + (w₁ : ℝ) + 1) ≤
          20 * ((h₀ : ℝ) + M_sm + 1) * (2 ^ h : ℝ) := by
        have hpos : 0 ≤ 20 * (2 ^ h : ℝ) := by positivity
        nlinarith only [hh_le_h₀, hw₁_le, hpos]
      have hsm_le : (netVol k (tagFun k h w) : ℝ) ≤ C_sm * (2 ^ h : ℝ) := by
        dsimp only [C_sm]; linarith [hpadR, hW1', h20']
      have hle_tag : C_sm ≤ C_tag := le_max_left _ _
      calc (netVol k (tagFun k h w) : ℝ)
          ≤ C_sm * (2 ^ h : ℝ) * 1 := by linarith
        _ ≤ C_tag * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hle_tag (by positivity)) h1_le_pow (by norm_num) (by positivity)
  refine ⟨C, hC_pos, fun h hh => ⟨fun w hw => ?_, fun lkey v hlv => ?_⟩⟩
  · have h1 := hTagAll h hh w hw
    have hle : C_tag ≤ C := le_max_left _ _
    have hpos : 0 ≤ (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
    calc (netVol k (tagFun k h w) : ℝ)
        ≤ C_tag * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := h1
      _ ≤ C * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by nlinarith only [hle, hpos]
  · obtain ⟨N_s, hNst, hNse, hNss⟩ := sortFun_le_tagFun k h lkey v
    have hvol : netVol k (sortFun k h lkey v) ≤
        3 * netVol k (tagFun k h (lkey + v)) + 200 * 2 ^ h * (h + lkey + v + 1) :=
      (netVol_le_of_exists N_s hNst hNse).trans hNss
    have hvolR : (netVol k (sortFun k h lkey v) : ℝ) ≤
        3 * (netVol k (tagFun k h (lkey + v)) : ℝ) +
          200 * (2 ^ h : ℝ) * ((h + lkey + v + 1 : ℕ) : ℝ) := by
      have hcast : ((3 * netVol k (tagFun k h (lkey + v)) + 200 * 2 ^ h * (h + lkey + v + 1) : ℕ) : ℝ) =
          3 * (netVol k (tagFun k h (lkey + v)) : ℝ) +
            200 * (2 ^ h : ℝ) * ((h + lkey + v + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [← hcast]; exact_mod_cast hvol
    have hTag := hTagAll h hh (lkey + v) hlv
    have hlin : ((h + lkey + v + 1 : ℕ) : ℝ) ≤ ((c + 2 : ℕ) : ℝ) * (h : ℝ) ^ (1 + κ) := by
      have h1 : h + lkey + v + 1 ≤ (c + 2) * h := by
        have : (c + 2) * h = c * h + 2 * h := by ring
        omega
      have h1R : ((h + lkey + v + 1 : ℕ) : ℝ) ≤ ((c + 2 : ℕ) : ℝ) * (h : ℝ) := by exact_mod_cast h1
      have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
      have h1_le : (1 : ℝ) ≤ (h : ℝ) ^ κ := Real.one_le_rpow (by exact_mod_cast hh) (le_of_lt hκ0)
      have hpow : (h : ℝ) ≤ (h : ℝ) ^ (1 + κ) := by
        rw [Real.rpow_add hh_pos, Real.rpow_one]
        calc (h : ℝ) = (h : ℝ) * 1 := (mul_one _).symm
          _ ≤ (h : ℝ) * (h : ℝ) ^ κ := mul_le_mul_of_nonneg_left h1_le (by positivity)
      calc ((h + lkey + v + 1 : ℕ) : ℝ) ≤ ((c + 2 : ℕ) : ℝ) * (h : ℝ) := h1R
        _ ≤ ((c + 2 : ℕ) : ℝ) * (h : ℝ) ^ (1 + κ) := mul_le_mul_of_nonneg_left hpow (by positivity)
    have h200 : 200 * (2 ^ h : ℝ) * ((h + lkey + v + 1 : ℕ) : ℝ) ≤
        200 * ((c + 2 : ℕ) : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
      have h := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 200 * (2 ^ h : ℝ) by positivity)
      linarith
    have hleC : 3 * C_tag + 200 * ((c + 2 : ℕ) : ℝ) ≤ C := le_max_right _ _
    have hpos : 0 ≤ (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
    calc (netVol k (sortFun k h lkey v) : ℝ)
        ≤ (3 * C_tag + 200 * ((c + 2 : ℕ) : ℝ)) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
          linarith [hvolR, hTag, h200]
      _ ≤ C * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by nlinarith only [hleC, hpos]

end SimpleOmega94.SortingAndBatchedLookup

/-! ## Section 7: Final solution matching `SimpleOmega94.sorting_and_batched_lookup` -/

open SimpleOmega94 in
theorem solution
    (k : Type) [Field k]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      (∀ c : ℕ, 1 ≤ c →
        ∃ C : ℝ, 0 < C ∧
          ∀ h : ℕ, 1 ≤ h →
            (∀ w : ℕ, w ≤ c * h →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) ∧
            (∀ lkey v : ℕ, lkey + v ≤ c * h →
              (netVol k (sortFun k h lkey v) : ℝ) ≤ C * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ))) ∧
      (∃ C_lk : ℝ, 0 < C_lk ∧
        ∀ (K : Type) [Field K], (k →+* K) → ∀ (nExt u : ℕ) (T : TensorNet K nExt),
          (∀ v : Fin T.numVerts, T.deg v ≤ u) →
          (netVol K (tensorPowFun (2 ^ u) T.eval) : ℝ) ≤
            C_lk * (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ)) := by
  obtain ⟨κ, hκ0, hκ1, hPart1⟩ := SimpleOmega94.SortingAndBatchedLookup.subquadTag_and_sort k hWide
  obtain ⟨C₂, hC₂, h2⟩ := hPart1 2 (by omega)
  have hSort : ∀ h : ℕ, 1 ≤ h →
      (netVol k (sortFun k h h h) : ℝ) ≤ C₂ * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) :=
    fun h hh => (h2 h hh).2 h h (by omega)
  obtain ⟨C_lk, hClk, hPart2⟩ :=
    SimpleOmega94.SortingAndBatchedLookup.batched_lookup_of_sort_bound k κ C₂ hκ0 hC₂ hSort
  exact ⟨κ, hκ0, hκ1, hPart1, C_lk, hClk, hPart2⟩
