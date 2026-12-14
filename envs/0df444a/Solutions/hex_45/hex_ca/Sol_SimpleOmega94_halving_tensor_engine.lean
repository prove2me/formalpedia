-- Prove2me | solution 1 for SimpleOmega94.halving_tensor_engine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T15:50:06.608693+00:00
-- url     : https://prove2.me/submissions/4820c67a-f414-4e40-ad41-4c623c46bd8f

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_93.hex_c5.Thm_SimpleOmega94_six_sites_gadget
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.HalvingTensorEngine

/-! ## Section 1: Base-change, `u`-powering, and primitive `u`-powered aux tables -/

private lemma tensorNet_baseChange {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (nExt : ℕ) (N : TensorNet k nExt) (x : Fin nExt → Bool) :
    ι (N.eval x) =
      ({ numVerts := N.numVerts
         numIntEdges := N.numIntEdges
         deg := N.deg
         wire := N.wire
         int_deg_le_two := N.int_deg_le_two
         ext_deg_le_one := N.ext_deg_le_one
         table := fun v a => ι (N.table v a) } : TensorNet K nExt).eval x := by
  simp only [TensorNet.eval, map_sum, map_prod]

private lemma netVol_tensorPowFun_le {k : Type} [Field k] (d u : ℕ)
    (T : (Fin d → Bool) → k) (hd : d ≤ 3) (_hu : 1 ≤ u) :
    netVol k (tensorPowFun u T) ≤ (d + 1) * u := by
  let N : TensorNet k (u * d) := {
    numVerts := u
    numIntEdges := 0
    deg := fun _ => d
    wire := fun v p => Sum.inr (finProdFinEquiv (v, p))
    int_deg_le_two := fun e => Fin.elim0 e
    ext_deg_le_one := fun b => by
      have hsub : (Finset.univ.filter fun vp : Σ _v : Fin u, Fin d =>
          (Sum.inr (finProdFinEquiv (vp.1, vp.2)) : Fin 0 ⊕ Fin (u * d)) = Sum.inr b) ⊆
          {⟨(finProdFinEquiv.symm b).1, (finProdFinEquiv.symm b).2⟩} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
          Finset.mem_singleton] at hvp ⊢
        have h := congrArg finProdFinEquiv.symm hvp
        simp only [Equiv.symm_apply_apply] at h
        cases vp with | mk v p => cases h; rfl
      exact le_trans (Finset.card_le_card hsub) (by simp)
    table := fun _ => T
  }
  have htriv : N.isTrivalent := fun _ => hd
  have heval : N.eval = tensorPowFun u T := by
    funext x; simp only [TensorNet.eval, tensorPowFun, N]; rw [Fintype.sum_unique]; rfl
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
      have hsub : (Finset.univ.filter fun vp : Σ _v : Fin u, Fin 1 =>
          (Sum.inr vp.1 : Fin 0 ⊕ Fin u) = Sum.inr b) ⊆ {⟨b, 0⟩} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
          Finset.mem_singleton] at hvp ⊢
        cases vp with | mk v p => have hp : p = 0 := Fin.eq_zero p; subst hvp; subst hp; rfl
      exact le_trans (Finset.card_le_card hsub) (by simp)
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
    netVol k (fun x : Fin (2 * u) → Bool =>
      if ∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u Nat.zero_lt_two)⟩ =
        x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩
      then (1 : k) else 0) ≤ 3 * u := by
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
  have heval : N.eval = fun x : Fin (2 * u) → Bool =>
      if ∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u Nat.zero_lt_two)⟩ =
        x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩
      then (1 : k) else 0 := by
    funext x; simp only [TensorNet.eval, N]; rw [Fintype.sum_unique]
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

private lemma netVol_copy3_le {k : Type} [Field k] (u : ℕ) :
    netVol k (fun x : Fin (3 * u) → Bool =>
      if ∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_succ 2))⟩ =
          x ⟨u + i.1, Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
            (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ ∧
        x ⟨u + i.1, Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
            (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ =
          x ⟨2 * u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (2 * u))
            (Nat.succ_mul 2 u).symm⟩
      then (1 : k) else 0) ≤ 4 * u := by
  let extIdx (v : Fin u) (p : Fin 3) : Fin (3 * u) :=
    if p.1 = 0 then
      ⟨v.1, Nat.lt_of_lt_of_le v.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_succ 2))⟩
    else if p.1 = 1 then
      ⟨u + v.1, Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left v.2 u) (Nat.two_mul u).symm)
        (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩
    else
      ⟨2 * u + v.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left v.2 (2 * u))
        (Nat.succ_mul 2 u).symm⟩
  let N : TensorNet k (3 * u) := {
    numVerts := u
    numIntEdges := 0
    deg := fun _ => 3
    wire := fun v p => Sum.inr (extIdx v p)
    int_deg_le_two := fun e => Fin.elim0 e
    ext_deg_le_one := fun b => by
      refine Finset.card_le_one.mpr ?_
      intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq] at h₁ h₂
      have heq := congrArg Fin.val (h₁.trans h₂.symm)
      fin_cases p₁ <;> fin_cases p₂ <;> dsimp only [extIdx] at heq <;>
        simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at heq
      · exact Sigma.ext (Fin.ext heq) (heq_of_eq rfl)
      · omega
      · omega
      · omega
      · have hv : v₁ = v₂ := Fin.ext (by omega); subst hv; rfl
      · omega
      · omega
      · omega
      · have hv : v₁ = v₂ := Fin.ext (by omega); subst hv; rfl
    table := fun _ a => if a 0 = a 1 ∧ a 1 = a 2 then 1 else 0
  }
  have htriv : N.isTrivalent := fun _ => le_rfl
  have heval : N.eval = fun x : Fin (3 * u) → Bool =>
      if ∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_succ 2))⟩ =
          x ⟨u + i.1, Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
            (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ ∧
        x ⟨u + i.1, Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
            (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ =
          x ⟨2 * u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (2 * u))
            (Nat.succ_mul 2 u).symm⟩
      then (1 : k) else 0 := by
    funext x; simp only [TensorNet.eval, N]; rw [Fintype.sum_unique]
    by_cases h : ∀ i : Fin u, x (extIdx i 0) = x (extIdx i 1) ∧ x (extIdx i 1) = x (extIdx i 2)
    · have h' : ∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_succ 2))⟩ =
          x ⟨u + i.1, Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
            (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ ∧
        x ⟨u + i.1, Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
            (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ =
          x ⟨2 * u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (2 * u))
            (Nat.succ_mul 2 u).symm⟩ := by simpa [extIdx] using h
      rw [if_pos h']; exact Finset.prod_eq_one fun i _ => by simp [h i]
    · have h' : ¬∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_succ 2))⟩ =
          x ⟨u + i.1, Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
            (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ ∧
        x ⟨u + i.1, Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
            (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ =
          x ⟨2 * u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (2 * u))
            (Nat.succ_mul 2 u).symm⟩ := by simpa [extIdx] using h
      rw [if_neg h']; push Not at h; rcases h with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact if_neg (fun ⟨h1, h2⟩ => hi h1 h2)
  have hsize : N.size = 4 * u := by simp only [TensorNet.size, N]; omega
  exact Nat.sInf_le ⟨N, htriv, heval, hsize⟩

/-! ## Section 2: Trivalent realizability of Boolean functions (for `Nat.sInf_mem`) -/

private lemma pin_last_true {k : Type} [Field k] {n : ℕ} (N : TensorNet k (n + 1))
    (hN : N.isTrivalent) :
    ∃ M : TensorNet k n, M.isTrivalent ∧
      M.eval = fun x => N.eval (Fin.snoc x true) := by
  let V := N.numVerts
  let E := N.numIntEdges
  let degM (v : Fin (V + 1)) : ℕ := if h : v.1 < V then N.deg ⟨v.1, h⟩ else 1
  let wireM (v : Fin (V + 1)) (p : Fin (degM v)) : Fin (E + 1) ⊕ Fin n :=
    if h : v.1 < V then
      match N.wire ⟨v.1, h⟩ (p.cast (by simp [degM, h])) with
      | Sum.inl ie => Sum.inl ⟨ie.1, by omega⟩
      | Sum.inr eb =>
        if heb : eb.1 < n then Sum.inr ⟨eb.1, heb⟩ else Sum.inl ⟨E, by omega⟩
    else Sum.inl ⟨E, by omega⟩
  let tabM (v : Fin (V + 1)) (a : Fin (degM v) → Bool) : k :=
    if h : v.1 < V then N.table ⟨v.1, h⟩ (fun q => a (q.cast (by simp [degM, h])))
    else if a ⟨0, by simp [degM, h]⟩ = true then 1 else 0
  have hint : ∀ e : Fin (E + 1),
      (Finset.univ.filter fun vp : Σ v : Fin (V + 1), Fin (degM v) => wireM vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
    intro e
    by_cases he : e.1 < E
    · let S0 := Finset.univ.filter fun vp : Σ v : Fin (V + 1), Fin (degM v) => wireM vp.1 vp.2 = Sum.inl e
      have hle : S0.card ≤
        (Finset.univ.filter fun vp : Σ v : Fin V, Fin (N.deg v) =>
          N.wire vp.1 vp.2 = Sum.inl ⟨e.1, he⟩).card := by
        rcases S0.eq_empty_or_nonempty with hempty | ⟨⟨v₀, p₀⟩, h₀⟩
        · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · have hv₀ : v₀.1 < V := by
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at h₀
            by_contra hnv; dsimp only [wireM] at h₀; rw [dif_neg hnv] at h₀
            have := congrArg Fin.val (Sum.inl.inj h₀); dsimp at this; omega
          let defVal : Σ v : Fin V, Fin (N.deg v) := ⟨⟨v₀.1, hv₀⟩, p₀.cast (by simp [degM, hv₀])⟩
          refine Finset.card_le_card_of_injOn
            (fun vp => if hv : vp.1.1 < V then ⟨⟨vp.1.1, hv⟩, vp.2.cast (by simp [degM, hv])⟩ else defVal) ?_ ?_
          · intro ⟨v, p⟩ hvp
            simp only [S0, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hv : v.1 < V := by
              by_contra hnv; dsimp only [wireM] at hvp; rw [dif_neg hnv] at hvp
              have := congrArg Fin.val (Sum.inl.inj hvp); dsimp at this; omega
            rw [dif_pos hv]
            dsimp only [wireM] at hvp; rw [dif_pos hv] at hvp
            cases hw : N.wire ⟨v.1, hv⟩ (p.cast (by simp [degM, hv])) with
            | inl ie =>
              rw [hw] at hvp; have hval := congrArg Fin.val (Sum.inl.inj hvp); dsimp at hval
              exact congrArg Sum.inl (Fin.ext hval)
            | inr eb =>
              rw [hw] at hvp; dsimp only at hvp
              by_cases heb : eb.1 < n
              · rw [dif_pos heb] at hvp; cases hvp
              · rw [dif_neg heb] at hvp; have hval := congrArg Fin.val (Sum.inl.inj hvp); dsimp at hval; omega
          · intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ hEq
            simp only [S0, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            have hv₁ : v₁.1 < V := by
              by_contra hnv; dsimp only [wireM] at h₁; rw [dif_neg hnv] at h₁
              have := congrArg Fin.val (Sum.inl.inj h₁); dsimp at this; omega
            have hv₂ : v₂.1 < V := by
              by_contra hnv; dsimp only [wireM] at h₂; rw [dif_neg hnv] at h₂
              have := congrArg Fin.val (Sum.inl.inj h₂); dsimp at this; omega
            simp only [hv₁, hv₂, ↓reduceDIte, Sigma.mk.inj_iff, Fin.mk.injEq] at hEq
            have hveq : v₁ = v₂ := Fin.ext hEq.1; subst hveq
            have hpeq : p₁ = p₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq hEq.2))
            subst hpeq; rfl
      exact le_trans hle (N.int_deg_le_two ⟨e.1, he⟩)
    · let S := Finset.univ.filter fun vp : Σ v : Fin (V + 1), Fin (degM v) => wireM vp.1 vp.2 = Sum.inl e
      have hsplit : (S.filter fun vp => vp.1.1 < V).card + (S.filter fun vp => ¬vp.1.1 < V).card = S.card :=
        Finset.card_filter_add_card_filter_not (s := S) (p := fun vp => vp.1.1 < V)
      rw [← hsplit]
      have h1 : (S.filter fun vp => vp.1.1 < V).card ≤
          (Finset.univ.filter fun vp : Σ v : Fin V, Fin (N.deg v) =>
            N.wire vp.1 vp.2 = Sum.inr (Fin.last n)).card := by
        rcases (S.filter fun vp => vp.1.1 < V).eq_empty_or_nonempty with hempty | ⟨⟨v₀, p₀⟩, h₀⟩
        · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · have hv₀ : v₀.1 < V := (Finset.mem_filter.mp h₀).2
          let defVal : Σ v : Fin V, Fin (N.deg v) := ⟨⟨v₀.1, hv₀⟩, p₀.cast (by simp [degM, hv₀])⟩
          refine Finset.card_le_card_of_injOn
            (fun vp => if hv : vp.1.1 < V then ⟨⟨vp.1.1, hv⟩, vp.2.cast (by simp [degM, hv])⟩ else defVal) ?_ ?_
          · intro ⟨v, p⟩ hvp
            simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            rw [dif_pos hvp.2]
            dsimp only [wireM] at hvp; rw [dif_pos hvp.2] at hvp
            cases hw : N.wire ⟨v.1, hvp.2⟩ (p.cast (by simp [degM, hvp.2])) with
            | inl ie =>
              rw [hw] at hvp; have hval := congrArg Fin.val (Sum.inl.inj hvp.1); dsimp at hval
              have := ie.2; omega
            | inr eb =>
              rw [hw] at hvp; dsimp only at hvp; split_ifs at hvp with heb
              · cases hvp.1
              · exact congrArg Sum.inr (Fin.ext (by have := eb.2; simp only [Fin.val_last]; omega))
          · intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ hEq
            simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            simp only [h₁.2, h₂.2, ↓reduceDIte, Sigma.mk.inj_iff, Fin.mk.injEq] at hEq
            have hveq : v₁ = v₂ := Fin.ext hEq.1; subst hveq
            have hpeq : p₁ = p₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq hEq.2))
            subst hpeq; rfl
      have h2 : (S.filter fun vp => ¬vp.1.1 < V).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hveq : v₁ = v₂ := Fin.ext (by omega); subst hveq
        have hd : degM v₁ = 1 := by simp [degM, h₁.2]
        have hp1 : p₁.1 < 1 := by rw [← hd]; exact p₁.2
        have hp2 : p₂.1 < 1 := by rw [← hd]; exact p₂.2
        have hpeq : p₁ = p₂ := Fin.ext (by omega)
        subst hpeq; rfl
      exact Nat.add_le_add (le_trans h1 (N.ext_deg_le_one (Fin.last n))) h2
  have hext : ∀ b : Fin n,
      (Finset.univ.filter fun vp : Σ v : Fin (V + 1), Fin (degM v) => wireM vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    let Sb := Finset.univ.filter fun vp : Σ v : Fin (V + 1), Fin (degM v) => wireM vp.1 vp.2 = Sum.inr b
    have hle : Sb.card ≤
      (Finset.univ.filter fun vp : Σ v : Fin V, Fin (N.deg v) =>
        N.wire vp.1 vp.2 = Sum.inr b.castSucc).card := by
      rcases Sb.eq_empty_or_nonempty with hempty | ⟨⟨v₀, p₀⟩, h₀⟩
      · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      · have hv₀ : v₀.1 < V := by
          simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and] at h₀
          by_contra hnv; dsimp only [wireM] at h₀; rw [dif_neg hnv] at h₀; cases h₀
        let defVal : Σ v : Fin V, Fin (N.deg v) := ⟨⟨v₀.1, hv₀⟩, p₀.cast (by simp [degM, hv₀])⟩
        refine Finset.card_le_card_of_injOn
          (fun vp => if hv : vp.1.1 < V then ⟨⟨vp.1.1, hv⟩, vp.2.cast (by simp [degM, hv])⟩ else defVal) ?_ ?_
        · intro ⟨v, p⟩ hvp
          simp only [Sb, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
          have hv : v.1 < V := by
            by_contra hnv; dsimp only [wireM] at hvp; rw [dif_neg hnv] at hvp; cases hvp
          rw [dif_pos hv]
          dsimp only [wireM] at hvp; rw [dif_pos hv] at hvp
          cases hw : N.wire ⟨v.1, hv⟩ (p.cast (by simp [degM, hv])) with
          | inl ie => rw [hw] at hvp; cases hvp
          | inr eb =>
            rw [hw] at hvp; dsimp only at hvp
            by_cases heb : eb.1 < n
            · rw [dif_pos heb] at hvp; have hval := congrArg Fin.val (Sum.inr.inj hvp); dsimp at hval
              exact congrArg Sum.inr (Fin.ext hval)
            · rw [dif_neg heb] at hvp; cases hvp
        · intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ hEq
          simp only [Sb, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have hv₁ : v₁.1 < V := by
            by_contra hnv; dsimp only [wireM] at h₁; rw [dif_neg hnv] at h₁; cases h₁
          have hv₂ : v₂.1 < V := by
            by_contra hnv; dsimp only [wireM] at h₂; rw [dif_neg hnv] at h₂; cases h₂
          simp only [hv₁, hv₂, ↓reduceDIte, Sigma.mk.inj_iff, Fin.mk.injEq] at hEq
          have hveq : v₁ = v₂ := Fin.ext hEq.1; subst hveq
          have hpeq : p₁ = p₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq hEq.2))
          subst hpeq; rfl
    exact le_trans hle (N.ext_deg_le_one b.castSucc)
  let M : TensorNet k n := {
    numVerts := V + 1
    numIntEdges := E + 1
    deg := degM
    wire := wireM
    int_deg_le_two := hint
    ext_deg_le_one := hext
    table := tabM
  }
  refine ⟨M, fun v => by dsimp only [M, degM]; split_ifs with h; exact hN ⟨v.1, h⟩; omega, ?_⟩
  funext x
  simp only [TensorNet.eval, M]
  let eAssign : (Fin (E + 1) → Bool) ≃ (Fin E → Bool) × Bool :=
    { toFun := fun a => (Fin.init a, a (Fin.last E))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun a => Fin.snoc_init_self a
      right_inv := fun ⟨a, b⟩ => Prod.ext (by ext i; simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last]) }
  trans ∑ p : (Fin E → Bool) × Bool,
      ∏ v : Fin (V + 1), tabM v fun q => Sum.elim (eAssign.symm p) x (wireM v q)
  · exact Fintype.sum_equiv eAssign _ _ fun a => by simp
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hlastE : (⟨E, Nat.lt_succ_self E⟩ : Fin (E + 1)) = Fin.last E := rfl
    have hfalse : ∀ a : Fin E → Bool,
        (∏ v : Fin (V + 1), tabM v fun p => Sum.elim (Fin.snoc a false) x (wireM v p)) = 0 := fun a =>
      Finset.prod_eq_zero (Finset.mem_univ (Fin.last V)) (by
        simp [tabM, wireM, hlastE, Fin.snoc_last])
    refine Finset.sum_congr rfl fun a _ => ?_
    change (∏ v : Fin (V + 1), tabM v fun p => Sum.elim (Fin.snoc a true) x (wireM v p)) +
      (∏ v : Fin (V + 1), tabM v fun p => Sum.elim (Fin.snoc a false) x (wireM v p)) = _
    rw [hfalse a, add_zero]
    rw [Fin.prod_univ_castSucc]
    have hlast : tabM (Fin.last V) (fun p => Sum.elim (Fin.snoc a true) x (wireM (Fin.last V) p)) = 1 := by
      simp [tabM, wireM, hlastE, Fin.snoc_last]
    rw [hlast, mul_one]
    refine Finset.prod_congr rfl fun v _ => ?_
    dsimp only [tabM, Fin.val_castSucc]; rw [dif_pos v.2]
    congr 1; funext q
    dsimp only [wireM, Fin.val_castSucc]; rw [dif_pos v.2]
    have hcast : ∀ (m : ℕ) (h1 : N.deg ⟨v.1, v.2⟩ = m) (h2 : m = N.deg ⟨v.1, v.2⟩),
        N.wire ⟨v.1, v.2⟩ ((q.cast h1).cast h2) = N.wire v q := by
      rintro _ rfl _; exact congrArg (N.wire v) (by ext; rfl)
    rw [hcast]
    cases hw : N.wire v q with
    | inl ie =>
      simp only [Sum.elim_inl, Fin.snoc]; rw [dif_pos ie.2]; rfl
    | inr eb =>
      dsimp only
      by_cases heb : eb.1 < n
      · rw [dif_pos heb]; simp only [Sum.elim_inr, Fin.snoc, dif_pos heb]; rfl
      · have heb_eq : eb = Fin.last n := Fin.ext (by have := eb.2; simp only [Fin.val_last]; omega)
        rw [dif_neg heb]; simp [hlastE, Fin.snoc_last, heb_eq]

private def muxDeg {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (v : Fin (N0.numVerts + N1.numVerts + n + 4)) : ℕ :=
  if h0 : v.1 < N0.numVerts then N0.deg ⟨v.1, h0⟩
  else if h1 : v.1 < N0.numVerts + N1.numVerts then N1.deg ⟨v.1 - N0.numVerts, by omega⟩
  else 3

private def muxWire {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (v : Fin (N0.numVerts + N1.numVerts + n + 4)) (p : Fin (muxDeg N0 N1 v)) :
    Fin (N0.numIntEdges + N1.numIntEdges + 2 * n + 6) ⊕ Fin (n + 2) :=
  let E0 := N0.numIntEdges
  let eBase := E0 + N1.numIntEdges
  if h0 : v.1 < N0.numVerts then
    match N0.wire ⟨v.1, h0⟩ (p.cast (by simp [muxDeg, h0])) with
    | Sum.inl ie => Sum.inl ⟨ie.1, by omega⟩
    | Sum.inr eb =>
      if eb.1 < n then Sum.inl ⟨eBase + eb.1, by omega⟩
      else Sum.inl ⟨eBase + 2 * n, by omega⟩
  else if h1 : v.1 < N0.numVerts + N1.numVerts then
    match N1.wire ⟨v.1 - N0.numVerts, by omega⟩ (p.cast (by simp [muxDeg, h0, h1])) with
    | Sum.inl ie => Sum.inl ⟨E0 + ie.1, by omega⟩
    | Sum.inr eb =>
      if eb.1 < n then Sum.inl ⟨eBase + n + eb.1, by omega⟩
      else Sum.inl ⟨eBase + 2 * n + 1, by omega⟩
  else if h2 : v.1 < N0.numVerts + N1.numVerts + n then
    let i := v.1 - (N0.numVerts + N1.numVerts)
    if p.1 = 0 then Sum.inr ⟨i + 1, by omega⟩
    else if p.1 = 1 then Sum.inl ⟨eBase + i, by omega⟩
    else Sum.inl ⟨eBase + n + i, by omega⟩
  else if v.1 = N0.numVerts + N1.numVerts + n then
    if p.1 = 0 then Sum.inr ⟨0, by omega⟩
    else if p.1 = 1 then Sum.inl ⟨eBase + 2 * n + 2, by omega⟩
    else Sum.inl ⟨eBase + 2 * n + 3, by omega⟩
  else if v.1 = N0.numVerts + N1.numVerts + n + 1 then
    if p.1 = 0 then Sum.inl ⟨eBase + 2 * n + 2, by omega⟩
    else if p.1 = 1 then Sum.inl ⟨eBase + 2 * n, by omega⟩
    else Sum.inl ⟨eBase + 2 * n + 4, by omega⟩
  else if v.1 = N0.numVerts + N1.numVerts + n + 2 then
    if p.1 = 0 then Sum.inl ⟨eBase + 2 * n + 3, by omega⟩
    else if p.1 = 1 then Sum.inl ⟨eBase + 2 * n + 1, by omega⟩
    else Sum.inl ⟨eBase + 2 * n + 5, by omega⟩
  else
    if p.1 = 0 then Sum.inl ⟨eBase + 2 * n + 4, by omega⟩
    else if p.1 = 1 then Sum.inl ⟨eBase + 2 * n + 5, by omega⟩
    else Sum.inr ⟨n + 1, by omega⟩

private def muxTab {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (v : Fin (N0.numVerts + N1.numVerts + n + 4)) (a : Fin (muxDeg N0 N1 v) → Bool) : k :=
  if h0 : v.1 < N0.numVerts then N0.table ⟨v.1, h0⟩ (fun q => a (q.cast (by simp [muxDeg, h0])))
  else if h1 : v.1 < N0.numVerts + N1.numVerts then
    N1.table ⟨v.1 - N0.numVerts, by omega⟩ (fun q => a (q.cast (by simp [muxDeg, h0, h1])))
  else if v.1 < N0.numVerts + N1.numVerts + n then
    if a ⟨0, by simp [muxDeg, h0, h1]⟩ = a ⟨1, by simp [muxDeg, h0, h1]⟩ ∧
       a ⟨1, by simp [muxDeg, h0, h1]⟩ = a ⟨2, by simp [muxDeg, h0, h1]⟩ then 1 else 0
  else if v.1 = N0.numVerts + N1.numVerts + n then
    if a ⟨0, by simp [muxDeg, h0, h1]⟩ = a ⟨1, by simp [muxDeg, h0, h1]⟩ ∧
       a ⟨1, by simp [muxDeg, h0, h1]⟩ = a ⟨2, by simp [muxDeg, h0, h1]⟩ then 1 else 0
  else if v.1 = N0.numVerts + N1.numVerts + n + 1 then
    if a ⟨2, by simp [muxDeg, h0, h1]⟩ = (!a ⟨0, by simp [muxDeg, h0, h1]⟩ && a ⟨1, by simp [muxDeg, h0, h1]⟩) then 1 else 0
  else if v.1 = N0.numVerts + N1.numVerts + n + 2 then
    if a ⟨2, by simp [muxDeg, h0, h1]⟩ = (a ⟨0, by simp [muxDeg, h0, h1]⟩ && a ⟨1, by simp [muxDeg, h0, h1]⟩) then 1 else 0
  else
    if a ⟨2, by simp [muxDeg, h0, h1]⟩ = (a ⟨0, by simp [muxDeg, h0, h1]⟩ || a ⟨1, by simp [muxDeg, h0, h1]⟩) then 1 else 0

private lemma muxWire_card_V0 {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (e : Fin (N0.numIntEdges + N1.numIntEdges + 2 * n + 6))
    (t : Fin N0.numIntEdges ⊕ Fin (n + 1))
    (ht : ∀ (v : Fin N0.numVerts) (p : Fin (N0.deg v)),
      muxWire N0 N1 ⟨v.1, by omega⟩ (p.cast (by simp [muxDeg, v.2])) = Sum.inl e → N0.wire v p = t) :
    ((Finset.univ.filter fun vp : Σ v : Fin (N0.numVerts + N1.numVerts + n + 4), Fin (muxDeg N0 N1 v) =>
        muxWire N0 N1 vp.1 vp.2 = Sum.inl e).filter fun vp => vp.1.1 < N0.numVerts).card ≤
    (Finset.univ.filter fun vp : Σ v : Fin N0.numVerts, Fin (N0.deg v) => N0.wire vp.1 vp.2 = t).card := by
  let S := (Finset.univ.filter fun vp : Σ v : Fin (N0.numVerts + N1.numVerts + n + 4), Fin (muxDeg N0 N1 v) =>
      muxWire N0 N1 vp.1 vp.2 = Sum.inl e).filter fun vp => vp.1.1 < N0.numVerts
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hempty | ⟨⟨v₀, p₀⟩, h₀⟩
  · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · have hv₀ : v₀.1 < N0.numVerts := (Finset.mem_filter.mp h₀).2
    let defVal : Σ v : Fin N0.numVerts, Fin (N0.deg v) := ⟨⟨v₀.1, hv₀⟩, p₀.cast (by simp [muxDeg, hv₀])⟩
    refine Finset.card_le_card_of_injOn
      (fun vp => if hv : vp.1.1 < N0.numVerts then ⟨⟨vp.1.1, hv⟩, vp.2.cast (by simp [muxDeg, hv])⟩ else defVal) ?_ ?_
    · intro ⟨v, p⟩ hvp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dif_pos hvp.2]
      refine ht ⟨v.1, hvp.2⟩ (p.cast (by simp [muxDeg, hvp.2])) ?_
      have hcast : ∀ (v' : Fin (N0.numVerts + N1.numVerts + n + 4)) (heqv : v' = v) (p' : Fin (muxDeg N0 N1 v')),
          p'.1 = p.1 → muxWire N0 N1 v' p' = Sum.inl e := by
        intro v' heqv p' hp'; subst heqv; rw [show p' = p from Fin.ext hp']; exact hvp.1
      exact hcast _ (Fin.ext rfl) _ rfl
    · intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ hEq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      dsimp only at hEq; rw [dif_pos h₁.2, dif_pos h₂.2] at hEq
      simp only [Sigma.mk.inj_iff, Fin.mk.injEq] at hEq
      have hveq : v₁ = v₂ := Fin.ext hEq.1; subst hveq
      have hpeq : p₁ = p₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq hEq.2))
      subst hpeq; rfl

private lemma muxWire_card_V1 {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (e : Fin (N0.numIntEdges + N1.numIntEdges + 2 * n + 6))
    (t : Fin N1.numIntEdges ⊕ Fin (n + 1))
    (ht : ∀ (v : Fin N1.numVerts) (p : Fin (N1.deg v)),
      muxWire N0 N1 ⟨N0.numVerts + v.1, by omega⟩
        (p.cast (by simp [muxDeg, show ¬N0.numVerts + v.1 < N0.numVerts by omega,
          show N0.numVerts + v.1 < N0.numVerts + N1.numVerts by omega])) = Sum.inl e → N1.wire v p = t) :
    ((Finset.univ.filter fun vp : Σ v : Fin (N0.numVerts + N1.numVerts + n + 4), Fin (muxDeg N0 N1 v) =>
        muxWire N0 N1 vp.1 vp.2 = Sum.inl e).filter fun vp =>
        ¬vp.1.1 < N0.numVerts ∧ vp.1.1 < N0.numVerts + N1.numVerts).card ≤
    (Finset.univ.filter fun vp : Σ v : Fin N1.numVerts, Fin (N1.deg v) => N1.wire vp.1 vp.2 = t).card := by
  let S := (Finset.univ.filter fun vp : Σ v : Fin (N0.numVerts + N1.numVerts + n + 4), Fin (muxDeg N0 N1 v) =>
      muxWire N0 N1 vp.1 vp.2 = Sum.inl e).filter fun vp =>
      ¬vp.1.1 < N0.numVerts ∧ vp.1.1 < N0.numVerts + N1.numVerts
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hempty | ⟨⟨v₀, p₀⟩, h₀⟩
  · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · have hv₀ : ¬v₀.1 < N0.numVerts ∧ v₀.1 < N0.numVerts + N1.numVerts := (Finset.mem_filter.mp h₀).2
    let defVal : Σ v : Fin N1.numVerts, Fin (N1.deg v) :=
      ⟨⟨v₀.1 - N0.numVerts, by omega⟩, p₀.cast (by simp [muxDeg, hv₀.1, hv₀.2])⟩
    refine Finset.card_le_card_of_injOn
      (fun vp => if hv : ¬vp.1.1 < N0.numVerts ∧ vp.1.1 < N0.numVerts + N1.numVerts then
          ⟨⟨vp.1.1 - N0.numVerts, by omega⟩, vp.2.cast (by simp [muxDeg, hv.1, hv.2])⟩
        else defVal) ?_ ?_
    · intro ⟨v, p⟩ hvp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv1 : ¬v.1 < N0.numVerts := hvp.2.1
      have hv2 : v.1 < N0.numVerts + N1.numVerts := hvp.2.2
      rw [dif_pos ⟨hv1, hv2⟩]
      have hv_eq : (⟨N0.numVerts + (v.1 - N0.numVerts), by omega⟩ : Fin (N0.numVerts + N1.numVerts + n + 4)) = v :=
        Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hv1))
      refine ht ⟨v.1 - N0.numVerts, by omega⟩ (p.cast (by simp [muxDeg, hv1, hv2])) ?_
      have hcast : ∀ (v' : Fin (N0.numVerts + N1.numVerts + n + 4)) (heqv : v' = v) (p' : Fin (muxDeg N0 N1 v')),
          p'.1 = p.1 → muxWire N0 N1 v' p' = Sum.inl e := by
        intro v' heqv p' hp'; subst heqv; rw [show p' = p from Fin.ext hp']; exact hvp.1
      exact hcast _ hv_eq _ rfl
    · intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ hEq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      dsimp only at hEq; rw [dif_pos h₁.2, dif_pos h₂.2] at hEq
      simp only [Sigma.mk.inj_iff, Fin.mk.injEq] at hEq
      have h1a := h₁.2.1; have h2a := h₂.2.1
      have hveq : v₁ = v₂ := Fin.ext (by omega); subst hveq
      have hpeq : p₁ = p₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq hEq.2))
      subst hpeq; rfl

private lemma muxWire_v0_range {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (v : Fin (N0.numVerts + N1.numVerts + n + 4)) (p : Fin (muxDeg N0 N1 v))
    (e : Fin (N0.numIntEdges + N1.numIntEdges + 2 * n + 6))
    (hv : v.1 < N0.numVerts) (hw : muxWire N0 N1 v p = Sum.inl e) :
    e.1 < N0.numIntEdges ∨
    (N0.numIntEdges + N1.numIntEdges ≤ e.1 ∧ e.1 < N0.numIntEdges + N1.numIntEdges + n) ∨
    e.1 = N0.numIntEdges + N1.numIntEdges + 2 * n := by
  dsimp only [muxWire] at hw; rw [dif_pos hv] at hw
  cases hN : N0.wire ⟨v.1, hv⟩ (p.cast (by simp [muxDeg, hv])) with
  | inl ie =>
    rw [hN] at hw; dsimp only at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; left; omega
  | inr eb =>
    rw [hN] at hw; dsimp only at hw; by_cases heb : eb.1 < n
    · rw [if_pos heb] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; right; left; omega
    · rw [if_neg heb] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; right; right; omega

private lemma muxWire_v1_range {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (v : Fin (N0.numVerts + N1.numVerts + n + 4)) (p : Fin (muxDeg N0 N1 v))
    (e : Fin (N0.numIntEdges + N1.numIntEdges + 2 * n + 6))
    (hv0 : ¬v.1 < N0.numVerts) (hv1 : v.1 < N0.numVerts + N1.numVerts) (hw : muxWire N0 N1 v p = Sum.inl e) :
    (N0.numIntEdges ≤ e.1 ∧ e.1 < N0.numIntEdges + N1.numIntEdges) ∨
    (N0.numIntEdges + N1.numIntEdges + n ≤ e.1 ∧ e.1 < N0.numIntEdges + N1.numIntEdges + 2 * n) ∨
    e.1 = N0.numIntEdges + N1.numIntEdges + 2 * n + 1 := by
  dsimp only [muxWire] at hw; rw [dif_neg hv0, dif_pos hv1] at hw
  cases hN : N1.wire ⟨v.1 - N0.numVerts, by omega⟩ (p.cast (by simp [muxDeg, hv0, hv1])) with
  | inl ie =>
    rw [hN] at hw; dsimp only at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; left; omega
  | inr eb =>
    rw [hN] at hw; dsimp only at hw; by_cases heb : eb.1 < n
    · rw [if_pos heb] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; right; left; omega
    · rw [if_neg heb] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; right; right; omega

private lemma muxWire_new_class {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (v : Fin (N0.numVerts + N1.numVerts + n + 4)) (p : Fin (muxDeg N0 N1 v))
    (e : Fin (N0.numIntEdges + N1.numIntEdges + 2 * n + 6))
    (hnv : ¬v.1 < N0.numVerts + N1.numVerts) (hw : muxWire N0 N1 v p = Sum.inl e) :
    let V0 := N0.numVerts; let V1 := N1.numVerts; let eBase := N0.numIntEdges + N1.numIntEdges
    (eBase ≤ e.1 ∧ e.1 < eBase + n ∧ v.1 = V0 + V1 + (e.1 - eBase) ∧ p.1 = 1) ∨
    (eBase + n ≤ e.1 ∧ e.1 < eBase + 2 * n ∧ v.1 = V0 + V1 + (e.1 - (eBase + n)) ∧ p.1 = 2) ∨
    (e.1 = eBase + 2 * n ∧ v.1 = V0 + V1 + n + 1 ∧ p.1 = 1) ∨
    (e.1 = eBase + 2 * n + 1 ∧ v.1 = V0 + V1 + n + 2 ∧ p.1 = 1) ∨
    (e.1 = eBase + 2 * n + 2 ∧ ((v.1 = V0 + V1 + n ∧ p.1 = 1) ∨ (v.1 = V0 + V1 + n + 1 ∧ p.1 = 0))) ∨
    (e.1 = eBase + 2 * n + 3 ∧ ((v.1 = V0 + V1 + n ∧ p.1 = 2) ∨ (v.1 = V0 + V1 + n + 2 ∧ p.1 = 0))) ∨
    (e.1 = eBase + 2 * n + 4 ∧ ((v.1 = V0 + V1 + n + 1 ∧ p.1 = 2) ∨ (v.1 = V0 + V1 + n + 3 ∧ p.1 = 0))) ∨
    (e.1 = eBase + 2 * n + 5 ∧ ((v.1 = V0 + V1 + n + 2 ∧ p.1 = 2) ∨ (v.1 = V0 + V1 + n + 3 ∧ p.1 = 1))) := by
  have hd : muxDeg N0 N1 v = 3 := by simp [muxDeg, show ¬v.1 < N0.numVerts by omega, hnv]
  have hp3 : p.1 < 3 := hd ▸ p.2
  dsimp only [muxWire] at hw
  rw [dif_neg (by omega), dif_neg hnv] at hw
  by_cases hc1 : v.1 < N0.numVerts + N1.numVerts + n
  · rw [dif_pos hc1] at hw
    by_cases hp0 : p.1 = 0
    · rw [if_pos hp0] at hw; cases hw
    · rw [if_neg hp0] at hw
      by_cases hp1 : p.1 = 1
      · rw [if_pos hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; left; omega
      · rw [if_neg hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; right; left; omega
  · rw [dif_neg hc1] at hw
    by_cases hc2 : v.1 = N0.numVerts + N1.numVerts + n
    · rw [if_pos hc2] at hw
      by_cases hp0 : p.1 = 0
      · rw [if_pos hp0] at hw; cases hw
      · rw [if_neg hp0] at hw
        by_cases hp1 : p.1 = 1
        · rw [if_pos hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
          right; right; right; right; left; exact ⟨by omega, Or.inl ⟨hc2, hp1⟩⟩
        · rw [if_neg hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
          right; right; right; right; right; left; exact ⟨by omega, Or.inl ⟨hc2, by omega⟩⟩
    · rw [if_neg hc2] at hw
      by_cases hc3 : v.1 = N0.numVerts + N1.numVerts + n + 1
      · rw [if_pos hc3] at hw
        by_cases hp0 : p.1 = 0
        · rw [if_pos hp0] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
          right; right; right; right; left; exact ⟨by omega, Or.inr ⟨hc3, hp0⟩⟩
        · rw [if_neg hp0] at hw
          by_cases hp1 : p.1 = 1
          · rw [if_pos hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
            right; right; left; omega
          · rw [if_neg hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
            right; right; right; right; right; right; left; exact ⟨by omega, Or.inl ⟨hc3, by omega⟩⟩
      · rw [if_neg hc3] at hw
        by_cases hc4 : v.1 = N0.numVerts + N1.numVerts + n + 2
        · rw [if_pos hc4] at hw
          by_cases hp0 : p.1 = 0
          · rw [if_pos hp0] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
            right; right; right; right; right; left; exact ⟨by omega, Or.inr ⟨hc4, hp0⟩⟩
          · rw [if_neg hp0] at hw
            by_cases hp1 : p.1 = 1
            · rw [if_pos hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
              right; right; right; left; omega
            · rw [if_neg hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
              right; right; right; right; right; right; right; exact ⟨by omega, Or.inl ⟨hc4, by omega⟩⟩
        · rw [if_neg hc4] at hw
          have hc5 : v.1 = N0.numVerts + N1.numVerts + n + 3 := by omega
          by_cases hp0 : p.1 = 0
          · rw [if_pos hp0] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
            right; right; right; right; right; right; left; exact ⟨by omega, Or.inr ⟨hc5, hp0⟩⟩
          · rw [if_neg hp0] at hw
            by_cases hp1 : p.1 = 1
            · rw [if_pos hp1] at hw; have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this
              right; right; right; right; right; right; right; exact ⟨by omega, Or.inr ⟨hc5, hp1⟩⟩
            · rw [if_neg hp1] at hw; cases hw

private lemma muxWire_int_deg_le_two {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (e : Fin (N0.numIntEdges + N1.numIntEdges + 2 * n + 6)) :
    (Finset.univ.filter fun vp : Σ v : Fin (N0.numVerts + N1.numVerts + n + 4), Fin (muxDeg N0 N1 v) =>
      muxWire N0 N1 vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
  let V0 := N0.numVerts; let V1 := N1.numVerts
  let E0 := N0.numIntEdges; let eBase := E0 + N1.numIntEdges
  let S := Finset.univ.filter fun vp : Σ v : Fin (V0 + V1 + n + 4), Fin (muxDeg N0 N1 v) =>
    muxWire N0 N1 vp.1 vp.2 = Sum.inl e
  have hsplit : S.card = (S.filter fun vp => vp.1.1 < V0).card +
      (S.filter fun vp => ¬vp.1.1 < V0 ∧ vp.1.1 < V0 + V1).card +
      (S.filter fun vp => ¬vp.1.1 < V0 + V1).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun vp => vp.1.1 < V0 + V1)
    have h2 := Finset.card_filter_add_card_filter_not (s := S.filter fun vp => vp.1.1 < V0 + V1)
      (p := fun vp => vp.1.1 < V0)
    have h2a : ((S.filter fun vp => vp.1.1 < V0 + V1).filter fun vp => vp.1.1 < V0) =
        (S.filter fun vp => vp.1.1 < V0) := by
      ext vp; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, _⟩, h⟩; exact ⟨hm, h⟩
      · rintro ⟨hm, h⟩; exact ⟨⟨hm, by omega⟩, h⟩
    have h2b : ((S.filter fun vp => vp.1.1 < V0 + V1).filter fun vp => ¬vp.1.1 < V0) =
        (S.filter fun vp => ¬vp.1.1 < V0 ∧ vp.1.1 < V0 + V1) := by
      ext vp; simp only [Finset.mem_filter]; tauto
    rw [h2a, h2b] at h2; omega
  rw [hsplit]
  have hNew_ge : ∀ vp ∈ S.filter (fun vp => ¬vp.1.1 < V0 + V1), eBase ≤ e.1 := fun vp hvp => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvp
    have h := muxWire_new_class N0 N1 vp.1 vp.2 e hvp.2 hvp.1; rcases h with h|h|h|h|h|h|h|h <;> omega
  by_cases he0 : e.1 < E0
  · have c1 : (S.filter fun vp => ¬vp.1.1 < V0 ∧ vp.1.1 < V0 + V1).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
        have := muxWire_v1_range N0 N1 vp.1 vp.2 e h.2.1 h.2.2 h.1; omega)
    have c2 : (S.filter fun vp => ¬vp.1.1 < V0 + V1).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by have := hNew_ge vp h; omega)
    rw [c1, c2, add_zero, add_zero]
    refine le_trans (muxWire_card_V0 N0 N1 e (Sum.inl ⟨e.1, he0⟩) fun v p hw => ?_) (N0.int_deg_le_two ⟨e.1, he0⟩)
    dsimp only [muxWire] at hw; rw [dif_pos v.2] at hw
    have hcast : ∀ (m : ℕ) (h1 : N0.deg v = m) (h2 : m = N0.deg ⟨v.1, v.2⟩),
        N0.wire ⟨v.1, v.2⟩ ((p.cast h1).cast h2) = N0.wire v p := by
      rintro _ rfl _; exact congrArg (N0.wire v) (by ext; rfl)
    rw [hcast] at hw
    cases hN : N0.wire v p <;> rw [hN] at hw <;> dsimp only at hw
    · have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; exact congrArg Sum.inl (Fin.ext this)
    · split_ifs at hw <;> (have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; omega)
  · by_cases he1 : e.1 < eBase
    · have c0 : (S.filter fun vp => vp.1.1 < V0).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
          have := muxWire_v0_range N0 N1 vp.1 vp.2 e h.2 h.1; omega)
      have c2 : (S.filter fun vp => ¬vp.1.1 < V0 + V1).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by have := hNew_ge vp h; omega)
      rw [c0, c2, zero_add, add_zero]
      refine le_trans (muxWire_card_V1 N0 N1 e (Sum.inl ⟨e.1 - E0, by omega⟩) fun v p hw => ?_) (N1.int_deg_le_two ⟨e.1 - E0, by omega⟩)
      dsimp only [muxWire] at hw; rw [dif_neg (by omega), dif_pos (by omega)] at hw
      have hcast : ∀ (m : ℕ) (h1 : N1.deg v = m) (h2 : m = N1.deg ⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩),
          N1.wire ⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ ((p.cast h1).cast h2) = N1.wire v p := by
        intro m h1 h2
        have hv : (⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ : Fin N1.numVerts) = v :=
          Fin.ext (Nat.add_sub_cancel_left N0.numVerts v.1)
        generalize (⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ : Fin N1.numVerts) = v' at hv h2 ⊢
        subst hv; subst h1; exact congrArg (N1.wire v') (by ext; rfl)
      rw [hcast] at hw
      cases hN : N1.wire v p <;> rw [hN] at hw <;> dsimp only at hw
      · have := congrArg Fin.val (Sum.inl.inj hw)
        exact congrArg Sum.inl (Fin.ext (by dsimp only [E0] at this ⊢; omega))
      · split_ifs at hw <;> (have := congrArg Fin.val (Sum.inl.inj hw); dsimp only [eBase, E0] at this ⊢; omega)
    · by_cases he2 : e.1 < eBase + n
      · have c1 : (S.filter fun vp => ¬vp.1.1 < V0 ∧ vp.1.1 < V0 + V1).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
            have := muxWire_v1_range N0 N1 vp.1 vp.2 e h.2.1 h.2.2 h.1; omega)
        have c0 : (S.filter fun vp => vp.1.1 < V0).card ≤ 1 := by
          refine le_trans (muxWire_card_V0 N0 N1 e (Sum.inr ⟨e.1 - eBase, by omega⟩) fun v p hw => ?_)
            (N0.ext_deg_le_one ⟨e.1 - eBase, by omega⟩)
          dsimp only [muxWire] at hw; rw [dif_pos v.2] at hw
          have hcast : ∀ (m : ℕ) (h1 : N0.deg v = m) (h2 : m = N0.deg ⟨v.1, v.2⟩),
              N0.wire ⟨v.1, v.2⟩ ((p.cast h1).cast h2) = N0.wire v p := by
            rintro _ rfl _; exact congrArg (N0.wire v) (by ext; rfl)
          rw [hcast] at hw
          cases hN : N0.wire v p <;> rw [hN] at hw <;> dsimp only at hw
          · have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; omega
          · split_ifs at hw <;> (have := congrArg Fin.val (Sum.inl.inj hw); dsimp only [eBase, E0] at this ⊢)
            · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
            · omega
        have c2 : (S.filter fun vp => ¬vp.1.1 < V0 + V1).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ => ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have g₁ := muxWire_new_class N0 N1 v₁ p₁ e h₁.2 h₁.1
          have g₂ := muxWire_new_class N0 N1 v₂ p₂ e h₂.2 h₂.1
          have h1' : v₁.1 = V0 + V1 + (e.1 - eBase) ∧ p₁.1 = 1 := by rcases g₁ with g|g|g|g|g|g|g|g <;> omega
          have h2' : v₂.1 = V0 + V1 + (e.1 - eBase) ∧ p₂.1 = 1 := by rcases g₂ with g|g|g|g|g|g|g|g <;> omega
          have hveq : v₁ = v₂ := Fin.ext (by omega); subst hveq
          have hpeq : p₁ = p₂ := Fin.ext (by omega); subst hpeq; rfl
        omega
      · by_cases he3 : e.1 < eBase + 2 * n
        · have c0 : (S.filter fun vp => vp.1.1 < V0).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
              have := muxWire_v0_range N0 N1 vp.1 vp.2 e h.2 h.1; omega)
          have c1 : (S.filter fun vp => ¬vp.1.1 < V0 ∧ vp.1.1 < V0 + V1).card ≤ 1 := by
            refine le_trans (muxWire_card_V1 N0 N1 e (Sum.inr ⟨e.1 - (eBase + n), by omega⟩) fun v p hw => ?_)
              (N1.ext_deg_le_one ⟨e.1 - (eBase + n), by omega⟩)
            dsimp only [muxWire] at hw; rw [dif_neg (by omega), dif_pos (by omega)] at hw
            have hcast : ∀ (m : ℕ) (h1 : N1.deg v = m) (h2 : m = N1.deg ⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩),
                N1.wire ⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ ((p.cast h1).cast h2) = N1.wire v p := by
              intro m h1 h2
              have hv : (⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ : Fin N1.numVerts) = v :=
                Fin.ext (Nat.add_sub_cancel_left N0.numVerts v.1)
              generalize (⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ : Fin N1.numVerts) = v' at hv h2 ⊢
              subst hv; subst h1; exact congrArg (N1.wire v') (by ext; rfl)
            rw [hcast] at hw
            cases hN : N1.wire v p <;> rw [hN] at hw <;> dsimp only at hw
            · have := congrArg Fin.val (Sum.inl.inj hw); dsimp only [eBase, E0] at this ⊢; omega
            · split_ifs at hw <;> (have := congrArg Fin.val (Sum.inl.inj hw); dsimp only [eBase, E0] at this ⊢)
              · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
              · omega
          have c2 : (S.filter fun vp => ¬vp.1.1 < V0 + V1).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            have g₁ := muxWire_new_class N0 N1 v₁ p₁ e h₁.2 h₁.1
            have g₂ := muxWire_new_class N0 N1 v₂ p₂ e h₂.2 h₂.1
            have h1' : v₁.1 = V0 + V1 + (e.1 - (eBase + n)) ∧ p₁.1 = 2 := by rcases g₁ with g|g|g|g|g|g|g|g <;> omega
            have h2' : v₂.1 = V0 + V1 + (e.1 - (eBase + n)) ∧ p₂.1 = 2 := by rcases g₂ with g|g|g|g|g|g|g|g <;> omega
            have hveq : v₁ = v₂ := Fin.ext (by omega); subst hveq
            have hpeq : p₁ = p₂ := Fin.ext (by omega); subst hpeq; rfl
          omega
        · by_cases he4 : e.1 = eBase + 2 * n
          · have c1 : (S.filter fun vp => ¬vp.1.1 < V0 ∧ vp.1.1 < V0 + V1).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
                have := muxWire_v1_range N0 N1 vp.1 vp.2 e h.2.1 h.2.2 h.1; omega)
            have c0 : (S.filter fun vp => vp.1.1 < V0).card ≤ 1 := by
              refine le_trans (muxWire_card_V0 N0 N1 e (Sum.inr (Fin.last n)) fun v p hw => ?_) (N0.ext_deg_le_one (Fin.last n))
              dsimp only [muxWire] at hw; rw [dif_pos v.2] at hw
              have hcast : ∀ (m : ℕ) (h1 : N0.deg v = m) (h2 : m = N0.deg ⟨v.1, v.2⟩),
                  N0.wire ⟨v.1, v.2⟩ ((p.cast h1).cast h2) = N0.wire v p := by
                rintro _ rfl _; exact congrArg (N0.wire v) (by ext; rfl)
              rw [hcast] at hw
              cases hN : N0.wire v p <;> rw [hN] at hw <;> dsimp only at hw
              · have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; omega
              · split_ifs at hw with heb <;> (have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this)
                · omega
                · exact congrArg Sum.inr (Fin.ext (by have := ‹Fin (n + 1)›.2; simp only [Fin.val_last]; omega))
            have c2 : (S.filter fun vp => ¬vp.1.1 < V0 + V1).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ => ?_
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
              have g₁ := muxWire_new_class N0 N1 v₁ p₁ e h₁.2 h₁.1
              have g₂ := muxWire_new_class N0 N1 v₂ p₂ e h₂.2 h₂.1
              have h1' : v₁.1 = V0 + V1 + n + 1 ∧ p₁.1 = 1 := by rcases g₁ with g|g|g|g|g|g|g|g <;> omega
              have h2' : v₂.1 = V0 + V1 + n + 1 ∧ p₂.1 = 1 := by rcases g₂ with g|g|g|g|g|g|g|g <;> omega
              have hveq : v₁ = v₂ := Fin.ext (by omega); subst hveq
              have hpeq : p₁ = p₂ := Fin.ext (by omega); subst hpeq; rfl
            omega
          · by_cases he5 : e.1 = eBase + 2 * n + 1
            · have c0 : (S.filter fun vp => vp.1.1 < V0).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
                  have := muxWire_v0_range N0 N1 vp.1 vp.2 e h.2 h.1; omega)
              have c1 : (S.filter fun vp => ¬vp.1.1 < V0 ∧ vp.1.1 < V0 + V1).card ≤ 1 := by
                refine le_trans (muxWire_card_V1 N0 N1 e (Sum.inr (Fin.last n)) fun v p hw => ?_) (N1.ext_deg_le_one (Fin.last n))
                dsimp only [muxWire] at hw; rw [dif_neg (by omega), dif_pos (by omega)] at hw
                have hcast : ∀ (m : ℕ) (h1 : N1.deg v = m) (h2 : m = N1.deg ⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩),
                    N1.wire ⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ ((p.cast h1).cast h2) = N1.wire v p := by
                  intro m h1 h2
                  have hv : (⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ : Fin N1.numVerts) = v :=
                    Fin.ext (Nat.add_sub_cancel_left N0.numVerts v.1)
                  generalize (⟨N0.numVerts + v.1 - N0.numVerts, by omega⟩ : Fin N1.numVerts) = v' at hv h2 ⊢
                  subst hv; subst h1; exact congrArg (N1.wire v') (by ext; rfl)
                rw [hcast] at hw
                cases hN : N1.wire v p <;> rw [hN] at hw <;> dsimp only at hw
                · have := congrArg Fin.val (Sum.inl.inj hw); dsimp at this; omega
                · split_ifs at hw with heb <;> (have := congrArg Fin.val (Sum.inl.inj hw); dsimp only [eBase, E0] at *)
                  · omega
                  · exact congrArg Sum.inr (Fin.ext (by have := ‹Fin (n + 1)›.2; simp only [Fin.val_last]; omega))
              have c2 : (S.filter fun vp => ¬vp.1.1 < V0 + V1).card ≤ 1 := by
                refine Finset.card_le_one.mpr fun ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ => ?_
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
                have g₁ := muxWire_new_class N0 N1 v₁ p₁ e h₁.2 h₁.1
                have g₂ := muxWire_new_class N0 N1 v₂ p₂ e h₂.2 h₂.1
                have h1' : v₁.1 = V0 + V1 + n + 2 ∧ p₁.1 = 1 := by rcases g₁ with g|g|g|g|g|g|g|g <;> omega
                have h2' : v₂.1 = V0 + V1 + n + 2 ∧ p₂.1 = 1 := by rcases g₂ with g|g|g|g|g|g|g|g <;> omega
                have hveq : v₁ = v₂ := Fin.ext (by omega); subst hveq
                have hpeq : p₁ = p₂ := Fin.ext (by omega); subst hpeq; rfl
              omega
            · have c0 : (S.filter fun vp => vp.1.1 < V0).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
                  have := muxWire_v0_range N0 N1 vp.1 vp.2 e h.2 h.1; omega)
              have c1 : (S.filter fun vp => ¬vp.1.1 < V0 ∧ vp.1.1 < V0 + V1).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun vp h => by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
                  have := muxWire_v1_range N0 N1 vp.1 vp.2 e h.2.1 h.2.2 h.1; omega)
              rw [c0, c1, zero_add, zero_add]
              refine le_trans (Finset.card_le_card_of_injOn
                (fun vp => decide (vp.1.1 = V0 + V1 + n ∨ vp.1.1 = V0 + V1 + n + 3))
                (fun _ _ => Finset.mem_univ _) ?_) (by decide : (Finset.univ : Finset Bool).card ≤ 2)
              intro ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ hdec
              simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
              simp only [decide_eq_decide] at hdec
              have g₁ := muxWire_new_class N0 N1 v₁ p₁ e h₁.2 h₁.1
              have g₂ := muxWire_new_class N0 N1 v₂ p₂ e h₂.2 h₂.1
              have hpair : v₁.1 = v₂.1 ∧ p₁.1 = p₂.1 := by
                rcases g₁ with g₁|g₁|g₁|g₁|g₁|g₁|g₁|g₁ <;>
                rcases g₂ with g₂|g₂|g₂|g₂|g₂|g₂|g₂|g₂ <;>
                omega
              have hveq : v₁ = v₂ := Fin.ext hpair.1; subst hveq
              have hpeq : p₁ = p₂ := Fin.ext hpair.2; subst hpeq; rfl

private lemma muxWire_ext_deg_le_one {k : Type} [Field k] {n : ℕ} (N0 N1 : TensorNet k (n + 1))
    (b : Fin (n + 2)) :
    (Finset.univ.filter fun vp : Σ v : Fin (N0.numVerts + N1.numVerts + n + 4), Fin (muxDeg N0 N1 v) =>
      muxWire N0 N1 vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun ⟨v₁, p₁⟩ h₁ ⟨v₂, p₂⟩ h₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  have g : ∀ (v : Fin (N0.numVerts + N1.numVerts + n + 4)) (p : Fin (muxDeg N0 N1 v)), muxWire N0 N1 v p = Sum.inr b →
      (b.1 = 0 ∧ v.1 = N0.numVerts + N1.numVerts + n ∧ p.1 = 0) ∨
      (1 ≤ b.1 ∧ b.1 ≤ n ∧ v.1 = N0.numVerts + N1.numVerts + (b.1 - 1) ∧ p.1 = 0) ∨
      (b.1 = n + 1 ∧ v.1 = N0.numVerts + N1.numVerts + n + 3 ∧ p.1 = 2) := by
    intro v p hw
    dsimp only [muxWire] at hw
    by_cases h0 : v.1 < N0.numVerts
    · rw [dif_pos h0] at hw
      cases hN : N0.wire ⟨v.1, h0⟩ _ with
      | inl ie => rw [hN] at hw; dsimp only at hw; exact absurd (congrArg Sum.isLeft hw) (by simp)
      | inr eb => rw [hN] at hw; dsimp only at hw; split_ifs at hw
    · by_cases h1 : v.1 < N0.numVerts + N1.numVerts
      · rw [dif_neg h0, dif_pos h1] at hw
        cases hN : N1.wire ⟨v.1 - N0.numVerts, by omega⟩ _ with
        | inl ie => rw [hN] at hw; dsimp only at hw; exact absurd (congrArg Sum.isLeft hw) (by simp)
        | inr eb => rw [hN] at hw; dsimp only at hw; split_ifs at hw
      · have hd : muxDeg N0 N1 v = 3 := by simp [muxDeg, h0, h1]
        have hp3 : p.1 < 3 := hd ▸ p.2
        rw [dif_neg h0, dif_neg h1] at hw
        split_ifs at hw <;> first
          | exact absurd (congrArg Sum.isLeft hw) (by decide)
          | (have := congrArg Fin.val (Sum.inr.inj hw); dsimp at this;
             first | (right; left; omega) | (left; omega) | (right; right; omega))
  have g₁ := g v₁ p₁ h₁; have g₂ := g v₂ p₂ h₂
  have hveq : v₁ = v₂ := Fin.ext (by omega); subst hveq
  have hpeq : p₁ = p₂ := Fin.ext (by omega); subst hpeq; rfl

private lemma mux_trivalent_step {k : Type} [Field k] {n : ℕ}
    (f₀ f₁ : (Fin n → Bool) → Bool)
    (N0 N1 : TensorNet k (n + 1))
    (hN0_triv : N0.isTrivalent) (hN1_triv : N1.isTrivalent)
    (hN0_eval : N0.eval = fun y => if y (Fin.last n) = f₀ (fun i => y i.castSucc) then 1 else 0)
    (hN1_eval : N1.eval = fun y => if y (Fin.last n) = f₁ (fun i => y i.castSucc) then 1 else 0) :
    ∃ N : TensorNet k (n + 2),
      N.isTrivalent ∧
      N.eval = fun y =>
        if y (Fin.last (n + 1)) =
          (if y 0 then f₁ (fun i => y ⟨i.1 + 1, by omega⟩) else f₀ (fun i => y ⟨i.1 + 1, by omega⟩))
        then (1 : k) else 0 := by
  let V0 := N0.numVerts; let V1 := N1.numVerts
  let E0 := N0.numIntEdges; let E1 := N1.numIntEdges; let eBase := E0 + E1
  let nV := V0 + V1 + n + 4; let nE := eBase + 2 * n + 6
  let N : TensorNet k (n + 2) := {
    numVerts := nV
    numIntEdges := nE
    deg := muxDeg N0 N1
    wire := muxWire N0 N1
    int_deg_le_two := muxWire_int_deg_le_two N0 N1
    ext_deg_le_one := muxWire_ext_deg_le_one N0 N1
    table := muxTab N0 N1
  }
  refine ⟨N, fun v => by
    dsimp only [N, muxDeg]; split_ifs with h0 h1
    · exact hN0_triv ⟨v.1, h0⟩
    · exact hN1_triv ⟨v.1 - V0, by omega⟩
    · exact le_rfl, ?_⟩
  funext y
  simp only [TensorNet.eval, N]
  let eSplit : (Fin nE → Bool) ≃ ((Fin E0 → Bool) × (Fin E1 → Bool)) × (Fin (2 * n + 6) → Bool) :=
    { toFun := fun a =>
        ((fun i => a ⟨i.1, by omega⟩, fun i => a ⟨E0 + i.1, by omega⟩),
         fun i => a ⟨eBase + i.1, by omega⟩)
      invFun := fun ⟨⟨a0, a1⟩, r⟩ i =>
        if h0 : i.1 < E0 then a0 ⟨i.1, h0⟩
        else if h1 : i.1 < eBase then a1 ⟨i.1 - E0, by omega⟩
        else r ⟨i.1 - eBase, by omega⟩
      left_inv := fun a => by
        ext i; dsimp; split_ifs with h0 h1
        · rfl
        · congr 1; exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h0))
        · congr 1; exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt h1))
      right_inv := fun ⟨⟨a0, a1⟩, r⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · ext i; simp [i.2]
        · ext i; simp [show ¬(E0 + i.1 < E0) by omega, show E0 + i.1 < eBase by omega]
        · ext i; simp [show ¬(eBase + i.1 < E0) by omega, show ¬(eBase + i.1 < eBase) by omega] }
  have hprod_split : ∀ (r : Fin (2 * n + 6) → Bool) (a0 : Fin E0 → Bool) (a1 : Fin E1 → Bool),
      (∏ v : Fin nV, muxTab N0 N1 v fun p => Sum.elim (eSplit.symm ((a0, a1), r)) y (muxWire N0 N1 v p)) =
      (∏ v : Fin V0, N0.table v fun p => Sum.elim a0
        (fun eb : Fin (n + 1) => if eb.1 < n then r ⟨eb.1, by omega⟩ else r ⟨2 * n, by omega⟩)
        (N0.wire v p)) *
      (∏ v : Fin V1, N1.table v fun p => Sum.elim a1
        (fun eb : Fin (n + 1) => if eb.1 < n then r ⟨n + eb.1, by omega⟩ else r ⟨2 * n + 1, by omega⟩)
        (N1.wire v p)) *
      ((∏ i : Fin n,
          if y ⟨i.1 + 1, by omega⟩ = r ⟨i.1, by omega⟩ ∧
             r ⟨i.1, by omega⟩ = r ⟨n + i.1, by omega⟩ then (1 : k) else 0) *
       (if y 0 = r ⟨2 * n + 2, by omega⟩ ∧ r ⟨2 * n + 2, by omega⟩ = r ⟨2 * n + 3, by omega⟩ then (1 : k) else 0) *
       (if r ⟨2 * n + 4, by omega⟩ = (!r ⟨2 * n + 2, by omega⟩ && r ⟨2 * n, by omega⟩) then (1 : k) else 0) *
       (if r ⟨2 * n + 5, by omega⟩ = (r ⟨2 * n + 3, by omega⟩ && r ⟨2 * n + 1, by omega⟩) then (1 : k) else 0) *
       (if y (Fin.last (n + 1)) = (r ⟨2 * n + 4, by omega⟩ || r ⟨2 * n + 5, by omega⟩) then (1 : k) else 0)) := by
    intro r a0 a1
    let g := fun v : Fin nV => muxTab N0 N1 v fun p => Sum.elim (eSplit.symm ((a0, a1), r)) y (muxWire N0 N1 v p)
    have hA : ∀ (m₁ m₂ : ℕ) (h : Fin (m₁ + m₂) → k),
        (∏ x : Fin (m₁ + m₂), h x) =
        (∏ x : Fin m₁, h ⟨x.1, by omega⟩) * (∏ x : Fin m₂, h ⟨m₁ + x.1, by omega⟩) := fun m₁ m₂ h => by
      rw [Fin.prod_univ_add]; rfl
    have hsplit1 : (∏ v : Fin nV, g v) =
        (∏ v : Fin V0, g ⟨v.1, by omega⟩) *
        (∏ v : Fin V1, g ⟨V0 + v.1, by omega⟩) *
        (∏ i : Fin n, g ⟨V0 + V1 + i.1, by omega⟩) *
        (g ⟨V0 + V1 + n, by omega⟩ * g ⟨V0 + V1 + n + 1, by omega⟩ *
         g ⟨V0 + V1 + n + 2, by omega⟩ * g ⟨V0 + V1 + n + 3, by omega⟩) := by
      rw [hA (V0 + V1 + n) 4 g, hA (V0 + V1) n (fun x => g ⟨x.1, by omega⟩),
          hA V0 V1 (fun x => g ⟨x.1, by omega⟩)]
      have h4 : (∏ x : Fin 4, g ⟨V0 + V1 + n + x.1, by omega⟩) =
          g ⟨V0 + V1 + n, by omega⟩ * g ⟨V0 + V1 + n + 1, by omega⟩ *
          g ⟨V0 + V1 + n + 2, by omega⟩ * g ⟨V0 + V1 + n + 3, by omega⟩ := by
        rw [Fin.prod_univ_four]; rfl
      rw [h4]
    rw [hsplit1]
    have hV0_eq : (∏ v : Fin V0, g ⟨v.1, by omega⟩) =
        ∏ v : Fin V0, N0.table v fun p => Sum.elim a0
          (fun eb : Fin (n + 1) => if eb.1 < n then r ⟨eb.1, by omega⟩ else r ⟨2 * n, by omega⟩)
          (N0.wire v p) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [g, muxTab]; rw [dif_pos v.2]; congr 1; funext q
      dsimp only [muxWire]; rw [dif_pos v.2]
      have hcast : ∀ (m : ℕ) (h1 : N0.deg ⟨v.1, v.2⟩ = m) (h2 : m = N0.deg ⟨v.1, v.2⟩),
          N0.wire ⟨v.1, v.2⟩ ((q.cast h1).cast h2) = N0.wire v q := by
        rintro _ rfl _; exact congrArg (N0.wire v) (by ext; rfl)
      rw [hcast]
      cases hw : N0.wire v q with
      | inl ie =>
        simp only [Sum.elim_inl, eSplit, Equiv.coe_fn_symm_mk]
        rw [dif_pos ie.2]
      | inr eb =>
        simp only [Sum.elim_inr]
        by_cases heb : eb.1 < n
        · rw [if_pos heb, if_pos heb]
          simp only [Sum.elim_inl, eSplit, Equiv.coe_fn_symm_mk]
          rw [dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + eb.1 < E0) by omega),
              dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + eb.1 < eBase) by omega)]
          exact congrArg r (Fin.ext (Nat.add_sub_cancel_left eBase eb.1))
        · rw [if_neg heb, if_neg heb]
          simp only [Sum.elim_inl, eSplit, Equiv.coe_fn_symm_mk]
          rw [dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + 2 * n < E0) by omega),
              dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + 2 * n < eBase) by omega)]
          exact congrArg r (Fin.ext (Nat.add_sub_cancel_left eBase (2 * n)))
    have hV1_eq : (∏ v : Fin V1, g ⟨V0 + v.1, by omega⟩) =
        ∏ v : Fin V1, N1.table v fun p => Sum.elim a1
          (fun eb : Fin (n + 1) => if eb.1 < n then r ⟨n + eb.1, by omega⟩ else r ⟨2 * n + 1, by omega⟩)
          (N1.wire v p) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [g, muxTab]; rw [dif_neg (by omega), dif_pos (by omega)]
      have hv_eq : (⟨V0 + v.1 - V0, by omega⟩ : Fin V1) = v := Fin.ext (Nat.add_sub_cancel_left V0 v.1)
      have hstep : ∀ (v' : Fin V1) (hvv : v' = v) (hd : N1.deg v' = muxDeg N0 N1 ⟨V0 + v.1, by omega⟩),
          N1.table v' (fun q => Sum.elim (eSplit.symm ((a0, a1), r)) y
            (muxWire N0 N1 ⟨V0 + v.1, by omega⟩ (q.cast hd))) =
          N1.table v fun p => Sum.elim a1
            (fun eb : Fin (n + 1) => if eb.1 < n then r ⟨n + eb.1, by omega⟩ else r ⟨2 * n + 1, by omega⟩)
            (N1.wire v p) := by
        intro v' hvv hd; subst hvv; congr 1; funext q
        dsimp only [muxWire]; rw [dif_neg (by omega), dif_pos (by omega)]
        have hcast : ∀ (m : ℕ) (h1 : N1.deg v' = m) (h2 : m = N1.deg ⟨N0.numVerts + v'.1 - N0.numVerts, by omega⟩),
            N1.wire ⟨N0.numVerts + v'.1 - N0.numVerts, by omega⟩ ((q.cast h1).cast h2) = N1.wire v' q := by
          intro m h1 h2
          have hv : (⟨N0.numVerts + v'.1 - N0.numVerts, by omega⟩ : Fin N1.numVerts) = v' :=
            Fin.ext (Nat.add_sub_cancel_left N0.numVerts v'.1)
          generalize (⟨N0.numVerts + v'.1 - N0.numVerts, by omega⟩ : Fin N1.numVerts) = v'' at hv h2 ⊢
          subst hv; subst h1; exact congrArg (N1.wire v'') (by ext; rfl)
        rw [hcast]
        cases hw : N1.wire v' q with
        | inl ie =>
          simp only [Sum.elim_inl, eSplit, Equiv.coe_fn_symm_mk]
          rw [dif_neg (show ¬(N0.numIntEdges + ie.1 < E0) by omega),
              dif_pos (show N0.numIntEdges + ie.1 < eBase by omega)]
          exact congrArg a1 (Fin.ext (Nat.add_sub_cancel_left E0 ie.1))
        | inr eb =>
          simp only [Sum.elim_inr]
          by_cases heb : eb.1 < n
          · rw [if_pos heb, if_pos heb]
            simp only [Sum.elim_inl, eSplit, Equiv.coe_fn_symm_mk]
            rw [dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + n + eb.1 < E0) by omega),
                dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + n + eb.1 < eBase) by omega)]
            exact congrArg r (Fin.ext (by dsimp only [eBase, E0]; omega))
          · rw [if_neg heb, if_neg heb]
            simp only [Sum.elim_inl, eSplit, Equiv.coe_fn_symm_mk]
            rw [dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + 2 * n + 1 < E0) by omega),
                dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + 2 * n + 1 < eBase) by omega)]
            exact congrArg r (Fin.ext (by dsimp only [eBase, E0]; omega))
      exact hstep _ hv_eq _
    have heR : ∀ (k : ℕ) (hk : k < 2 * n + 6),
        eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + k, by omega⟩ = r ⟨k, hk⟩ := fun k hk => by
      dsimp only [eSplit, Equiv.coe_fn_symm_mk]
      rw [dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + k < E0) by omega),
          dif_neg (show ¬(N0.numIntEdges + N1.numIntEdges + k < eBase) by omega)]
      exact congrArg r (Fin.ext (Nat.add_sub_cancel_left eBase k))
    have hCopy_eq : (∏ i : Fin n, g ⟨V0 + V1 + i.1, by omega⟩) =
        ∏ i : Fin n,
          if y ⟨i.1 + 1, by omega⟩ = r ⟨i.1, by omega⟩ ∧
             r ⟨i.1, by omega⟩ = r ⟨n + i.1, by omega⟩ then (1 : k) else 0 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := i.2
      dsimp only [g, V0, V1, muxTab, muxWire]
      rw [dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
      simp only [show ¬(N0.numVerts + N1.numVerts + i.1 < N0.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + i.1 < N0.numVerts + N1.numVerts) by omega,
        show N0.numVerts + N1.numVerts + i.1 < N0.numVerts + N1.numVerts + n by omega, ↓reduceDIte, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inr, Sum.elim_inl,
        Nat.add_sub_cancel_left]
      have h1 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + i.1, by omega⟩ = r ⟨i.1, by omega⟩ :=
        heR i.1 (by omega)
      have h2 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + n + i.1, by omega⟩ =
          r ⟨n + i.1, by omega⟩ := by
        convert heR (n + i.1) (by omega) using 2; ext; dsimp; omega
      rw [h1, h2]
    have hG0 : g ⟨V0 + V1 + n, by omega⟩ =
        if y 0 = r ⟨2 * n + 2, by omega⟩ ∧ r ⟨2 * n + 2, by omega⟩ = r ⟨2 * n + 3, by omega⟩ then 1 else 0 := by
      dsimp only [g, V0, V1, muxTab, muxWire]
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos rfl]
      simp only [show ¬(N0.numVerts + N1.numVerts + n < N0.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + n < N0.numVerts + N1.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + n < N0.numVerts + N1.numVerts + n) by omega, ↓reduceDIte, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inr, Sum.elim_inl]
      have h1 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 2, by omega⟩ =
          r ⟨2 * n + 2, by omega⟩ := by convert heR (2 * n + 2) (by omega) using 2; ext; dsimp; omega
      have h2 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 3, by omega⟩ =
          r ⟨2 * n + 3, by omega⟩ := by convert heR (2 * n + 3) (by omega) using 2; ext; dsimp; omega
      rw [h1, h2]; rfl
    have hG1 : g ⟨V0 + V1 + n + 1, by omega⟩ =
        if r ⟨2 * n + 4, by omega⟩ = (!r ⟨2 * n + 2, by omega⟩ && r ⟨2 * n, by omega⟩) then 1 else 0 := by
      dsimp only [g, V0, V1, muxTab, muxWire]
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      simp only [show ¬(N0.numVerts + N1.numVerts + n + 1 < N0.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + n + 1 < N0.numVerts + N1.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + n + 1 < N0.numVerts + N1.numVerts + n) by omega,
        show N0.numVerts + N1.numVerts + n + 1 ≠ N0.numVerts + N1.numVerts + n by omega, ↓reduceDIte, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl]
      have h0 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n, by omega⟩ =
          r ⟨2 * n, by omega⟩ := heR (2 * n) (by omega)
      have h2 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 2, by omega⟩ =
          r ⟨2 * n + 2, by omega⟩ := by convert heR (2 * n + 2) (by omega) using 2; ext; dsimp; omega
      have h4 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 4, by omega⟩ =
          r ⟨2 * n + 4, by omega⟩ := by convert heR (2 * n + 4) (by omega) using 2; ext; dsimp; omega
      rw [h0, h2, h4]
    have hG2 : g ⟨V0 + V1 + n + 2, by omega⟩ =
        if r ⟨2 * n + 5, by omega⟩ = (r ⟨2 * n + 3, by omega⟩ && r ⟨2 * n + 1, by omega⟩) then 1 else 0 := by
      dsimp only [g, V0, V1, muxTab, muxWire]
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos rfl]
      simp only [show ¬(N0.numVerts + N1.numVerts + n + 2 < N0.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + n + 2 < N0.numVerts + N1.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + n + 2 < N0.numVerts + N1.numVerts + n) by omega,
        show N0.numVerts + N1.numVerts + n + 2 ≠ N0.numVerts + N1.numVerts + n by omega,
        show N0.numVerts + N1.numVerts + n + 2 ≠ N0.numVerts + N1.numVerts + n + 1 by omega, ↓reduceDIte, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl]
      have h1 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 1, by omega⟩ =
          r ⟨2 * n + 1, by omega⟩ := by convert heR (2 * n + 1) (by omega) using 2; ext; dsimp; omega
      have h3 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 3, by omega⟩ =
          r ⟨2 * n + 3, by omega⟩ := by convert heR (2 * n + 3) (by omega) using 2; ext; dsimp; omega
      have h5 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 5, by omega⟩ =
          r ⟨2 * n + 5, by omega⟩ := by convert heR (2 * n + 5) (by omega) using 2; ext; dsimp; omega
      rw [h1, h3, h5]
    have hG3 : g ⟨V0 + V1 + n + 3, by omega⟩ =
        if y (Fin.last (n + 1)) = (r ⟨2 * n + 4, by omega⟩ || r ⟨2 * n + 5, by omega⟩) then 1 else 0 := by
      dsimp only [g, V0, V1, muxTab, muxWire]
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
      simp only [show ¬(N0.numVerts + N1.numVerts + n + 3 < N0.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + n + 3 < N0.numVerts + N1.numVerts) by omega,
        show ¬(N0.numVerts + N1.numVerts + n + 3 < N0.numVerts + N1.numVerts + n) by omega,
        show N0.numVerts + N1.numVerts + n + 3 ≠ N0.numVerts + N1.numVerts + n by omega,
        show N0.numVerts + N1.numVerts + n + 3 ≠ N0.numVerts + N1.numVerts + n + 1 by omega,
        show N0.numVerts + N1.numVerts + n + 3 ≠ N0.numVerts + N1.numVerts + n + 2 by omega, ↓reduceDIte, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inr, Sum.elim_inl]
      have h4 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 4, by omega⟩ =
          r ⟨2 * n + 4, by omega⟩ := by convert heR (2 * n + 4) (by omega) using 2; ext; dsimp; omega
      have h5 : eSplit.symm ((a0, a1), r) ⟨N0.numIntEdges + N1.numIntEdges + 2 * n + 5, by omega⟩ =
          r ⟨2 * n + 5, by omega⟩ := by convert heR (2 * n + 5) (by omega) using 2; ext; dsimp; omega
      rw [h4, h5]; rfl
    rw [hV0_eq, hV1_eq, hCopy_eq, hG0, hG1, hG2, hG3]; ring
  trans ∑ p : ((Fin E0 → Bool) × (Fin E1 → Bool)) × (Fin (2 * n + 6) → Bool),
      ∏ v : Fin nV, muxTab N0 N1 v fun q => Sum.elim (eSplit.symm p) y (muxWire N0 N1 v q)
  · exact Fintype.sum_equiv eSplit _ _ fun a => by simp
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hsum_r : ∀ r : Fin (2 * n + 6) → Bool,
        (∑ p : (Fin E0 → Bool) × (Fin E1 → Bool),
          ∏ v : Fin nV, muxTab N0 N1 v fun q => Sum.elim (eSplit.symm (p, r)) y (muxWire N0 N1 v q)) =
        (N0.eval (fun eb : Fin (n + 1) => if eb.1 < n then r ⟨eb.1, by omega⟩ else r ⟨2 * n, by omega⟩)) *
        (N1.eval (fun eb : Fin (n + 1) => if eb.1 < n then r ⟨n + eb.1, by omega⟩ else r ⟨2 * n + 1, by omega⟩)) *
        ((∏ i : Fin n,
            if y ⟨i.1 + 1, by omega⟩ = r ⟨i.1, by omega⟩ ∧
               r ⟨i.1, by omega⟩ = r ⟨n + i.1, by omega⟩ then (1 : k) else 0) *
         (if y 0 = r ⟨2 * n + 2, by omega⟩ ∧ r ⟨2 * n + 2, by omega⟩ = r ⟨2 * n + 3, by omega⟩ then (1 : k) else 0) *
         (if r ⟨2 * n + 4, by omega⟩ = (!r ⟨2 * n + 2, by omega⟩ && r ⟨2 * n, by omega⟩) then (1 : k) else 0) *
         (if r ⟨2 * n + 5, by omega⟩ = (r ⟨2 * n + 3, by omega⟩ && r ⟨2 * n + 1, by omega⟩) then (1 : k) else 0) *
         (if y (Fin.last (n + 1)) = (r ⟨2 * n + 4, by omega⟩ || r ⟨2 * n + 5, by omega⟩) then (1 : k) else 0)) := by
      intro r
      rw [Fintype.sum_prod_type]
      simp_rw [hprod_split r, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [TensorNet.eval]; rfl
    simp_rw [hsum_r, hN0_eval, hN1_eval]
    let x' : Fin n → Bool := fun i => y ⟨i.1 + 1, by omega⟩
    let rStar : Fin (2 * n + 6) → Bool := fun i =>
      if h1 : i.1 < n then x' ⟨i.1, h1⟩
      else if h2 : i.1 < 2 * n then x' ⟨i.1 - n, by omega⟩
      else if i.1 = 2 * n then f₀ x'
      else if i.1 = 2 * n + 1 then f₁ x'
      else if i.1 = 2 * n + 2 then y 0
      else if i.1 = 2 * n + 3 then y 0
      else if i.1 = 2 * n + 4 then (!y 0 && f₀ x')
      else (y 0 && f₁ x')
    have hrs0 : rStar ⟨2 * n, by omega⟩ = f₀ x' := by
      dsimp only [rStar]; rw [dif_neg (by omega), dif_neg (by omega), if_pos rfl]
    have hrs1 : rStar ⟨2 * n + 1, by omega⟩ = f₁ x' := by
      dsimp only [rStar]; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos rfl]
    have hrs2 : rStar ⟨2 * n + 2, by omega⟩ = y 0 := by
      dsimp only [rStar]; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hrs3 : rStar ⟨2 * n + 3, by omega⟩ = y 0 := by
      dsimp only [rStar]; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hrs4 : rStar ⟨2 * n + 4, by omega⟩ = (!y 0 && f₀ x') := by
      dsimp only [rStar]; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hrs5 : rStar ⟨2 * n + 5, by omega⟩ = (y 0 && f₁ x') := by
      dsimp only [rStar]; rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_eq_single rStar]
    · have hr0 : (fun i : Fin n => if (i.castSucc : Fin (n + 1)).1 < n then rStar ⟨(i.castSucc : Fin (n + 1)).1, by omega⟩ else rStar ⟨2 * n, by omega⟩) = x' := by
        funext i; simp [rStar, i.2]
      have hr1 : (fun i : Fin n => if (i.castSucc : Fin (n + 1)).1 < n then rStar ⟨n + (i.castSucc : Fin (n + 1)).1, by omega⟩ else rStar ⟨2 * n + 1, by omega⟩) = x' := by
        funext i; simp [rStar, i.2, show ¬(n + i.1 < n) by omega, show n + i.1 < 2 * n by omega]
      rw [hr0, hr1]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, hrs0, hrs1, one_mul]
      have hprod1 : (∏ i : Fin n,
          if y ⟨i.1 + 1, by omega⟩ = rStar ⟨i.1, by omega⟩ ∧
             rStar ⟨i.1, by omega⟩ = rStar ⟨n + i.1, by omega⟩ then (1 : k) else 0) = 1 :=
        Finset.prod_eq_one fun i _ => by
          simp [rStar, x', i.2, show ¬(n + i.1 < n) by omega, show n + i.1 < 2 * n by omega]
      rw [hprod1, hrs2, hrs3, hrs4, hrs5]
      cases y 0 <;> simp [x']
    · intro r _ hne
      by_contra hnz
      apply hne; funext i
      have hfac : ∀ a b : k, a * b ≠ 0 → a ≠ 0 ∧ b ≠ 0 := fun a b h =>
        ⟨fun ha => h (by rw [ha, zero_mul]), fun hb => h (by rw [hb, mul_zero])⟩
      obtain ⟨h01, hrest⟩ := hfac _ _ hnz
      obtain ⟨hN0c, hN1c⟩ := hfac _ _ h01
      obtain ⟨hrest1, _⟩ := hfac _ _ hrest
      obtain ⟨hrest2, hg2⟩ := hfac _ _ hrest1
      obtain ⟨hrest3, hg1⟩ := hfac _ _ hrest2
      obtain ⟨hcopy, hg0⟩ := hfac _ _ hrest3
      have hcopy_all : ∀ j : Fin n, y ⟨j.1 + 1, by omega⟩ = r ⟨j.1, by omega⟩ ∧
          r ⟨j.1, by omega⟩ = r ⟨n + j.1, by omega⟩ := fun j => by
        by_contra hc; exact hcopy (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hc))
      have hg0' : y 0 = r ⟨2 * n + 2, by omega⟩ ∧ r ⟨2 * n + 2, by omega⟩ = r ⟨2 * n + 3, by omega⟩ := by
        by_contra hc; exact hg0 (if_neg hc)
      have hg1' : r ⟨2 * n + 4, by omega⟩ = (!r ⟨2 * n + 2, by omega⟩ && r ⟨2 * n, by omega⟩) := by
        by_contra hc; exact hg1 (if_neg hc)
      have hg2' : r ⟨2 * n + 5, by omega⟩ = (r ⟨2 * n + 3, by omega⟩ && r ⟨2 * n + 1, by omega⟩) := by
        by_contra hc; exact hg2 (if_neg hc)
      have hr0' : r ⟨2 * n, by omega⟩ = f₀ x' := by
        have hc : (if (Fin.last n).1 < n then r ⟨(Fin.last n).1, by omega⟩ else r ⟨2 * n, by omega⟩) =
            f₀ (fun j : Fin n => if (j.castSucc : Fin (n + 1)).1 < n then r ⟨j.1, by omega⟩ else r ⟨2 * n, by omega⟩) := by
          by_contra hc; exact hN0c (if_neg hc)
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at hc
        rw [hc]; congr 1; funext j; simp only [Fin.val_castSucc, j.2, ↓reduceIte]; exact (hcopy_all j).1.symm
      have hr1' : r ⟨2 * n + 1, by omega⟩ = f₁ x' := by
        have hc : (if (Fin.last n).1 < n then r ⟨n + (Fin.last n).1, by omega⟩ else r ⟨2 * n + 1, by omega⟩) =
            f₁ (fun j : Fin n => if (j.castSucc : Fin (n + 1)).1 < n then r ⟨n + j.1, by omega⟩ else r ⟨2 * n + 1, by omega⟩) := by
          by_contra hc; exact hN1c (if_neg hc)
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte] at hc
        rw [hc]; congr 1; funext j; simp only [Fin.val_castSucc, j.2, ↓reduceIte]
        exact ((hcopy_all j).1.trans (hcopy_all j).2).symm
      dsimp only [rStar]
      by_cases hi1 : i.1 < n
      · rw [dif_pos hi1]; exact (hcopy_all ⟨i.1, hi1⟩).1.symm
      · rw [dif_neg hi1]
        by_cases hi2 : i.1 < 2 * n
        · rw [dif_pos hi2]
          have h := hcopy_all ⟨i.1 - n, by omega⟩
          have heq : (⟨n + (i.1 - n), by omega⟩ : Fin (2 * n + 6)) = i :=
            Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hi1))
          have hr_eq : r i = r ⟨n + (i.1 - n), by omega⟩ := congrArg r heq.symm
          rw [hr_eq]; exact (h.1.trans h.2).symm
        · rw [dif_neg hi2]
          have hlt := i.2
          by_cases h0 : i.1 = 2 * n
          · rw [if_pos h0]; exact (congrArg r (Fin.ext h0)).trans hr0'
          · rw [if_neg h0]
            by_cases h1 : i.1 = 2 * n + 1
            · rw [if_pos h1]; exact (congrArg r (Fin.ext h1)).trans hr1'
            · rw [if_neg h1]
              by_cases h2 : i.1 = 2 * n + 2
              · rw [if_pos h2]; exact (congrArg r (Fin.ext h2)).trans hg0'.1.symm
              · rw [if_neg h2]
                by_cases h3 : i.1 = 2 * n + 3
                · rw [if_pos h3]; exact (congrArg r (Fin.ext h3)).trans (hg0'.1.trans hg0'.2).symm
                · rw [if_neg h3]
                  by_cases h4 : i.1 = 2 * n + 4
                  · rw [if_pos h4]
                    have hr4 : r i = r ⟨2 * n + 4, by omega⟩ := congrArg r (Fin.ext h4)
                    rw [hr4, hg1', ← hg0'.1, hr0']
                  · rw [if_neg h4]
                    have h5 : i.1 = 2 * n + 5 := by omega
                    have hr5 : r i = r ⟨2 * n + 5, by omega⟩ := congrArg r (Fin.ext h5)
                    rw [hr5, hg2', ← hg0'.2, ← hg0'.1, hr1']
    · intro h; exact absurd (Finset.mem_univ rStar) h

private lemma exists_trivalent_bool_graph {k : Type} [Field k] :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      ∃ N : TensorNet k (n + 1),
        N.isTrivalent ∧
        N.eval = fun y => if y (Fin.last n) = f (fun i => y i.castSucc) then (1 : k) else 0 := by
  intro n
  induction n with
  | zero =>
    intro f
    refine ⟨{
      numVerts := 1
      numIntEdges := 0
      deg := fun _ => 1
      wire := fun _ _ => Sum.inr 0
      int_deg_le_two := fun e => Fin.elim0 e
      ext_deg_le_one := fun _ => by
        have h : (Finset.univ : Finset (Σ _v : Fin 1, Fin 1)).card = 1 := by decide
        exact le_trans (Finset.card_filter_le _ _) (le_of_eq h)
      table := fun _ a => if a 0 = f Fin.elim0 then 1 else 0
    }, fun _ => by dsimp only; omega, ?_⟩
    funext y; simp only [TensorNet.eval]; rw [Fintype.sum_unique, Fintype.prod_unique]
    have hfun : (fun i : Fin 0 => y i.castSucc) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hfun]; rfl
  | succ n ih =>
    intro f
    obtain ⟨N0, hN0_triv, hN0_eval⟩ := ih (fun x => f (Fin.cons false x))
    obtain ⟨N1, hN1_triv, hN1_eval⟩ := ih (fun x => f (Fin.cons true x))
    obtain ⟨N, hN_triv, hN_eval⟩ :=
      mux_trivalent_step (fun x => f (Fin.cons false x)) (fun x => f (Fin.cons true x))
        N0 N1 hN0_triv hN1_triv hN0_eval hN1_eval
    refine ⟨N, hN_triv, ?_⟩
    rw [hN_eval]; funext y
    have hcons : (fun i : Fin (n + 1) => y i.castSucc) =
        Fin.cons (y 0) (fun i : Fin n => y ⟨i.1 + 1, by omega⟩) := by
      funext i; refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    rw [hcons]; cases y 0 <;> rfl

private lemma exists_trivalent_bool {k : Type} [Field k] {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ N : TensorNet k n, N.isTrivalent ∧ N.eval = fun x => if f x then (1 : k) else 0 := by
  obtain ⟨N0, hN0_triv, hN0_eval⟩ := exists_trivalent_bool_graph (k := k) n f
  obtain ⟨M, hM_triv, hM_eval⟩ := pin_last_true N0 hN0_triv
  refine ⟨M, hM_triv, ?_⟩
  rw [hM_eval, hN0_eval]; funext x
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Bool.true_eq]

/-! ## Section 3: Base-changed `six_sites_gadget` & multi-pair parallel substitution -/

private lemma six_sites_siteArity_le {b_gad numGad : ℕ} {lam : ℝ}
    {bundles : Fin numGad → Fin 8 → ℕ} (hlam : lam < 2)
    (hsum : ∀ γ : Fin numGad, (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_gad : ℝ))
    (z : ℕ) (γ : Fin numGad) (v : Fin 6) :
    let E_perm : Fin 8 → Fin 6 × Fin 6 :=
      ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
    let extBits (v : Fin 6) : ℕ := if v.1 < 4 then b_gad * z else 0
    let edgeLen (γ : Fin numGad) (v : Fin 6) (e : Fin 8) : ℕ :=
      if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
    extBits v +
      (edgeLen γ v 0 + (edgeLen γ v 1 + (edgeLen γ v 2 + (edgeLen γ v 3 +
        (edgeLen γ v 4 + (edgeLen γ v 5 + (edgeLen γ v 6 + edgeLen γ v 7))))))) ≤
      5 * (2 * b_gad) * z := by
  intro E_perm extBits edgeLen
  have hsum_nat : ∑ e : Fin 8, bundles γ e ≤ 4 * b_gad := by
    have h1 : ((∑ e : Fin 8, bundles γ e : ℕ) : ℝ) ≤ (4 * b_gad : ℕ) := by
      push_cast; have h2 := hsum γ; have hb : (0 : ℝ) ≤ b_gad := Nat.cast_nonneg _; nlinarith
    exact_mod_cast h1
  have h8 : ∑ e : Fin 8, bundles γ e =
      bundles γ 0 + (bundles γ 1 + (bundles γ 2 + (bundles γ 3 +
        (bundles γ 4 + (bundles γ 5 + (bundles γ 6 + bundles γ 7)))))) := by
    simp [Fin.sum_univ_eight]; omega
  have he : ∀ e : Fin 8, edgeLen γ v e ≤ bundles γ e * z := fun e => by
    dsimp only [edgeLen]; split_ifs <;> omega
  have hex : extBits v ≤ b_gad * z := by dsimp only [extBits]; split_ifs <;> omega
  have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
  have h4 := he 4; have h5 := he 5; have h6 := he 6; have h7 := he 7
  have hmul : (bundles γ 0 + (bundles γ 1 + (bundles γ 2 + (bundles γ 3 +
      (bundles γ 4 + (bundles γ 5 + (bundles γ 6 + bundles γ 7))))))) * z ≤ (4 * b_gad) * z :=
    Nat.mul_le_mul_right z (h8 ▸ hsum_nat)
  nlinarith

private lemma parallel_six_sites_subst
    {k K : Type} [Field k] [Field K] (ι : k →+* K)
    {b_gad numGad z : ℕ} {bundles : Fin numGad → Fin 8 → ℕ}
    (E_perm : Fin 8 → Fin 6 × Fin 6)
    (extBits : Fin 6 → ℕ)
    (edgeLen : Fin numGad → Fin 6 → Fin 8 → ℕ)
    (siteArity : Fin numGad → Fin 6 → ℕ)
    (hextBits : ∀ v, extBits v = if v.1 < 4 then b_gad * z else 0)
    (hedgeLen : ∀ γ v e, edgeLen γ v e = if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0)
    (hsiteArity : ∀ γ v, siteArity γ v = extBits v +
      (edgeLen γ v 0 + (edgeLen γ v 1 + (edgeLen γ v 2 + (edgeLen γ v 3 +
        (edgeLen γ v 4 + (edgeLen γ v 5 + (edgeLen γ v 6 + edgeLen γ v 7))))))))
    (gadTab : (γ : Fin numGad) → (v : Fin 6) → (Fin (siteArity γ v) → Bool) → k)
    (hgad : ∀ (xA xB xC xD : Fin (b_gad * z) → Bool),
      (∑ γ : Fin numGad,
        ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * z) → Bool,
          ∏ v : Fin 6,
            let extVec : Fin (extBits v) → Bool := fun j =>
              if h0 : v.1 = 0 then xA (j.cast ((hextBits v).trans (if_pos (h0.symm ▸ Nat.zero_lt_succ 3))))
              else if h1 : v.1 = 1 then xB (j.cast ((hextBits v).trans (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2)))))
              else if h2 : v.1 = 2 then xC (j.cast ((hextBits v).trans (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))))
              else if h3 : v.1 = 3 then xD (j.cast ((hextBits v).trans (if_pos (h3.symm ▸ Nat.lt_succ_self 3))))
              else false
            let slice (e : Fin 8) : Fin (edgeLen γ v e) → Bool :=
              if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                fun j => wireBits e (j.cast ((hedgeLen γ v e).trans (if_pos h)))
              else fun _ => false
            ι (gadTab γ v ((Fin.append extVec
              (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                  (Fin.append (slice 6) (slice 7))))))))) ∘ Fin.cast (hsiteArity γ v)))) =
        if xA = xB ∧ xC = xD then (1 : K) else 0)
    (V E P : ℕ) (uE vE : Fin E → Fin V) (wE : Fin E → ℕ)
    (tab : ∀ v : Fin V,
      ((e : Fin E) → uE e = v → Fin (wE e) → Bool) →
      ((e : Fin E) → vE e = v → Fin (wE e) → Bool) → K)
    (pairE₁ pairE₂ : Fin P → Fin E)
    (hwP : ∀ t, wE (pairE₁ t) = b_gad * z ∧ wE (pairE₂ t) = b_gad * z)
    (hne_self : ∀ t, pairE₁ t ≠ pairE₂ t)
    (hne_pair : ∀ t₁ t₂, t₁ ≠ t₂ →
      pairE₁ t₁ ≠ pairE₁ t₂ ∧ pairE₁ t₁ ≠ pairE₂ t₂ ∧
      pairE₂ t₁ ≠ pairE₁ t₂ ∧ pairE₂ t₁ ≠ pairE₂ t₂) :
    let isPaired (e : Fin E) : Prop := ∃ t : Fin P, e = pairE₁ t ∨ e = pairE₂ t
    (∑ assign : (e : Fin E) → Fin (wE e) → Bool,
      ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
    ∑ γ : Fin P → Fin numGad,
      ∑ restA : (e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool,
        ∑ extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool,
          ∑ intA : (t : Fin P) → (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool,
            (∏ v : Fin V,
              let readSrc (e : Fin E) (_ : uE e = v) (b : Fin (wE e)) : Bool :=
                if h1 : ∃ t, e = pairE₁ t then
                  extA h1.choose 0 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
                else if h2 : ∃ t, e = pairE₂ t then
                  extA h2.choose 2 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
                else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
              let readDst (e : Fin E) (_ : vE e = v) (b : Fin (wE e)) : Bool :=
                if h1 : ∃ t, e = pairE₁ t then
                  extA h1.choose 1 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
                else if h2 : ∃ t, e = pairE₂ t then
                  extA h2.choose 3 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
                else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
              tab v readSrc readDst) *
            (∏ t : Fin P, ∏ s : Fin 6,
              let extVec : Fin (extBits s) → Bool := fun j =>
                if hs : s.1 < 4 then extA t ⟨s.1, hs⟩ (j.cast ((hextBits s).trans (if_pos hs))) else false
              let slice (e8 : Fin 8) : Fin (edgeLen (γ t) s e8) → Bool :=
                if h : (E_perm e8).1 = s ∨ (E_perm e8).2 = s then
                  fun j => intA t e8 (j.cast ((hedgeLen (γ t) s e8).trans (if_pos h)))
                else fun _ => false
              ι (gadTab (γ t) s ((Fin.append extVec
                (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                  (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                    (Fin.append (slice 6) (slice 7))))))))) ∘ Fin.cast (hsiteArity (γ t) s)))) := by
  intro isPaired
  let bodyOf (restA : (e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool)
      (extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool) : K :=
    ∏ v : Fin V,
      let readSrc (e : Fin E) (_ : uE e = v) (b : Fin (wE e)) : Bool :=
        if h1 : ∃ t, e = pairE₁ t then
          extA h1.choose 0 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
        else if h2 : ∃ t, e = pairE₂ t then
          extA h2.choose 2 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
        else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
      let readDst (e : Fin E) (_ : vE e = v) (b : Fin (wE e)) : Bool :=
        if h1 : ∃ t, e = pairE₁ t then
          extA h1.choose 1 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
        else if h2 : ∃ t, e = pairE₂ t then
          extA h2.choose 3 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
        else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
      tab v readSrc readDst
  let gadTerm (extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool)
      (t : Fin P) (g : Fin numGad) (w : (j : Fin 8) → Fin (bundles g j * z) → Bool) : K :=
    ∏ s : Fin 6,
      let extVec : Fin (extBits s) → Bool := fun j =>
        if hs : s.1 < 4 then extA t ⟨s.1, hs⟩ (j.cast ((hextBits s).trans (if_pos hs))) else false
      let slice (e8 : Fin 8) : Fin (edgeLen g s e8) → Bool :=
        if h : (E_perm e8).1 = s ∨ (E_perm e8).2 = s then
          fun j => w e8 (j.cast ((hedgeLen g s e8).trans (if_pos h)))
        else fun _ => false
      ι (gadTab g s ((Fin.append extVec
        (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
          (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
            (Fin.append (slice 6) (slice 7))))))))) ∘ Fin.cast (hsiteArity g s)))
  have hRHS_eq :
      (∑ γ : Fin P → Fin numGad,
        ∑ restA : (e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool,
          ∑ extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool,
            ∑ intA : (t : Fin P) → (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool,
              bodyOf restA extA * ∏ t : Fin P, gadTerm extA t (γ t) (intA t)) =
      ∑ restA : (e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool,
        ∑ extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool,
          bodyOf restA extA *
          (∏ t : Fin P, if extA t 0 = extA t 1 ∧ extA t 2 = extA t 3 then (1 : K) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun restA _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun extA _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    have hpull : ∀ γ : Fin P → Fin numGad,
        (∑ intA : (t : Fin P) → (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool,
          ∏ t : Fin P, gadTerm extA t (γ t) (intA t)) =
        ∏ t : Fin P, ∑ w : (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool, gadTerm extA t (γ t) w :=
      fun γ => (Fintype.prod_sum _).symm
    simp_rw [hpull]
    have hps := (Fintype.prod_sum (fun (t : Fin P) (g : Fin numGad) =>
      ∑ w : (j : Fin 8) → Fin (bundles g j * z) → Bool, gadTerm extA t g w)).symm
    rw [hps]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← hgad (extA t 0) (extA t 1) (extA t 2) (extA t 3)]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun w _ =>
      Finset.prod_congr rfl fun s _ => ?_
    dsimp only [gadTerm]
    congr 2; funext j
    have hext_eq : (fun j' : Fin (extBits s) =>
        if hs : s.1 < 4 then extA t ⟨s.1, hs⟩ (j'.cast ((hextBits s).trans (if_pos hs))) else false) =
      (fun j' : Fin (extBits s) =>
        if h0 : s.1 = 0 then extA t 0 (j'.cast ((hextBits s).trans (if_pos (h0.symm ▸ Nat.zero_lt_succ 3))))
        else if h1 : s.1 = 1 then extA t 1 (j'.cast ((hextBits s).trans (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2)))))
        else if h2 : s.1 = 2 then extA t 2 (j'.cast ((hextBits s).trans (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))))
        else if h3 : s.1 = 3 then extA t 3 (j'.cast ((hextBits s).trans (if_pos (h3.symm ▸ Nat.lt_succ_self 3))))
        else false) := by
      funext j'; fin_cases s <;> rfl
    rw [hext_eq]
  change _ = (∑ γ : Fin P → Fin numGad,
      ∑ restA : (e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool,
        ∑ extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool,
          ∑ intA : (t : Fin P) → (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool,
            bodyOf restA extA * ∏ t : Fin P, gadTerm extA t (γ t) (intA t))
  rw [hRHS_eq]
  have hinj1 : Function.Injective pairE₁ := fun t₁ t₂ h => by
    by_contra hne; exact (hne_pair t₁ t₂ hne).1 h
  have hinj2 : Function.Injective pairE₂ := fun t₁ t₂ h => by
    by_contra hne; exact (hne_pair t₁ t₂ hne).2.2.2 h
  have hdisj12 : ∀ t₁ t₂, pairE₁ t₁ ≠ pairE₂ t₂ := fun t₁ t₂ => by
    by_cases h : t₁ = t₂
    · subst h; exact hne_self t₁
    · exact (hne_pair t₁ t₂ h).2.1
  let eAssign : ((e : Fin E) → Fin (wE e) → Bool) ≃
      ((e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool) ×
      (Fin P → Fin 2 → Fin (b_gad * z) → Bool) :=
    { toFun := fun a =>
        (fun e => a e.1,
         fun t s b => if s.1 = 0 then a (pairE₁ t) (b.cast (hwP t).1.symm)
                      else a (pairE₂ t) (b.cast (hwP t).2.symm))
      invFun := fun ⟨restA, pA⟩ e b =>
        if h1 : ∃ t, e = pairE₁ t then
          pA h1.choose 0 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
        else if h2 : ∃ t, e = pairE₂ t then
          pA h2.choose 1 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
        else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
      left_inv := fun a => by
        funext e b; dsimp
        split_ifs with h1 h2
        · have ht := h1.choose_spec
          have hcast : ∀ (e' : Fin E) (he : e = e') (hEq : wE e' = b_gad * z) (b' : Fin (wE e)),
              a e' ((b'.cast ((congrArg wE he).trans hEq)).cast hEq.symm) = a e b' := by
            intro e' he _ b'; subst he; congr 1
          exact hcast _ ht (hwP h1.choose).1 b
        · have ht := h2.choose_spec
          have hcast : ∀ (e' : Fin E) (he : e = e') (hEq : wE e' = b_gad * z) (b' : Fin (wE e)),
              a e' ((b'.cast ((congrArg wE he).trans hEq)).cast hEq.symm) = a e b' := by
            intro e' he _ b'; subst he; congr 1
          exact hcast _ ht (hwP h2.choose).2 b
        · rfl
      right_inv := fun ⟨restA, pA⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨e, hnp⟩ b; dsimp
          have h1 : ¬∃ t, e = pairE₁ t := fun ⟨t, ht⟩ => hnp ⟨t, Or.inl ht⟩
          have h2 : ¬∃ t, e = pairE₂ t := fun ⟨t, ht⟩ => hnp ⟨t, Or.inr ht⟩
          rw [dif_neg h1, dif_neg h2]
        · funext t s b; dsimp
          fin_cases s
          · simp only [↓reduceIte]
            have h1 : ∃ t', pairE₁ t = pairE₁ t' := ⟨t, rfl⟩
            rw [dif_pos h1]
            exact congrArg (fun t' => pA t' 0 b) (hinj1 h1.choose_spec.symm)
          · simp only [one_ne_zero, ↓reduceIte]
            have h1 : ¬∃ t', pairE₂ t = pairE₁ t' := fun ⟨t', ht'⟩ => hdisj12 t' t ht'.symm
            have h2 : ∃ t', pairE₂ t = pairE₂ t' := ⟨t, rfl⟩
            rw [dif_neg h1, dif_pos h2]
            exact congrArg (fun t' => pA t' 1 b) (hinj2 h2.choose_spec.symm) }
  trans ∑ p : ((e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool) ×
      (Fin P → Fin 2 → Fin (b_gad * z) → Bool),
      ∏ v : Fin V, tab v (fun e _ b => eAssign.symm p e b) (fun e _ b => eAssign.symm p e b)
  · exact Fintype.sum_equiv eAssign _ _ fun a => by simp
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun restA _ => ?_
    let goodExt (extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool) : Prop :=
      ∀ t : Fin P, extA t 0 = extA t 1 ∧ extA t 2 = extA t 3
    have hfilter :
        (∑ extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool,
          bodyOf restA extA *
          (∏ t : Fin P, if extA t 0 = extA t 1 ∧ extA t 2 = extA t 3 then (1 : K) else 0)) =
        ∑ extA ∈ Finset.univ.filter goodExt, bodyOf restA extA := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun extA _ => ?_
      by_cases hg : goodExt extA
      · rw [if_pos hg, Finset.prod_eq_one (fun t _ => if_pos (hg t)), mul_one]
      · rw [if_neg hg]
        have hnot : ∃ t, ¬(extA t 0 = extA t 1 ∧ extA t 2 = extA t 3) := by simpa [goodExt] using hg
        rcases hnot with ⟨t, ht⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht), mul_zero]
    rw [hfilter]
    refine Finset.sum_bij (fun pA _ t s b => if s.1 < 2 then pA t 0 b else pA t 1 b) ?_ ?_ ?_ ?_
    · intro pA _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodExt]
      intro t; exact ⟨rfl, rfl⟩
    · intro p₁ _ p₂ _ h
      funext t s b
      have h0 := congrFun (congrFun (congrFun h t) 0) b
      have h2 := congrFun (congrFun (congrFun h t) 2) b
      fin_cases s
      · simpa using h0
      · simpa using h2
    · intro extA hext
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodExt] at hext
      refine ⟨fun t s b => if s.1 = 0 then extA t 0 b else extA t 2 b, Finset.mem_univ _, ?_⟩
      funext t s b
      have ht := hext t
      fin_cases s
      · rfl
      · simpa using congrFun ht.1 b
      · rfl
      · simpa using congrFun ht.2 b
    · intro pA _
      refine Finset.prod_congr rfl fun v _ => rfl

/-! ## Section 4: Wide-routing `tagFun` rotor extraction & `u`-powered permutation identity -/

private lemma bitsToNat_testBit {y m : ℕ} (hm : m < 2 ^ y) :
    bitsToNat (fun b : Fin y => Nat.testBit m b.1) = m := by
  induction y generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have : m = 0 := by omega
    subst this; simp [bitsToNat]
  | succ y ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hdiv : m / 2 ^ y < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hm; exact hm)
    have hmod : m % 2 ^ y < 2 ^ y := Nat.mod_lt _ (Nat.two_pow_pos y)
    have hlo : (∑ i : Fin y, if Nat.testBit m i.1 then 2 ^ i.1 else 0) = m % 2 ^ y := by
      have htb : ∀ i : Fin y, Nat.testBit m i.1 = Nat.testBit (m % 2 ^ y) i.1 := fun i => by
        rw [Nat.testBit_mod_two_pow, decide_eq_true i.2, Bool.true_and]
      simp_rw [htb]
      exact ih hmod
    have hhi : (if Nat.testBit m y then 2 ^ y else 0) = (m / 2 ^ y) * 2 ^ y := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hcases : m / 2 ^ y = 0 ∨ m / 2 ^ y = 1 := by
        generalize hq : m / 2 ^ y = q at hdiv ⊢; omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hlo, hhi]
    have hdm := Nat.div_add_mod m (2 ^ y)
    linarith

private lemma rotor_extraction_and_perm
    {k : Type} [Field k]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
      ∀ y w₀ : ℕ, 1 ≤ y → y ^ a ≤ w₀ →
        ∃ ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)),
          ℛ.isTrivalent ∧
          ℛ.eval = tagFun k y w₀ ∧
          (ℛ.size : ℝ) ≤ C * (2 ^ y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ ∧
          ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
            (π : Equiv.Perm (Fin (2 ^ y)))
            (inPay outPay : Fin (2 ^ y) → Fin w₀ → Fin u → Bool),
            (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
              ∏ v : Fin ℛ.numVerts,
                ι (tensorPowFun u (ℛ.table v) fun p =>
                  let pr := finProdFinEquiv.symm p
                  match ℛ.wire v pr.2 with
                  | Sum.inl ie => intA ie pr.1
                  | Sum.inr extBit =>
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
                                (Nat.add_assoc y w₀ w₀).symm))⟩ pr.1)) =
              if ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀) (q : Fin u),
                  outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0 := by
  obtain ⟨a, C, ha, hC, hvol⟩ := hWide ζ hζ
  refine ⟨a, C, ha, hC, fun y w₀ hy hw₀ => ?_⟩
  let tagBool : (Fin (2 ^ y * (y + 2 * w₀)) → Bool) → Bool := fun input =>
    let tag (i : Fin (2 ^ y)) : Fin (2 ^ y) :=
      ⟨bitsToNat (fun b : Fin y => input (finProdFinEquiv (i, ⟨b.1, by omega⟩))), bitsToNat_lt _⟩
    let srcPay (i : Fin (2 ^ y)) (b : Fin w₀) : Bool :=
      input (finProdFinEquiv (i, ⟨y + b.1, by omega⟩))
    let dstPay (j : Fin (2 ^ y)) (b : Fin w₀) : Bool :=
      input (finProdFinEquiv (j, ⟨y + w₀ + b.1, by omega⟩))
    decide (Function.Bijective tag ∧ ∀ i : Fin (2 ^ y), dstPay (tag i) = srcPay i)
  have htag_eq : tagFun k y w₀ = fun input => if tagBool input then (1 : k) else 0 := by
    funext input; simp [tagFun, tagBool]
  obtain ⟨N₀, hN₀_triv, hN₀_eval⟩ := exists_trivalent_bool (k := k) tagBool
  have hS_ne : { s : ℕ | ∃ N : TensorNet k (2 ^ y * (y + 2 * w₀)),
      N.isTrivalent ∧ N.eval = tagFun k y w₀ ∧ N.size = s }.Nonempty :=
    ⟨N₀.size, N₀, hN₀_triv, hN₀_eval.trans htag_eq.symm, rfl⟩
  obtain ⟨ℛ, hℛ_triv, hℛ_eval, hℛ_size⟩ := Nat.sInf_mem hS_ne
  refine ⟨ℛ, hℛ_triv, hℛ_eval, ?_, ?_⟩
  · rw [hℛ_size]; exact hvol y w₀ hy hw₀
  · intro K _ ι u _hu π inPay outPay
    let extOf (q : Fin u) (extBit : Fin (2 ^ y * (y + 2 * w₀))) : Bool :=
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
                (Nat.add_assoc y w₀ w₀).symm))⟩ q
    have hstep1 :
        (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
          ∏ v : Fin ℛ.numVerts,
            ι (tensorPowFun u (ℛ.table v) fun p =>
              let pr := finProdFinEquiv.symm p
              match ℛ.wire v pr.2 with
              | Sum.inl ie => intA ie pr.1
              | Sum.inr extBit => extOf pr.1 extBit)) =
        ∏ q : Fin u, ι (ℛ.eval (extOf q)) := by
      have hre : (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
          ∏ v : Fin ℛ.numVerts,
            ι (tensorPowFun u (ℛ.table v) fun p =>
              let pr := finProdFinEquiv.symm p
              match ℛ.wire v pr.2 with
              | Sum.inl ie => intA ie pr.1
              | Sum.inr extBit => extOf pr.1 extBit)) =
        ∑ intA' : Fin u → Fin ℛ.numIntEdges → Bool,
          ∏ q : Fin u, ∏ v : Fin ℛ.numVerts,
            ι (ℛ.table v fun p => Sum.elim (intA' q) (extOf q) (ℛ.wire v p)) := by
        let eFlip : (Fin ℛ.numIntEdges → Fin u → Bool) ≃ (Fin u → Fin ℛ.numIntEdges → Bool) :=
          Equiv.piComm _
        refine Fintype.sum_equiv eFlip _ _ fun intA => ?_
        simp only [tensorPowFun, map_prod]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun v _ => ?_
        congr 2; funext p
        simp only [Equiv.symm_apply_apply]
        cases ℛ.wire v p <;> rfl
      have hps := (Fintype.prod_sum (fun (q : Fin u) (a : Fin ℛ.numIntEdges → Bool) =>
        ∏ v : Fin ℛ.numVerts, ι (ℛ.table v fun p => Sum.elim a (extOf q) (ℛ.wire v p)))).symm
      rw [hre, hps]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [TensorNet.eval, map_sum, map_prod]
    rw [hstep1, hℛ_eval]
    have hq_eval : ∀ q : Fin u,
        ι (tagFun k y w₀ (extOf q)) =
          if ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀), outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0 := by
      intro q
      dsimp only [tagFun]
      have htag_eq' : (fun i : Fin (2 ^ y) =>
          (⟨bitsToNat (fun b : Fin y => extOf q (finProdFinEquiv (i, ⟨b.1, by omega⟩))),
            bitsToNat_lt _⟩ : Fin (2 ^ y))) = π := by
        funext i; ext
        have htb : (fun b : Fin y => extOf q (finProdFinEquiv (i, ⟨b.1, by omega⟩))) =
            (fun b : Fin y => Nat.testBit (π i).1 b.1) := by
          funext b; simp only [extOf, Equiv.symm_apply_apply]; rw [dif_pos b.2]
        dsimp only; rw [htb, bitsToNat_testBit (π i).2]
      have hsrc : ∀ (i : Fin (2 ^ y)) (b : Fin w₀),
          extOf q (finProdFinEquiv (i, ⟨y + b.1, by omega⟩)) = inPay i b q := fun i b => by
        simp only [extOf, Equiv.symm_apply_apply, show ¬(y + b.1 < y) by omega, ↓reduceDIte,
          show y + b.1 < y + w₀ by omega]
        exact congrFun (congrArg (inPay i) (Fin.ext (Nat.add_sub_cancel_left y b.1))) q
      have hdst : ∀ (j : Fin (2 ^ y)) (b : Fin w₀),
          extOf q (finProdFinEquiv (j, ⟨y + w₀ + b.1, by omega⟩)) = outPay j b q := fun j b => by
        simp only [extOf, Equiv.symm_apply_apply, show ¬(y + w₀ + b.1 < y) by omega,
          show ¬(y + w₀ + b.1 < y + w₀) by omega, ↓reduceDIte]
        exact congrFun (congrArg (outPay j) (Fin.ext (Nat.add_sub_cancel_left (y + w₀) b.1))) q
      have hiff : (Function.Bijective (fun i : Fin (2 ^ y) =>
          (⟨bitsToNat (fun b : Fin y => extOf q (finProdFinEquiv (i, ⟨b.1, by omega⟩))),
            bitsToNat_lt _⟩ : Fin (2 ^ y))) ∧
          ∀ i : Fin (2 ^ y),
            (fun b : Fin w₀ => extOf q (finProdFinEquiv
              (⟨bitsToNat (fun b : Fin y => extOf q (finProdFinEquiv (i, ⟨b.1, by omega⟩))),
                bitsToNat_lt _⟩, ⟨y + w₀ + b.1, by omega⟩))) =
            (fun b : Fin w₀ => extOf q (finProdFinEquiv (i, ⟨y + b.1, by omega⟩)))) ↔
          ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀), outPay (π aIdx) b q = inPay aIdx b q := by
        constructor
        · rintro ⟨_, hall⟩ aIdx b
          have h1 := congrFun (hall aIdx) b
          have hpi : (⟨bitsToNat (fun b : Fin y => extOf q (finProdFinEquiv (aIdx, ⟨b.1, by omega⟩))),
              bitsToNat_lt _⟩ : Fin (2 ^ y)) = π aIdx := congrFun htag_eq' aIdx
          rw [hpi, hdst, hsrc] at h1; exact h1
        · intro hall
          refine ⟨htag_eq'.symm ▸ π.bijective, fun aIdx => funext fun b => ?_⟩
          have hpi : (⟨bitsToNat (fun b : Fin y => extOf q (finProdFinEquiv (aIdx, ⟨b.1, by omega⟩))),
              bitsToNat_lt _⟩ : Fin (2 ^ y)) = π aIdx := congrFun htag_eq' aIdx
          rw [hpi, hdst, hsrc]; exact hall aIdx b
      by_cases hp : ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀), outPay (π aIdx) b q = inPay aIdx b q
      · rw [if_pos (hiff.mpr hp), if_pos hp, map_one]
      · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp, map_zero]
    simp_rw [hq_eval]
    by_cases hall : ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀) (q : Fin u), outPay (π aIdx) b q = inPay aIdx b q
    · rw [if_pos hall]
      exact Finset.prod_eq_one fun q _ => if_pos fun aIdx b => hall aIdx b q
    · rw [if_neg hall]
      push Not at hall; rcases hall with ⟨aIdx, b, q, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ q) (if_neg ?_)
      push Not; exact ⟨aIdx, b, hne⟩

/-! ## Section 5: Generic partition contraction and parallel edge splitting -/

private lemma contract_partition
    (K : Type) [Field K] (V E C : ℕ)
    (uE vE : Fin E → Fin V) (wE : Fin E → ℕ)
    (tab : ∀ v : Fin V,
      ((e : Fin E) → uE e = v → Fin (wE e) → Bool) →
      ((e : Fin E) → vE e = v → Fin (wE e) → Bool) → K)
    (dest : Fin V → Fin C) :
    (∑ assign : (e : Fin E) → Fin (wE e) → Bool,
      ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
    ∑ outerA : (e : { e : Fin E // dest (uE e) ≠ dest (vE e) }) → Fin (wE e.1) → Bool,
      ∏ c : Fin C,
        ∑ intA : (e : { e : Fin E // dest (uE e) = c ∧ dest (vE e) = c }) → Fin (wE e.1) → Bool,
          ∏ v : { v : Fin V // dest v = c },
            let readSrc (e : Fin E) (he : uE e = v.1) (b : Fin (wE e)) : Bool :=
              if h : dest (uE e) = dest (vE e) then
                intA ⟨e, ⟨(congrArg dest he).trans v.2, h.symm.trans ((congrArg dest he).trans v.2)⟩⟩ b
              else outerA ⟨e, h⟩ b
            let readDst (e : Fin E) (he : vE e = v.1) (b : Fin (wE e)) : Bool :=
              if h : dest (uE e) = dest (vE e) then
                intA ⟨e, ⟨h.trans ((congrArg dest he).trans v.2), (congrArg dest he).trans v.2⟩⟩ b
              else outerA ⟨e, h⟩ b
            tab v.1 readSrc readDst := by
  let eAssign : ((e : Fin E) → Fin (wE e) → Bool) ≃
      ((e : { e : Fin E // dest (uE e) ≠ dest (vE e) }) → Fin (wE e.1) → Bool) ×
      ((c : Fin C) → (e : { e : Fin E // dest (uE e) = c ∧ dest (vE e) = c }) → Fin (wE e.1) → Bool) :=
    { toFun := fun a => (fun e => a e.1, fun _ e => a e.1)
      invFun := fun ⟨oA, iA⟩ e b =>
        if h : dest (uE e) = dest (vE e) then
          iA (dest (uE e)) ⟨e, ⟨rfl, h.symm⟩⟩ b
        else oA ⟨e, h⟩ b
      left_inv := fun a => by funext e b; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨oA, iA⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨e, hne⟩ b; simp [hne]
        · funext c ⟨e, h1, h2⟩ b
          dsimp
          have heq : dest (uE e) = dest (vE e) := h1.trans h2.symm
          rw [dif_pos heq]
          cases h1; rfl }
  trans ∑ p : ((e : { e : Fin E // dest (uE e) ≠ dest (vE e) }) → Fin (wE e.1) → Bool) ×
      ((c : Fin C) → (e : { e : Fin E // dest (uE e) = c ∧ dest (vE e) = c }) → Fin (wE e.1) → Bool),
      ∏ v : Fin V, tab v (fun e _ b => eAssign.symm p e b) (fun e _ b => eAssign.symm p e b)
  · exact Fintype.sum_equiv eAssign _ _ fun a => by simp
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun oA _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun iA _ => ?_
    rw [← Fintype.prod_fiberwise dest (fun v => tab v
      (fun e _ b => eAssign.symm (oA, iA) e b)
      (fun e _ b => eAssign.symm (oA, iA) e b))]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun v _ => ?_
    congr 1
    · funext e he b; dsimp only [eAssign, Equiv.coe_fn_symm_mk]
      by_cases h : dest (uE e) = dest (vE e)
      · rw [dif_pos h, dif_pos h]
        have hc : dest (uE e) = c := (congrArg dest he).trans v.2
        cases hc; rfl
      · rw [dif_neg h, dif_neg h]
    · funext e he b; dsimp only [eAssign, Equiv.coe_fn_symm_mk]
      by_cases h : dest (uE e) = dest (vE e)
      · rw [dif_pos h, dif_pos h]
        have hc : dest (uE e) = c := h.trans ((congrArg dest he).trans v.2)
        cases hc; rfl
      · rw [dif_neg h, dif_neg h]

private lemma split_edges_eval
    (K : Type) [Field K] (V E : ℕ)
    (uE vE : Fin E → Fin V) (kSplit : Fin E → ℕ)
    (subW : (e : Fin E) → Fin (kSplit e) → ℕ)
    (tab : ∀ v : Fin V,
      ((e : Fin E) → uE e = v → Fin (∑ j : Fin (kSplit e), subW e j) → Bool) →
      ((e : Fin E) → vE e = v → Fin (∑ j : Fin (kSplit e), subW e j) → Bool) → K)
    (splitEquiv : ∀ e : Fin E,
      Fin (∑ j : Fin (kSplit e), subW e j) ≃ Σ j : Fin (kSplit e), Fin (subW e j)) :
    (∑ assign : (e : Fin E) → Fin (∑ j : Fin (kSplit e), subW e j) → Bool,
      ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
    ∑ assign' : (e : Fin E) → (j : Fin (kSplit e)) → Fin (subW e j) → Bool,
      ∏ v : Fin V,
        tab v
          (fun e _ b => assign' e (splitEquiv e b).1 (splitEquiv e b).2)
          (fun e _ b => assign' e (splitEquiv e b).1 (splitEquiv e b).2) := by
  let eMap : ((e : Fin E) → Fin (∑ j : Fin (kSplit e), subW e j) → Bool) ≃
      ((e : Fin E) → (j : Fin (kSplit e)) → Fin (subW e j) → Bool) :=
    { toFun := fun a e j b => a e ((splitEquiv e).symm ⟨j, b⟩)
      invFun := fun a' e b => a' e (splitEquiv e b).1 (splitEquiv e b).2
      left_inv := fun a => by funext e b; simp
      right_inv := fun a' => by
        funext e j b; dsimp
        have h := (splitEquiv e).apply_symm_apply ⟨j, b⟩
        exact congrArg (fun p : Σ j : Fin (kSplit e), Fin (subW e j) => a' e p.1 p.2) h }
  exact Fintype.sum_equiv eMap _ _ fun a => by
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1 <;> (funext e _ b; dsimp [eMap]; simp)

end SimpleOmega94.HalvingTensorEngine

open SimpleOmega94 in
theorem solution
    (k : Type) [Field k]
    (hUniqueMid : ∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
      (a b z z' : Fin d),
      0 < P.dist a b →
      P.dist a z = (1 / 2) * P.dist a b →
      P.dist z b = (1 / 2) * P.dist a b →
      P.dist a z' = (1 / 2) * P.dist a b →
      P.dist z' b = (1 / 2) * P.dist a b →
      P.dist z z' = 0)
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ((∀ (K : Type) [Field K] (ι : k →+* K) (nExt : ℕ) (N : TensorNet k nExt)
        (x : Fin nExt → Bool),
        ι (N.eval x) =
          ({ numVerts := N.numVerts
             numIntEdges := N.numIntEdges
             deg := N.deg
             wire := N.wire
             int_deg_le_two := N.int_deg_le_two
             ext_deg_le_one := N.ext_deg_le_one
             table := fun v a => ι (N.table v a) } : TensorNet K nExt).eval x) ∧
     (∀ (d u : ℕ) (T : (Fin d → Bool) → k), d ≤ 3 → 1 ≤ u →
        netVol k (tensorPowFun u T) ≤ (d + 1) * u) ∧
     (∀ u : ℕ, 1 ≤ u →
        let const0Tab : (Fin u → Bool) → k := fun x =>
          if ∀ i : Fin u, x i = false then 1 else 0
        let const1Tab : (Fin u → Bool) → k := fun x =>
          if ∀ i : Fin u, x i = true then 1 else 0
        let idWireTab : (Fin (2 * u) → Bool) → k := fun x =>
          if ∀ i : Fin u,
            x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_two))⟩ =
            x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩
          then 1 else 0
        let copy3Tab : (Fin (3 * u) → Bool) → k := fun x =>
          if ∀ i : Fin u,
            x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_succ 2))⟩ =
              x ⟨u + i.1, Nat.lt_of_lt_of_le
                (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
                (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ ∧
            x ⟨u + i.1, Nat.lt_of_lt_of_le
                (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
                (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ =
              x ⟨2 * u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (2 * u))
                (Nat.succ_mul 2 u).symm⟩
          then 1 else 0
        netVol k const0Tab ≤ 2 * u ∧
        netVol k const1Tab ≤ 2 * u ∧
        netVol k idWireTab ≤ 3 * u ∧
        netVol k copy3Tab ≤ 4 * u)) ∧
    (∃ (b_gad : ℕ) (lam : ℝ) (numGad : ℕ)
       (bundles : Fin numGad → Fin 8 → ℕ) (C_loc : ℕ),
      1 ≤ b_gad ∧ 0 < lam ∧ lam < 2 ∧ 1 ≤ numGad ∧
      (∀ γ : Fin numGad, (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_gad : ℝ)) ∧
      (∀ γ : Fin numGad,
        (∑ i : Fin 4, (bundles γ (Fin.castAdd 4 i) : ℝ)) ≤ lam * (b_gad : ℝ) ∨
        (∑ i : Fin 4, (bundles γ (Fin.natAdd 4 i) : ℝ)) ≤ lam * (b_gad : ℝ)) ∧
      ∀ (z : ℕ), 1 ≤ z →
        let E_perm : Fin 8 → Fin 6 × Fin 6 :=
          ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
        let extBits (v : Fin 6) : ℕ := if v.1 < 4 then b_gad * z else 0
        let edgeLen (γ : Fin numGad) (v : Fin 6) (e : Fin 8) : ℕ :=
          if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
        let siteArity (γ : Fin numGad) (v : Fin 6) : ℕ :=
          extBits v +
            (edgeLen γ v 0 + (edgeLen γ v 1 + (edgeLen γ v 2 + (edgeLen γ v 3 +
              (edgeLen γ v 4 + (edgeLen γ v 5 + (edgeLen γ v 6 + edgeLen γ v 7)))))))
        (∀ γ v, siteArity γ v ≤ 5 * (2 * b_gad) * z) ∧
        ∃ (gadTab : (γ : Fin numGad) → (v : Fin 6) →
            (Fin (siteArity γ v) → Bool) → k),
          (∀ γ v, netVol k (gadTab γ v) ≤ C_loc * z ^ 2) ∧
          (∀ (K : Type) [Field K] (ι : k →+* K)
            (xA xB xC xD : Fin (b_gad * z) → Bool),
            (∑ γ : Fin numGad,
              ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * z) → Bool,
                ∏ v : Fin 6,
                  let extVec : Fin (extBits v) → Bool := fun j =>
                    if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
                    else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
                    else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
                    else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
                    else false
                  let slice (e : Fin 8) : Fin (edgeLen γ v e) → Bool :=
                    if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                      fun j => wireBits e (j.cast (if_pos h))
                    else fun _ => false
                  ι (gadTab γ v
                    (Fin.append extVec
                      (Fin.append (slice 0)
                        (Fin.append (slice 1)
                          (Fin.append (slice 2)
                            (Fin.append (slice 3)
                              (Fin.append (slice 4)
                                (Fin.append (slice 5)
                                  (Fin.append (slice 6)
                                    (slice 7))))))))))) =
              if xA = xB ∧ xC = xD then (1 : K) else 0) ∧
          (∀ (K : Type) [Field K] (ι : k →+* K)
            (V E P : ℕ) (uE vE : Fin E → Fin V) (wE : Fin E → ℕ)
            (tab : ∀ v : Fin V,
              ((e : Fin E) → uE e = v → Fin (wE e) → Bool) →
              ((e : Fin E) → vE e = v → Fin (wE e) → Bool) → K)
            (pairE₁ pairE₂ : Fin P → Fin E)
            (hwP : ∀ t, wE (pairE₁ t) = b_gad * z ∧ wE (pairE₂ t) = b_gad * z),
            (∀ t, pairE₁ t ≠ pairE₂ t) →
            (∀ t₁ t₂, t₁ ≠ t₂ →
              pairE₁ t₁ ≠ pairE₁ t₂ ∧ pairE₁ t₁ ≠ pairE₂ t₂ ∧
              pairE₂ t₁ ≠ pairE₁ t₂ ∧ pairE₂ t₁ ≠ pairE₂ t₂) →
            let isPaired (e : Fin E) : Prop := ∃ t : Fin P, e = pairE₁ t ∨ e = pairE₂ t
            (∑ assign : (e : Fin E) → Fin (wE e) → Bool,
              ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
            ∑ γ : Fin P → Fin numGad,
              ∑ restA : (e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool,
                ∑ extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool,
                  ∑ intA : (t : Fin P) → (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool,
                    (∏ v : Fin V,
                      let readSrc (e : Fin E) (_ : uE e = v) (b : Fin (wE e)) : Bool :=
                        if h1 : ∃ t, e = pairE₁ t then
                          extA h1.choose 0 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
                        else if h2 : ∃ t, e = pairE₂ t then
                          extA h2.choose 2 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
                        else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
                      let readDst (e : Fin E) (_ : vE e = v) (b : Fin (wE e)) : Bool :=
                        if h1 : ∃ t, e = pairE₁ t then
                          extA h1.choose 1 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
                        else if h2 : ∃ t, e = pairE₂ t then
                          extA h2.choose 3 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
                        else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
                      tab v readSrc readDst) *
                    (∏ t : Fin P, ∏ s : Fin 6,
                      let extVec : Fin (extBits s) → Bool := fun j =>
                        if hs : s.1 < 4 then extA t ⟨s.1, hs⟩ (j.cast (if_pos hs)) else false
                      let slice (e8 : Fin 8) : Fin (edgeLen (γ t) s e8) → Bool :=
                        if h : (E_perm e8).1 = s ∨ (E_perm e8).2 = s then
                          fun j => intA t e8 (j.cast (if_pos h))
                        else fun _ => false
                      ι (gadTab (γ t) s
                        (Fin.append extVec
                          (Fin.append (slice 0)
                            (Fin.append (slice 1)
                              (Fin.append (slice 2)
                                (Fin.append (slice 3)
                                  (Fin.append (slice 4)
                                    (Fin.append (slice 5)
                                      (Fin.append (slice 6)
                                        (slice 7))))))))))))) ∧
    (∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ y w₀ : ℕ, 1 ≤ y → y ^ a ≤ w₀ →
          ∃ ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)),
            ℛ.isTrivalent ∧
            ℛ.eval = tagFun k y w₀ ∧
            (ℛ.size : ℝ) ≤ C * (2 ^ y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ ∧
            ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
              (π : Equiv.Perm (Fin (2 ^ y)))
              (inPay outPay : Fin (2 ^ y) → Fin w₀ → Fin u → Bool),
              (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
                ∏ v : Fin ℛ.numVerts,
                  ι (tensorPowFun u (ℛ.table v) fun p =>
                    let pr := finProdFinEquiv.symm p
                    match ℛ.wire v pr.2 with
                    | Sum.inl ie => intA ie pr.1
                    | Sum.inr extBit =>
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
                                  (Nat.add_assoc y w₀ w₀).symm))⟩ pr.1)) =
                if ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀) (q : Fin u),
                    outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0) ∧
    (∀ (K : Type) [Field K] (V E C : ℕ)
      (uE vE : Fin E → Fin V) (wE : Fin E → ℕ)
      (tab : ∀ v : Fin V,
        ((e : Fin E) → uE e = v → Fin (wE e) → Bool) →
        ((e : Fin E) → vE e = v → Fin (wE e) → Bool) → K)
      (dest : Fin V → Fin C),
      (∑ assign : (e : Fin E) → Fin (wE e) → Bool,
        ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
      ∑ outerA : (e : { e : Fin E // dest (uE e) ≠ dest (vE e) }) → Fin (wE e.1) → Bool,
        ∏ c : Fin C,
          ∑ intA : (e : { e : Fin E // dest (uE e) = c ∧ dest (vE e) = c }) → Fin (wE e.1) → Bool,
            ∏ v : { v : Fin V // dest v = c },
              let readSrc (e : Fin E) (he : uE e = v.1) (b : Fin (wE e)) : Bool :=
                if h : dest (uE e) = dest (vE e) then
                  intA ⟨e, ⟨(congrArg dest he).trans v.2, h.symm.trans ((congrArg dest he).trans v.2)⟩⟩ b
                else outerA ⟨e, h⟩ b
              let readDst (e : Fin E) (he : vE e = v.1) (b : Fin (wE e)) : Bool :=
                if h : dest (uE e) = dest (vE e) then
                  intA ⟨e, ⟨h.trans ((congrArg dest he).trans v.2), (congrArg dest he).trans v.2⟩⟩ b
                else outerA ⟨e, h⟩ b
              tab v.1 readSrc readDst) ∧
    (∀ (K : Type) [Field K] (V E : ℕ)
      (uE vE : Fin E → Fin V) (kSplit : Fin E → ℕ)
      (subW : (e : Fin E) → Fin (kSplit e) → ℕ)
      (tab : ∀ v : Fin V,
        ((e : Fin E) → uE e = v → Fin (∑ j : Fin (kSplit e), subW e j) → Bool) →
        ((e : Fin E) → vE e = v → Fin (∑ j : Fin (kSplit e), subW e j) → Bool) → K)
      (splitEquiv : ∀ e : Fin E,
        Fin (∑ j : Fin (kSplit e), subW e j) ≃ Σ j : Fin (kSplit e), Fin (subW e j)),
      (∑ assign : (e : Fin E) → Fin (∑ j : Fin (kSplit e), subW e j) → Bool,
        ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
      ∑ assign' : (e : Fin E) → (j : Fin (kSplit e)) → Fin (subW e j) → Bool,
        ∏ v : Fin V,
          tab v
            (fun e _ b => assign' e (splitEquiv e b).1 (splitEquiv e b).2)
            (fun e _ b => assign' e (splitEquiv e b).1 (splitEquiv e b).2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact fun K _ ι nExt N x => HalvingTensorEngine.tensorNet_baseChange ι nExt N x
  · exact fun d u T hd hu => HalvingTensorEngine.netVol_tensorPowFun_le d u T hd hu
  · intro u _hu
    exact ⟨HalvingTensorEngine.netVol_const_le u false,
           HalvingTensorEngine.netVol_const_le u true,
           HalvingTensorEngine.netVol_idWire_le u,
           HalvingTensorEngine.netVol_copy3_le u⟩
  · obtain ⟨b_gad, lam, numGad, bundles, C_loc, hb_pos, hlam_pos, hlam_lt, hnumGad_pos,
        hsum, hrowcol, hmain⟩ := six_sites_gadget k hUniqueMid
    refine ⟨b_gad, lam, numGad, bundles, C_loc, hb_pos, hlam_pos, hlam_lt, hnumGad_pos,
        hsum, hrowcol, fun z hz => ?_⟩
    obtain ⟨locTab, hloc_eval, hloc_vol⟩ := hmain z hz
    refine ⟨fun γ v => HalvingTensorEngine.six_sites_siteArity_le hlam_lt hsum z γ v,
      locTab, hloc_vol, ?_, ?_⟩
    · intro K _ ι xA xB xC xD
      have h := congrArg ι (hloc_eval xA xB xC xD)
      simp only [map_sum, map_prod] at h
      rw [h]; split_ifs <;> simp
    · intro K _ ι V E P uE vE wE tab pairE₁ pairE₂ hwP hne_self hne_pair
      have hgad : ∀ (xA xB xC xD : Fin (b_gad * z) → Bool),
          (∑ γ : Fin numGad,
            ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * z) → Bool,
              ∏ v : Fin 6,
                let E_perm : Fin 8 → Fin 6 × Fin 6 :=
                  ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
                let extBits (v : Fin 6) : ℕ := if v.1 < 4 then b_gad * z else 0
                let edgeLen (γ : Fin numGad) (v : Fin 6) (e : Fin 8) : ℕ :=
                  if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
                let extVec : Fin (extBits v) → Bool := fun j =>
                  if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
                  else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
                  else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
                  else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
                  else false
                let slice (e : Fin 8) : Fin (edgeLen γ v e) → Bool :=
                  if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                    fun j => wireBits e (j.cast (if_pos h))
                  else fun _ => false
                ι (locTab γ v
                  (Fin.append extVec
                    (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                      (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                        (Fin.append (slice 6) (slice 7))))))))))) =
            if xA = xB ∧ xC = xD then (1 : K) else 0 := by
        intro xA xB xC xD
        have h := congrArg ι (hloc_eval xA xB xC xD)
        simp only [map_sum, map_prod] at h
        rw [h]; split_ifs <;> simp
      exact HalvingTensorEngine.parallel_six_sites_subst ι
        ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
        (fun v => if v.1 < 4 then b_gad * z else 0)
        (fun γ v e => if ((![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)] : Fin 8 → Fin 6 × Fin 6) e).1 = v ∨
            ((![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)] : Fin 8 → Fin 6 × Fin 6) e).2 = v then bundles γ e * z else 0)
        _ (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) locTab hgad
        V E P uE vE wE tab pairE₁ pairE₂ hwP hne_self hne_pair
  · exact fun ζ hζ => HalvingTensorEngine.rotor_extraction_and_perm hWide ζ hζ
  · exact fun K _ V E C uE vE wE tab dest =>
      HalvingTensorEngine.contract_partition K V E C uE vE wE tab dest
  · exact fun K _ V E uE vE kSplit subW tab splitEquiv =>
      HalvingTensorEngine.split_edges_eval K V E uE vE kSplit subW tab splitEquiv
