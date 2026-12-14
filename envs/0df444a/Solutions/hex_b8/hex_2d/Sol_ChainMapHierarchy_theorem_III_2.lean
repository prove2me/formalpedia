-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:53:08.456563+00:00
-- url     : https://prove2.me/submissions/bfc6ba4f-e6ec-4d67-a87f-27a477ed1c75

import Mathlib
import Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_b82d929d

lemma zCheck_apply (C : F2Complex) (p : C.ι) (e : C.Qubit) :
    C.toQ (C.bdMap (C.basisVec p)) e = C.bd e.1 p := by
  simp [BasedComplex.toQ, BasedComplex.bdMap, BasedComplex.basisVec]

lemma xCheck_apply (C : F2Complex) (v : C.ι) (e : C.Qubit) :
    C.toQ (C.cobdMap (C.basisVec v)) e = C.bd v e.1 := by
  simp [BasedComplex.toQ, BasedComplex.cobdMap, BasedComplex.basisVec]

lemma dot_add_right {Q : Type} [Fintype Q] (b s t : Q → ZMod 2) :
    dot b (s + t) = dot b s + dot b t := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma zOp_xOp_comm (C : F2Complex) (z x : C.Qubit → ZMod 2) (h : dot z x = 0) :
    zOp z * xOp x = xOp x * zOp z := by
  ext s t
  rw [zOp, Matrix.diagonal_mul, Matrix.mul_diagonal, xOp]
  simp only [Matrix.of_apply]
  by_cases hst : s = t + x
  · subst hst
    rw [dot_add_right, h, add_zero]
    simp
  · simp [hst]

lemma dot_checks (C : F2Complex) (hC : C.IsChainComplex) (p v : C.ι) (hv : C.deg v = -1) :
    dot (C.toQ (C.bdMap (C.basisVec p))) (C.toQ (C.cobdMap (C.basisVec v))) = 0 := by
  have hbd : (C.bd * C.bd) v p = 0 := by rw [hC.2]; rfl
  rw [Matrix.mul_apply] at hbd
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => C.deg e = 0)
    (fun e => C.bd v e * C.bd e p)] at hbd
  have h2 : ∑ i : {e : C.ι // ¬ C.deg e = 0}, C.bd v i.1 * C.bd i.1 p = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have : C.bd v i.1 = 0 := by
      by_contra hne
      have := hC.1 v i.1 hne
      apply i.2
      omega
    rw [this, zero_mul]
  rw [h2, add_zero] at hbd
  simp only [dot, zCheck_apply, xCheck_apply]
  rw [← hbd]
  apply Finset.sum_congr rfl
  intro e _
  ring

end P2M_b82d929d

open P2M_b82d929d in
theorem solution (C : F2Complex) (hC : C.IsChainComplex) :
    (∀ z ∈ C.zChecks, ∀ x ∈ C.xChecks, zOp z * xOp x = xOp x * zOp z) ∧
    ∀ w : ℕ, C.IsSparse w →
      (∀ z ∈ C.zChecks, (Finset.univ.filter fun e => z e ≠ 0).card ≤ w) ∧
      (∀ x ∈ C.xChecks, (Finset.univ.filter fun e => x e ≠ 0).card ≤ w) ∧
      (∀ e : C.Qubit,
        (Finset.univ.filter fun p : C.ι => C.deg p = 1 ∧ C.bd e.1 p ≠ 0).card +
          (Finset.univ.filter fun v : C.ι => C.deg v = -1 ∧ C.bd v e.1 ≠ 0).card ≤ 2 * w) := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨p, _, rfl⟩ x ⟨v, hv, rfl⟩
    exact zOp_xOp_comm C _ _ (dot_checks C hC p v hv)
  · intro w hS
    refine ⟨?_, ?_, ?_⟩
    · rintro z ⟨p, _, rfl⟩
      simp only [zCheck_apply]
      refine le_trans ?_ (hS.2 p)
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
        exact he
      · intro a _ b _ hab
        exact Subtype.ext hab
    · rintro x ⟨v, _, rfl⟩
      simp only [xCheck_apply]
      refine le_trans ?_ (hS.1 v)
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
        exact he
      · intro a _ b _ hab
        exact Subtype.ext hab
    · intro e
      have h1 : (Finset.univ.filter fun p : C.ι => C.deg p = 1 ∧ C.bd e.1 p ≠ 0).card ≤ w := by
        refine le_trans (Finset.card_le_card ?_) (hS.1 e.1)
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.2
      have h2 : (Finset.univ.filter fun v : C.ι => C.deg v = -1 ∧ C.bd v e.1 ≠ 0).card ≤ w := by
        refine le_trans (Finset.card_le_card ?_) (hS.2 e.1)
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.2
      omega
