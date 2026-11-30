-- Prove2me | solution 1 for GlobalTheory.FlagPoly.exists_dual_pLow_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:48.302801+00:00
-- url     : https://prove2.me/submissions/fcb66283-56a3-4360-a430-6c84cde6c57a

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_11.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOne
import Theorems.hex_e3.hex_57.Thm_GlobalTheory_FlagPoly_degFl_monomial_staircase
import Theorems.hex_34.hex_35.Thm_GlobalTheory_FlagPoly_degFl_monomial_eq_zero_of_repeat
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul
import Theorems.hex_68.hex_51.Thm_Formalism_DegreeFormula_PPowSum_degFl_sum
import Theorems.hex_b2.hex_4f.Thm_Formalism_DegreeFormula_PPowSum_degree_permExp
import Theorems.hex_4d.hex_2e.Thm_Formalism_DegreeFormula_PPowSum_permExp_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (τ : ι), 1 ≤ j → j < N →
    ∃ Q : Pol ι N, Q.IsHomogeneous (dimFl ι N - 1) ∧ degFl ι N (pLow j τ 1 * Q) = 1 := by
  intro ι _ _ N j τ h1 hN
  set a : Fin N := ⟨j - 1, by omega⟩ with ha
  set b : Fin N := ⟨j, hN⟩ with hb
  set δ := permExp (fun _ : ι => (1 : Equiv.Perm (Fin N))) with hδ
  set m : (ι × Fin N) →₀ ℕ := δ - Finsupp.single (τ, a) 1 with hm
  have hδa : δ (τ, a) = N - j := by
    simp only [hδ, PPowSum.permExp_apply, ha, Equiv.Perm.coe_one, id]; omega
  have hδb : δ (τ, b) = N - 1 - j := by
    simp only [hδ, PPowSum.permExp_apply, hb, Equiv.Perm.coe_one, id]
  have hab : a ≠ b := by
    intro h; have := congrArg Fin.val h; simp only [ha, hb] at this; omega
  have hle : Finsupp.single (τ, a) 1 ≤ δ := by
    rw [Finsupp.single_le_iff, hδa]; omega
  have hadd : Finsupp.single (τ, a) 1 + m = δ := by
    rw [hm]; exact add_tsub_cancel_of_le hle
  have hdeg : m.degree = dimFl ι N - 1 := by
    have := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single, hδ, PPowSum.degree_permExp] at this
    omega
  refine ⟨C ((-1 : ℝ) ^ dimFl ι N) * monomial m 1, ?_, ?_⟩
  · have := (isHomogeneous_C (ι × Fin N) ((-1 : ℝ) ^ dimFl ι N)).mul
      (isHomogeneous_monomial (1 : ℝ) hdeg)
    rwa [zero_add] at this
  · rw [mul_left_comm, PPowSum.degFl_C_mul, pLow, Finset.sum_mul, PPowSum.degFl_sum,
      Finset.sum_eq_single a]
    · rw [X_pow_eq_monomial, monomial_mul, hadd, one_mul, hδ, degFl_monomial_staircase,
        ← pow_add, ← two_mul, pow_mul]
      simp
    · intro i hi hia
      rw [X_pow_eq_monomial, monomial_mul, one_mul]
      have hij : (i : ℕ) < j := (Finset.mem_filter.mp hi).2
      have hib : i ≠ b := by
        intro h; rw [h] at hij; simp [hb] at hij
      refine degFl_monomial_eq_zero_of_repeat _ τ a b hab ?_
      simp only [hm, Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
        Prod.mk.injEq, true_and, if_neg hia, if_neg hib, if_neg hab, if_true, hδa, hδb]
      omega
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [ha]; omega⟩) h
end GlobalTheory.FlagPoly
