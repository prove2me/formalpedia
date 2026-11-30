-- Prove2me | solution 1 for GlobalTheory.FlagPoly.shF_totF_pSum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:29:35.775059+00:00
-- url     : https://prove2.me/submissions/2efd0c80-1036-4628-aa1b-c99ac03876db

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSum
import Theorems.hex_20.hex_69.Thm_GlobalTheory_FlagPoly_degFl_sum_pderiv_pSum_mul
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul
import Theorems.hex_17.hex_8e.Thm_Formalism_DegreeFormula_degreePowerSumMulEqZero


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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j k : ℕ) (Q : Pol ι N) (τ σ : ι), 1 ≤ k → shF j τ (pSum σ k * Q) = (if τ = σ then (k : ℝ) * degFl ι N (pLow j τ (k - 1) * Q) else 0) ∧ totF τ (pSum σ k * Q) = (if τ = σ ∧ k = 1 then (N : ℝ) * degFl ι N Q else 0) := by
  intro ι _ _ N j k Q τ σ hk
  refine ⟨degFl_sum_pderiv_pSum_mul _ k Q τ σ hk, ?_⟩
  unfold totF
  rw [degFl_sum_pderiv_pSum_mul _ k Q τ σ hk]
  by_cases h : τ = σ
  · by_cases h1 : k = 1
    · subst h1
      rw [if_pos h, if_pos ⟨h, rfl⟩]
      have : (∑ i : Fin N, (X (τ, i) : Pol ι N) ^ (1 - 1)) = C (N : ℝ) := by simp
      rw [this, PPowSum.degFl_C_mul]
      simp
    · rw [if_pos h, if_neg (fun hh => h1 hh.2),
        degreePowerSumMulEqZero ι N τ (k - 1) Q (by omega), mul_zero]
  · rw [if_neg h, if_neg (fun hh => h hh.1)]
end GlobalTheory.FlagPoly
