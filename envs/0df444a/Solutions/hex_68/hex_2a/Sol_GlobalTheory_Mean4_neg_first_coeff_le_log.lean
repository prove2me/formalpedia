-- Prove2me | solution 1 for GlobalTheory.Mean4.neg_first_coeff_le_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:27.170187+00:00
-- url     : https://prove2.me/submissions/6b93dbc9-6937-4650-b32f-16f8e2178cf9

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescription
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_a0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersectionStatement
import Definitions.hex_0a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLinearCoefficient
import Theorems.hex_b5.hex_ca.Thm_GlobalTheory_Mean4_sum_setB_le_log
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f9.hex_e9.Thm_GlobalTheory_Mean4_setB_newP_facts
import Theorems.hex_1e.hex_11.Thm_GlobalTheory_T_test_class_self_intersection
import Theorems.hex_43.hex_db.Thm_P2M_Formalism_BasicNotions_Host_log_rdE_nonneg__a0bafc7c245d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), ∀ B₀ a b : ℝ, 48 ≤ B₀ → 0 < Y.vol → Propor Y → FewBad Y → TestVal Φ hh r → ExactAt Φ hh B₀ a b → -a ≤ C * (Real.log B₀ + Real.log D.host.rdE) := by
  intro r
  refine ⟨|r| + 5, by positivity, ?_⟩
  intro D Y Φ hh B₀ a b hB hV hP hF hT hE
  obtain ⟨hc, hcomb, hI, hsh, htot, hrest⟩ := GlobalTheory.T.test_class_self_intersection D Y hP
  have hlim := hE _ hc
  rw [hcomb, hsh, htot, hT B₀ (by linarith)] at hlim
  have hneg : 2 * testI Y * Y.vol < 0 := by nlinarith
  have hle := le_of_tendsto' hlim (b := 0) (fun n => by
    refine Finset.sum_nonpos fun p hp => ?_
    have hp' := ((GlobalTheory.Mean4.setB_newP_facts D Y B₀ n (by linarith)).2.2.1 p).1 hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.1.two_le
    rw [hrest p hp'.1.two_le]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le
      (div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)))
  have hS := sum_setB_le_log D Y B₀ hB hF
  set S := ∑ p ∈ setB Y B₀, (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1)
  have key : 0 ≤ a - (r - 1 / 2 - S) := by
    by_contra h
    rw [not_le] at h
    have := mul_pos_of_neg_of_neg hneg h
    nlinarith
  have h1 : 1 ≤ Real.log B₀ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h2 : -r ≤ |r| := neg_le_abs r
  have h3 : |r| ≤ |r| * Real.log B₀ := le_mul_of_one_le_right (abs_nonneg r) h1
  have h4 := mul_nonneg (abs_nonneg r) D.host.log_rdE_nonneg'
  have h5 := D.host.log_rdE_nonneg'
  nlinarith
end GlobalTheory.Mean4
