-- Prove2me | solution 1 for GlobalTheory.Mean4.sum_setB_le_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:06:04.375773+00:00
-- url     : https://prove2.me/submissions/485bd860-d8aa-4ebe-bac7-f5cb7c07bafc

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NewPrimesSetDescription
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_a0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersectionStatement
import Definitions.hex_0a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLinearCoefficient
import Theorems.hex_e4.hex_9e.Thm_Formalism_BasicNotions_Host_sum_log_div_le_of_bad
import Theorems.hex_f9.hex_e9.Thm_GlobalTheory_Mean4_setB_newP_facts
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
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (B₀ : ℝ) (hB : 48 ≤ B₀) (hF : FewBad Y) :
    ∑ p ∈ setB Y B₀, (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) ≤ 3 * Real.log B₀ + 1 + Real.log D.host.rdE / 12 := by
  have hpr := (GlobalTheory.Mean4.setB_newP_facts D Y B₀ B₀ (by linarith)).2.1
  have hfl : 48 ≤ ⌊B₀⌋₊ := Nat.le_floor (by exact_mod_cast hB)
  have hM := D.host.sum_log_div_le_of_bad ⌊B₀⌋₊ Y.lev (setB Y B₀) (by omega) (by unfold FewBad at hF; omega) hpr
    fun p h1 h2 => by
      rw [setB, Finset.mem_union] at h1
      rcases h1 with h | h
      · rw [Finset.mem_filter, Finset.mem_range] at h
        omega
      · exact h
  have h0 := D.host.log_rdE_nonneg'
  have h48 : 4 * Real.log D.host.rdE / (⌊B₀⌋₊ : ℝ) ≤ 4 * Real.log D.host.rdE / 48 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by exact_mod_cast hfl)
  have hlog : Real.log (⌊B₀⌋₊ : ℝ) ≤ Real.log B₀ :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊B₀⌋₊)) (Nat.floor_le (by linarith))
  have hle : ∑ p ∈ setB Y B₀, (p : ℝ) * Real.log p / ((p : ℝ) ^ 2 - 1) ≤
      ∑ p ∈ setB Y B₀, Real.log p / ((p : ℝ) - 1) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hpr p hp).two_le
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    have : 0 ≤ Real.log p * ((p : ℝ) - 1) := mul_nonneg hl (by linarith)
    nlinarith
  linarith
end GlobalTheory.Mean4
