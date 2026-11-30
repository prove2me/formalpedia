-- Prove2me | solution 1 for P2M_GlobalTheory_MomOne_TransNorm_bd_eval__95e671f3549a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:55:44.767136+00:00
-- url     : https://prove2.me/submissions/99aa6f8f-be82-4309-b7ca-f796b87e1a86

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
import Definitions.hex_c6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeriesStatement
import Definitions.hex_5f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEllipticFunctionMulProdEqXyStatement
import Definitions.hex_24.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartHatCoeffBoundsStatement
import Definitions.hex_86.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesTranslateNormLe
import Theorems.hex_f5.hex_83.Thm_GlobalTheory_MomOne_TransNorm_bd_mul_one
import Theorems.hex_03.hex_70.Thm_GlobalTheory_MomOne_TransNorm_bd_C
import Theorems.hex_5e.hex_e1.Thm_GlobalTheory_MomOne_TransNorm_bd_pow
import Theorems.hex_f8.hex_2e.Thm_GlobalTheory_MomOne_TransNorm_bd_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TransNorm
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.TransNorm
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) (p : Polynomial ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ i ≤ p.natDegree, ‖ι (p.coeff i)‖ ≤ B) {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) :
    Bd B (p.eval₂ ((C : ℂ_[q] →+* ℂ_[q]⟦X⟧).comp (ι : ℂ →+* ℂ_[q])) f) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine bd_sum _ _ hB fun i hi => bd_mul_one (bd_C ?_) (bd_pow hf i)
  exact hp i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
end GlobalTheory.MomOne.TransNorm
