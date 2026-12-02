-- Prove2me | solution 1 for GlobalTheory.SW.CharLink.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:27:13.995906+00:00
-- url     : https://prove2.me/submissions/301d2f33-8a9c-4aeb-8308-fa58f84d22a3

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.CharLink
noncomputable section
variable {n g : ℕ}
namespace GlobalTheory.SW.CharLink
theorem _root_.solution (a : Fin n → Fin g → ℚ) :
    ∃ R : ℕ, 0 < R ∧ ∀ k i, ∃ z : ℤ, (z : ℚ) = R * a k i := by
  refine ⟨∏ p : Fin n × Fin g, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    fun k i => ?_⟩
  obtain ⟨c, hc⟩ : (a k i).den ∣ ∏ p : Fin n × Fin g, (a p.1 p.2).den :=
    Finset.dvd_prod_of_mem (fun p : Fin n × Fin g => (a p.1 p.2).den) (Finset.mem_univ (k, i))
  refine ⟨c * (a k i).num, ?_⟩
  rw [hc]
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring
end GlobalTheory.SW.CharLink
