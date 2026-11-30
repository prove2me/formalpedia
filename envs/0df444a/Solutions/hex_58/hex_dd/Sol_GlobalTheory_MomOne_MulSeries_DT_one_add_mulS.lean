-- Prove2me | solution 1 for GlobalTheory.MomOne.MulSeries.DT_one_add_mulS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:45.811269+00:00
-- url     : https://prove2.me/submissions/e37e3d76-9740-4248-95ea-8ab7b6c532ac

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_MomOne_MulSeries_zc_eq
import Theorems.hex_19.hex_2a.Thm_GlobalTheory_MomOne_MulSeries_coeff_DT
import Theorems.hex_6e.hex_5d.Thm_GlobalTheory_MomOne_MulSeries_coeff_one_add_mulS
import Theorems.hex_75.hex_30.Thm_GlobalTheory_MomOne_MulSeries_choose_step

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulSeries
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.MulSeries
theorem _root_.solution (a : ℤ_[q]) :
    DT (1 + mulS a : ℂ_[q]⟦X⟧) = C (zc a) * (1 + mulS a) := by
  ext n
  rw [coeff_DT, coeff_C_mul, coeff_one_add_mulS, coeff_one_add_mulS, zc_eq]
  have := congrArg zcHom (choose_step a n)
  simpa using this
end GlobalTheory.MomOne.MulSeries
