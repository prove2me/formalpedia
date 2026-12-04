-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JSqIntGlue.tor_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:17:26.721231+00:00
-- url     : https://prove2.me/submissions/73ca1d04-9986-4225-b6d4-1822d8103be3

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Theorems.hex_6f.hex_76.Thm_PositivityTheory_Rg_Rs_JSqIntGlue_posIdele_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_99.hex_c4.Thm_GroundTheory_Automorphic_Reduction_posIdele_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary
open scoped Pointwise ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JSqIntGlue
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.Rg.Rs.JSqIntGlue
theorem _root_.solution (x y : Fin n → ℝ) : An.tor K (x + y) = An.tor K x * An.tor K y := by
  unfold An.tor
  rw [← map_mul]
  congr 1
  funext i
  rw [Pi.mul_apply, GroundTheory.Automorphic.Reduction.posIdele_mul]
  exact posIdele_congr (by rw [Pi.add_apply, Real.exp_add]) _ _
end PositivityTheory.Rg.Rs.JSqIntGlue
