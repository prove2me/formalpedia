-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JSqIntGlue.posIdele_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:02:27.356413+00:00
-- url     : https://prove2.me/submissions/ebcb6632-217d-475a-bd50-61ef3e9ab809

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover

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
theorem _root_.solution {a b : ℝ} (h : a = b) (ha : 0 < a) (hb : 0 < b) :
    GroundTheory.Automorphic.Reduction.posIdele (K := K) a ha = GroundTheory.Automorphic.Reduction.posIdele (K := K) b hb := by
  subst h; rfl
end PositivityTheory.Rg.Rs.JSqIntGlue
