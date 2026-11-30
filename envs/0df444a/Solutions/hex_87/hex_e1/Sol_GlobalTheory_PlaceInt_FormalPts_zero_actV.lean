-- Prove2me | solution 1 for GlobalTheory.PlaceInt.FormalPts.zero_actV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:57:13.581977+00:00
-- url     : https://prove2.me/submissions/182770d0-1663-473c-87dc-b97efdebdffc

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AddCharMemValuationSubring
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_24.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModule
import Theorems.hex_ec.hex_c3.Thm_GlobalTheory_PlaceInt_FormalPts_small_one
import Theorems.hex_84.hex_2a.Thm_GlobalTheory_PlaceInt_FormalPts_subPt_zero
import Theorems.hex_65.hex_d2.Thm_GlobalTheory_FourierChainCompare_act_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.FormalPts
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {d : ℕ}
variable [IsAdicComplete (maximalIdeal V) V] [CharZero V]
variable (G : FGLaw V d) {n : ℕ}
variable {O : Type} [CommRing O] {G} (A : OAct O G)
namespace GlobalTheory.PlaceInt.FormalPts
theorem _root_.solution {x : Pt V n d} (hx : SmallPt x) : compV (A.act 0) x = 0 := by
  show subPt ![x] (A.act 0) = 0
  rw [GlobalTheory.FourierChainCompare.act_zero A]
  exact subPt_zero _ (small_one hx)
end GlobalTheory.PlaceInt.FormalPts
