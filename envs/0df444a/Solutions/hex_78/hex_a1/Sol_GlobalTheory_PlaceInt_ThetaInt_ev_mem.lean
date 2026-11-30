-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ThetaInt.ev_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:46.112596+00:00
-- url     : https://prove2.me/submissions/2bf23bd0-a0dc-4a89-8910-7b270a74d51e

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_f4.hex_00.Thm_GlobalTheory_PlaceInt_ThetaInt_constantCoeff_baseChange_eq_zero
import Theorems.hex_86.hex_35.Thm_GlobalTheory_PlaceInt_ThetaInt_toK_ev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_55.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev
import Theorems.hex_87.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_expS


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
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ThetaInt
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
namespace GlobalTheory.PlaceInt.ThetaInt
theorem _root_.solution (hi : Function.Injective (algebraMap V K)) {m n : ℕ} (b : Fin m → Pt V n d) (hb : ∀ j, GP (b j))
    {g : PS K m d} (hg : g ∈ intExp V d K hi m) : ev (fun j => mp K (b j)) g ∈ intExp V d K hi n := by
  obtain ⟨hg0, u, hu⟩ := hg
  have hmb : ∀ j, GP (mp K (b j)) := fun j => constantCoeff_baseChange_eq_zero K (hb j)
  refine ⟨gt_const_ev _ hmb g hg0, ev b u, ?_⟩
  rw [toK_ev K b hb, hu, gt_ev_expS _ hmb g hg0]
end GlobalTheory.PlaceInt.ThetaInt
