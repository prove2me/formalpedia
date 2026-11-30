-- Prove2me | solution 1 for GlobalTheory.GoodPoint.sec_eq_zero_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:30:36.581798+00:00
-- url     : https://prove2.me/submissions/055af64d-cd3e-4f08-b302-a049e17d0cfe

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_FunDescent_app_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {X Y W S₀ : Scheme.{0}} {L : LB W} {K : Type} [Fintype K]
namespace GlobalTheory.GoodPoint
theorem _root_.solution (hL : L.IsLB) {φ : K → (Y ⟶ W)} {ε : K → ℤ} (π : X ⟶ Y) [Flat π] [Surjective π]
    (s : LB.Sec (LB.LinComb L φ ε)) (h : ∀ y J, Good L y J → sval s π y J = 0) (j : K → L.ι) : s.f j = 0 := by
  refine GlobalTheory.FunDescent.app_injective π (LB.wchart L φ j) (fn_ext fun y hy => ?_)
  choose I hI using fun χ : X ⟶ W => exists_chart hL (χ y)
  refine (gs_pull (𝟙 X) π y _ hy _).trans (Eq.trans ?_ (gs_pull (𝟙 X) π y _ hy _).symm)
  rw [Category.id_comp]
  refine (sec_trans s π y hy (Good.mem hI φ π)).trans ?_
  exact ((congrArg _ (h y I hI)).trans (mul_zero _)).trans (gs_zero π y _).symm
end GlobalTheory.GoodPoint
