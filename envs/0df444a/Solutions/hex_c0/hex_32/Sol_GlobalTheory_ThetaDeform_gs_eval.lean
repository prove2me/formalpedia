-- Prove2me | solution 1 for GlobalTheory.ThetaDeform.gs_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:50:47.362051+00:00
-- url     : https://prove2.me/submissions/df689d3a-d0f5-4cff-b4ee-de7a58482cff

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Theorems.hex_ae.hex_10.Thm_GlobalTheory_ThetaDeform_germAt_eq
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open MvPolynomial
variable {X : Scheme.{0}} {R : Type} [CommRing R] {H : LB X} {m : ℕ}
namespace GlobalTheory
namespace ThetaDeform
theorem _root_.solution (f : X ⟶ Sp R) (y : X) (U : X.Opens) (h : y ∈ U) (x : Fin (m + 1) → Γ(X, U))
    (F : MvPolynomial (Fin (m + 1)) R) : gs (𝟙 X) y U (eval₂Hom (AbLaw.cst f U) x F) =
      eval₂ ((ThetaDeform.germAt y ⊤ (TopologicalSpace.Opens.mem_top y)).comp (AbLaw.cst f ⊤)) (fun j => gs (𝟙 X) y U (x j)) F := by
  rw [← ThetaDeform.germAt_eq y U h, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, ThetaDeform.germAt_eq, ThetaDeform.germAt_eq,
      ← AbLaw.rs_cst f (le_top : U ≤ ⊤) a, gs_res _ y _ h]
  · ext j
    exact ThetaDeform.germAt_eq y U h _
end ThetaDeform
end GlobalTheory
