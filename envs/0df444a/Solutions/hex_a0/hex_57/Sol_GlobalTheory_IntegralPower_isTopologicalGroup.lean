-- Prove2me | solution 1 for GlobalTheory.IntegralPower.isTopologicalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:08:08.902227+00:00
-- url     : https://prove2.me/submissions/d9887c56-447d-4667-99fa-21dfc9de43d1

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowPointIntegralPadicGroupScheme
import Theorems.hex_44.hex_02.Thm_GlobalTheory_IntegralPower_continuous_comp_over
import Theorems.hex_81.hex_f9.Thm_GlobalTheory_IntegralPower_continuous_lift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Topology Filter GlobalTheory.Points
open GlobalTheory GlobalTheory.IntegralPower
variable {C : Type} [CommRing C] [TopologicalSpace C] {S : Scheme.{0}} (t : Sp C ⟶ S)
attribute [local instance] ptTopology
variable [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
namespace GlobalTheory.IntegralPower
theorem _root_.solution (G : Over S) [GrpObj G] : IsTopologicalGroup (Over.mk t ⟶ G) where
  continuous_mul := (continuous_comp_over t (μ[G])).comp (continuous_lift t G G)
  continuous_inv := continuous_comp_over t (GrpObj.inv (X := G))
end GlobalTheory.IntegralPower
