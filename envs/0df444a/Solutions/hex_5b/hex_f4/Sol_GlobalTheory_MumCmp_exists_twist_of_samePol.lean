-- Prove2me | solution 1 for GlobalTheory.MumCmp.exists_twist_of_samePol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:08:00.814366+00:00
-- url     : https://prove2.me/submissions/5c0551b5-6b11-474c-8e86-4463789d6f63

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoRefinementsSamePolarisedStatement
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateOfMumfordBundleMatchStatement
import Definitions.hex_da.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointTorusExtensionTranslateStatement
import Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionTwistOfSamePolarisedData
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_T_exists_iso_refinements_same_polarised
import Theorems.hex_04.hex_b5.Thm_GlobalTheory_T_exists_order_two_point_torus_extension_translate
import Theorems.hex_e5.hex_7a.Thm_GlobalTheory_T_exists_translate_of_mumfordBundle_match
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.MumCmp
namespace GlobalTheory.MumCmp
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D₀ D : DegData R (maximalIdeal R)), SamePol D₀.toPre D.toPre → ∃ g : GtPt D.toPre (𝟙_ (Over (Sp R))), (∃ z : GtPt D.toPre (𝟙_ (Over (Sp R))), z.IsZero ∧ GtPt.IsAdd g g z) ∧ GlobalTheory.MumCmp.IsTwist D₀.toPre D.toPre g := by
  intro R _ _ _ hR D₀ D hS
  obtain ⟨β, xe, hβ, hc, wΛ, hwΛ, hτ⟩ := GlobalTheory.T.exists_iso_refinements_same_polarised R D₀.toPre D.toPre hS
  haveI : IsNoetherianRing R := hR.1.1
  obtain ⟨b, hb, w, hw⟩ := GlobalTheory.T.exists_translate_of_mumfordBundle_match R D₀.toPre D.toPre β hβ ⟨wΛ, hwΛ⟩
  obtain ⟨g, -, h2, ht⟩ := GlobalTheory.T.exists_order_two_point_torus_extension_translate R hR D₀ D β xe hβ hc wΛ hwΛ hτ b hb w hw
  exact ⟨g, h2, ht⟩
end GlobalTheory.MumCmp
