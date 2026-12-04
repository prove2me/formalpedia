-- Prove2me | solution 2 for GlobalTheory.T.exists_morphism_of_stalk_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:30:08.359569+00:00
-- url     : https://prove2.me/submissions/33376265-1f67-4ba7-9af2-823d2ba1cf55

import Mathlib
import Definitions.hex_0e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMorphismOfStalkMaps
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_86.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMorphismOfStalkMapsStatement
import Theorems.hex_d1.hex_cf.Thm_GlobalTheory_GlueStalk_exists_glue_of_stalks
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B T S : Scheme.{0}) (t : T ⟶ B) (s : S ⟶ B) (h : ∀ x : T, Spec (T.presheaf.stalk x) ⟶ S), LocallyOfFiniteType s → IsSeparated s → IsLocallyNoetherian T → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme T → (∀ x, h x ≫ s = T.fromSpecStalk x ≫ t) → (∀ (x ξ : T) (e : ξ ⤳ x), (∀ y, y ⤳ ξ → y = ξ) → Spec.map (T.presheaf.stalkSpecializes e) ≫ h x = h ξ) → ∃ g : T ⟶ S, ∀ x, T.fromSpecStalk x ≫ g = h x := by
  first | exact @GlobalTheory.GlueStalk.exists_glue_of_stalks | exact GlobalTheory.GlueStalk.exists_glue_of_stalks | (intros; apply GlobalTheory.GlueStalk.exists_glue_of_stalks <;> assumption)
end _root_.GlobalTheory.T
