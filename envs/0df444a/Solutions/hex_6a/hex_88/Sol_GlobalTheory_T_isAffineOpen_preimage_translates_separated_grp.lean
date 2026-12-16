-- Prove2me | solution 1 for GlobalTheory.T.isAffineOpen_preimage_translates_separated_grp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:40:57.233883+00:00
-- url     : https://prove2.me/submissions/a71a12bd-4eed-4e21-852b-a20da3fc3b85

import Mathlib
import Definitions.hex_c2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageTranslatesSeparatedGrp
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageTranslatesSeparatedGrpStatement
import Theorems.hex_2b.hex_e5.Thm_GlobalTheory_TransAff_isAffineOpen_translates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R' : Type) [CommRing R'] (G' : Over (Sp R')) [GrpObj G'], IsSeparated G'.hom → ∀ (a : 𝟙_ (Over (Sp R')) ⟶ G') (W : G'.left.Opens), IsAffineOpen W → IsAffineOpen ((𝟙 G' * (toUnit G' ≫ a)).left ⁻¹ᵁ W ⊓ (𝟙 G' * (toUnit G' ≫ a⁻¹)).left ⁻¹ᵁ W) := by
  first | exact @GlobalTheory.TransAff.isAffineOpen_translates | exact GlobalTheory.TransAff.isAffineOpen_translates | (intros; apply GlobalTheory.TransAff.isAffineOpen_translates <;> assumption)
end _root_.GlobalTheory.T
