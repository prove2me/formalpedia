-- Prove2me | solution 1 for GlobalTheory.T.uniformisedGroupHom_characterMap_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:26:38.178486+00:00
-- url     : https://prove2.me/submissions/e6bb9b40-f504-478f-9a3e-a7c0e3db7e09

import Mathlib
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomCharacterMapConstant
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_48.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomCharacterMapConstantStatement
import Theorems.hex_70.hex_c3.Thm_GlobalTheory_Mum_Two_unifPre_hom_character_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R), AdmBase R I → ∀ (D₁ D₂ : DegData R I) (A₁ A₂ : PolAV (Sp (FractionRing R))) (G₁ G₂ : Over (Sp R)) [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂] (U₁ : UnifPre I D₁ A₁ G₁) (U₂ : UnifPre I D₂ A₂ G₂) (a : G₁ ⟶ G₂), IsMonHom a → ∃ h : D₂.toPre.X →+ D₁.toPre.X, OnTorus U₁ U₂ a h := by
  first | exact @GlobalTheory.Mum.Two.unifPre_hom_character_const | exact GlobalTheory.Mum.Two.unifPre_hom_character_const | (intros; apply GlobalTheory.Mum.Two.unifPre_hom_character_const <;> assumption)
end _root_.GlobalTheory.T
