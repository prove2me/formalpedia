-- Prove2me | solution 1 for GlobalTheory.T.exists_monHom_extension_openPart_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:04:51.243792+00:00
-- url     : https://prove2.me/submissions/24016923-27ae-4dd8-9c22-66836336bd9b

import Mathlib
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomExtensionOpenPartField
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfIsDominant
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ae.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonHomExtensionOpenPartFieldStatement
import Theorems.hex_2f.hex_da.Thm_GlobalTheory_GenericHomField_exists_monHom_extension_of_field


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (H G V : Over (Sp K)) [GrpObj H] [GrpObj G], GlobalTheory.SS.SmConn H → GlobalTheory.SS.SmConn G → ∀ (j : V ⟶ H) (f : V ⟶ G), IsOpenImmersion j.left → Nonempty V.left → (∀ (Z : Over (Sp K)) (u₁ u₂ u₃ : Z ⟶ V), (u₁ ≫ j) * (u₂ ≫ j) = u₃ ≫ j → (u₁ ≫ f) * (u₂ ≫ f) = u₃ ≫ f) → ∃ F : H ⟶ G, IsMonHom F ∧ j ≫ F = f := by
  first | exact @GlobalTheory.GenericHomField.exists_monHom_extension_of_field | exact GlobalTheory.GenericHomField.exists_monHom_extension_of_field | (intros; apply GlobalTheory.GenericHomField.exists_monHom_extension_of_field <;> assumption)
end _root_.GlobalTheory.T
