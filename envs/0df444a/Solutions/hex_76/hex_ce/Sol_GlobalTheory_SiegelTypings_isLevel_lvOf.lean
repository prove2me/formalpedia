-- Prove2me | solution 1 for GlobalTheory.SiegelTypings.isLevel_lvOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:54:18.121366+00:00
-- url     : https://prove2.me/submissions/f2f73b7c-0226-481f-92d3-b780132b7c89

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Theorems.hex_48.hex_ee.Thm_GlobalTheory_EighthPower_exists_spMap
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTypings
variable {h M : ℕ} {B B' : Type} [CommRing B] [CommRing B'] {S S' : Scheme.{0}} {s : S ⟶ Sp B} {s' : S' ⟶ Sp B'}
namespace GlobalTheory.SiegelTypings
theorem _root_.solution {ζ : Bˣ} (o : SiegPre h M (ζ : B) s) : IsLevel o.A (lvOf o) := by
  have add : ∀ a b, lvOf o (a + b) = lvOf o a * lvOf o b := fun a b => by
    rw [← red_lft a, ← red_lft b, ← red_add, lvOf_red, lvOf_red, lvOf_red, o.lev_add]
  refine ⟨add, fun k _ _ x => ?_⟩
  obtain ⟨β, hβ⟩ := exists_spMap (x ≫ s)
  obtain ⟨g₁, g₂, -⟩ := o.geom k x β (Units.map β.toMonoidHom ζ) hβ rfl
  refine ⟨fun a b e => ?_, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · have e₁ : o.lev (lft a) = o.lev (lft a - lft b) * o.lev (lft b) := by rw [← o.lev_add, sub_add_cancel]
    have e₂ : toUnit (Over.mk x) ≫ o.lev (lft a) = toUnit (Over.mk x) ≫ o.lev (lft b) := e
    rw [e₁, MonObj.comp_mul, mul_eq_right] at e₂
    obtain ⟨c, hc⟩ := (g₁ _).1 e₂
    rw [← red_lft a, ← red_lft b]
    exact (red_eq_iff _ _).2 ⟨c, by rw [← hc, add_sub_cancel]⟩
  · obtain ⟨a, ha⟩ := g₂ g hg
    exact ⟨red M a, by rw [lvOf_red, ha]⟩
  · rintro ⟨a, rfl⟩
    rw [← MonObj.comp_pow, lvOf, o.lev_tors, MonObj.comp_one]
end GlobalTheory.SiegelTypings
