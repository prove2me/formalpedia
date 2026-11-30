-- Prove2me | solution 1 for GlobalTheory.TorsionSections.SecCond.push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:26.531924+00:00
-- url     : https://prove2.me/submissions/03a4f7b4-bf8b-4652-b4c3-1c73dcbeb397

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_f4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelCoverField
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_96.hex_b5.Thm_GlobalTheory_LevCover_pushEquiv_act
import Theorems.hex_9b.hex_45.Thm_GlobalTheory_LevCover_sabMap_lbIso
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.TorsionSections
open GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {B F : Type} [CommRing B] [Field F] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
namespace GlobalTheory.TorsionSections
namespace SecCond
theorem _root_.solution {o : Obj D l b s} {sF : S ⟶ Sp F} {z : Fˣ} {e f : 𝓞 E} {J : Type} {rep : J → D.La}
    {a a' : D.La} {T : Over S} {y : T ⟶ o.t.G} (h : SecCond o sF z e f rep a a' T y) {r : S ⟶ S}
    (ν : SABMap o.t o.t r) (hr : r ≫ sF = sF) (hν : ∀ x, (o.eta x).left ≫ ν.φ = r ≫ (o.eta x).left) :
    SecCond o sF z e f rep a a' _ (ObjPull.pushEquiv ν.cart T y) := by
  have h1 : ∀ c, (toUnit (Over.mk (T.hom ≫ r)) ≫ o.eta c).left = (toUnit T ≫ o.eta c).left ≫ ν.φ := fun c => by
    rw [Over.comp_left, Over.comp_left, Category.assoc, hν, ObjPull.toUnit_left', ObjPull.toUnit_left']
    exact Category.assoc _ _ _
  refine ⟨by rw [← map_pow, h.1, map_one], ?_, fun j => ?_⟩
  · rw [← pushEquiv_act, h.2.1]
    exact Over.OverMorphism.ext (h1 _).symm
  · have h2 := (weilIs_grpPullback_of_comm _ _ o.t.G o.t.G r ν.cm.F o.t.PP.L o.t.PP.L o.t.PP.isLB o.t.PP.isLB ν.cart
      (sabMap_lbIso ν) T l.M _ _ (ObjPull.pushEquiv ν.cart T y) _ _ rfl (h1 _)).1 (h.2.2 j)
    have h3 : (Over.mk (T.hom ≫ r)).hom ≫ sF = T.hom ≫ sF := (Category.assoc _ _ _).trans (congrArg _ hr)
    rw [h3]
    exact h2
end SecCond
end GlobalTheory.TorsionSections
