-- Prove2me | solution 1 for GlobalTheory.OddLinearisation.exists_transl_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:15.301433+00:00
-- url     : https://prove2.me/submissions/bd16d765-e9e7-4bd6-a7ba-1e7fa1409fd3

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_df.hex_3b.Thm_GlobalTheory_OddLinearisation_pushHom_injective
import Theorems.hex_fb.hex_b0.Thm_GlobalTheory_ThetaSplit_transl_hom
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.OddLinearisation
open KerPow ThetaSplit
variable {S S' : Scheme.{0}} {A : Over S} [GrpObj A] {M : LB A.left} {x : S' ⟶ S}
namespace GlobalTheory.OddLinearisation
theorem _root_.solution [IsCommMonObj A] {A' : Over S'} [GrpObj A'] {φ : A'.left ⟶ A.left}
    (hp : IsGrpPullback A' A x φ) {m : ℕ} {h : 𝟙_ (Over S) ⟶ A} (hh : h ^ m = 1) :
    ∃ t : A'.left ⟶ A'.left, t ≫ φ = φ ≫ transl h ∧ t ≫ A'.hom = A'.hom ∧
      t ≫ (Out.mulA A' m).left = (Out.mulA A' m).left := by
  have w : (φ ≫ transl h) ≫ A.hom = A'.hom ≫ x := by rw [Category.assoc, transl_hom, hp.1.w]
  let t : A' ⟶ A' := Over.homMk (hp.1.lift _ _ w) (hp.1.lift_snd _ _ _)
  have e : t.left ≫ φ = φ ≫ transl h := hp.1.lift_fst _ _ _
  refine ⟨t.left, e, Over.w t, ?_⟩
  have e' : pushHom hp A' t = pushHom hp A' (𝟙 A') ≫ ((toUnit A ≫ h) * 𝟙 A) :=
    Over.OverMorphism.ext (e.trans (congrArg (· ≫ transl h) (Category.id_comp φ).symm))
  rw [← Over.comp_left, MonObj.comp_pow, Category.comp_id]
  refine congrArg (fun q => q.left) (pushHom_injective hp A' ?_)
  rw [map_pow, map_pow, e', ← MonObj.comp_pow, mul_pow, ← MonObj.comp_pow, hh, MonObj.comp_one, _root_.one_mul,
    MonObj.comp_pow, Category.comp_id]
end GlobalTheory.OddLinearisation
