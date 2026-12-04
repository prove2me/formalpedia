-- Prove2me | solution 1 for GlobalTheory.RigidTranslate.exists_rigid_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:41:11.898933+00:00
-- url     : https://prove2.me/submissions/dac3044f-df50-45d7-a755-92f2ffb52911

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_85.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullbackSectionNonzeroLocus
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Theorems.hex_af.hex_89.Thm_GlobalTheory_RigidTranslate_rigidified_rigTransl
import Theorems.hex_ca.hex_cc.Thm_GlobalTheory_RigidTranslate_sym_rigTransl
import Theorems.hex_f0.hex_64.Thm_GlobalTheory_RigidTranslate_kTriv_rigTransl
import Theorems.hex_e5.hex_17.Thm_GlobalTheory_RigidTranslate_relAmple_rigTransl
import Theorems.hex_fd.hex_b6.Thm_GlobalTheory_RigidTranslate_lam_rigTransl
import Theorems.hex_1d.hex_53.Thm_GlobalTheory_CoordToExt_exists_iso
import Theorems.hex_8e.hex_9e.Thm_GlobalTheory_Moduli_cube_of_isLB
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.RigidTranslate
open GlobalTheory.CoordToExt GlobalTheory.PolTranslate
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} {t : 𝟙_ (Over S) ⟶ A}
namespace GlobalTheory.RigidTranslate
theorem _root_.solution : Out.Laws → ∀ (R : Type) [CommRing R] (P : Out.PolAV (Sp R)) (t : 𝟙_ (Over (Sp R)) ⟶ P.A), t ^ 2 = 1 → ∃ (P' : Out.PolAV (Sp R)) (e : P'.A ≅ P.A), IsMonHom e.hom ∧ P'.g = P.g ∧ LamIs P'.A P'.L P.A (abelian₂ P.A P.L) e.hom.left ∧ LBIso P'.L (LB.LinComb P.L (K := Fin 2) ![(e.hom ≫ ((toUnit P.A ≫ t) * 𝟙 P.A)).left, (toUnit P'.A ≫ t).left] ![1, -1]) := by
  intro _ R _ P t ht
  rw [sq] at ht
  have := P.isAb.comm
  have := P.isAb.proper
  obtain ⟨c, hc⟩ := Moduli.cube_of_isLB _ P P.L P.isLB
  refine ⟨{ A := P.A, isAb := P.isAb, g := P.g, smoothDim := P.smoothDim, L := rigTransl P.L t
            isLB := DVR.linComb_isLB _ P.isLB _ _
            rigid := rigidified_rigTransl P.isLB
            sym := sym_rigTransl ht P.isLB P.sym
            ample := relAmple_rigTransl ht P.isLB P.ample
            ktriv := kTriv_rigTransl ht P.isLB P.ktriv },
    Iso.refl _, inferInstanceAs (IsMonHom (𝟙 _)), rfl,
    ⟨𝟙 _, ⟨(Category.id_comp _).trans (Category.comp_id _).symm, (Category.id_comp _).trans (Category.comp_id _).symm⟩,
      lam_rigTransl P.isLB c hc⟩, exists_iso P.isLB ?_ _⟩
  have e : transl t = 𝟙 P.A ≫ ((toUnit P.A ≫ t) * 𝟙 P.A) := by
    rw [Category.id_comp, transl, _root_.mul_comm]
  exact congrArg (fun q : P.A ⟶ P.A => ![q.left, (toUnit P.A ≫ t).left]) e
end GlobalTheory.RigidTranslate
