-- Prove2me | solution 1 for GlobalTheory.SemiAbelianCompare.isCommMonObj_of_torusExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:15.029153+00:00
-- url     : https://prove2.me/submissions/ea68f5fd-d35e-43c7-9b10-fbd462c00717

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_87.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SemiAbelianSchemes
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuasiCompactIffLocallyOfFinitePresentation
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_87.hex_61.Thm_GlobalTheory_SemiRigid_square_eq_one
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G
open GlobalTheory GlobalTheory.SemiAbelianCompare
namespace GlobalTheory.SemiAbelianCompare
theorem _root_.solution {k : Type} [Field k] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (E : Semi.TorusExtension G) : IsCommMonObj G := by
  have h := SemiRigid.square_eq_one E E ((fst G G * snd G G) * (snd G G * fst G G)⁻¹)
    (by simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, _root_.mul_one,
      _root_.one_mul, mul_inv_cancel])
    (by simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, _root_.mul_one,
      _root_.one_mul, mul_inv_cancel])
  rw [mul_inv_eq_one, Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp, lift_snd_fst] at h
  exact ⟨h.symm⟩
end GlobalTheory.SemiAbelianCompare
