-- Prove2me | solution 1 for GlobalTheory.EndLoc.eq_near_fibre_of_quot_contracts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:27:22.801267+00:00
-- url     : https://prove2.me/submissions/1696472f-5d79-4a7f-ac17-781c8ea06da7

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqNearFibreOfQuotContracts
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_7f.hex_cd.Thm_GlobalTheory_SemiRigid_globalFns
import Theorems.hex_b8.hex_0e.Thm_GlobalTheory_local_rigidity
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0b.hex_fb.Thm_GlobalTheory_surjective_app_of_isAbelianScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc
namespace GlobalTheory.EndLoc
theorem _root_.solution : ∀ (S : Scheme.{0}) (A B : Over S) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B] (u v : A ⟶ B), IsAbelianScheme A → IsAbelianScheme B → IsMonHom u → IsMonHom v → ∀ t : S, (∀ x : A.left, A.hom x = t → (u * v⁻¹).left x = (η[B]).left t) → ∃ V : S.Opens, t ∈ V ∧ (A.hom ⁻¹ᵁ V).ι ≫ u.left = (A.hom ⁻¹ᵁ V).ι ≫ v.left := by
  intro S A B _ _ _ _ u v hA hB hu hv t ht
  have := hA.proper
  have hε : (η[A] : 𝟙_ (Over S) ⟶ A).left ≫ A.hom = 𝟙 S := Over.w η[A]
  obtain ⟨V, htV, hV⟩ := GlobalTheory.local_rigidity A.left S B.left A.hom (η[A] : 𝟙_ (Over S) ⟶ A).left
    (u * v⁻¹).left hε inferInstance
    (GlobalTheory.surjective_app_of_isAbelianScheme GlobalTheory.SemiRigid.globalFns A hA) t _ ht
  refine ⟨V, htV, ?_⟩
  have h1 : (η[A] : 𝟙_ (Over S) ⟶ A) ≫ (u * v⁻¹) = η[B] := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, IsMonHom.one_hom, IsMonHom.one_hom, mul_inv_cancel, Hom.one_def,
      toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  let i : Over.mk ((A.hom ⁻¹ᵁ V).ι ≫ A.hom) ⟶ A := Over.homMk (A.hom ⁻¹ᵁ V).ι rfl
  have h2 : i ≫ (u * v⁻¹) = 1 := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Hom.one_def, Over.comp_left]
    change (A.hom ⁻¹ᵁ V).ι ≫ (u * v⁻¹).left = _
    rw [hV, ← Over.comp_left, h1]
    have e : (toUnit (Over.mk ((A.hom ⁻¹ᵁ V).ι ≫ A.hom))).left = (A.hom ⁻¹ᵁ V).ι ≫ A.hom :=
      by simpa using Over.w (toUnit (Over.mk ((A.hom ⁻¹ᵁ V).ι ≫ A.hom)))
    rw [e, Category.assoc]
  have h3 : i ≫ u = i ≫ v := by
    have := congrArg (· * (i ≫ v)) h2
    simpa [MonObj.comp_mul, GrpObj.comp_inv] using this
  exact congrArg (·.left) h3
end GlobalTheory.EndLoc
