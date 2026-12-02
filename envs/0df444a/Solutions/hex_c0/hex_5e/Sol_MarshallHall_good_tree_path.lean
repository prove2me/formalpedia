-- Prove2me | solution 1 for MarshallHall.good_tree_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:10:53.567157+00:00
-- url     : https://prove2.me/submissions/1ed826fb-99f5-4de8-978f-de4481f632c8

import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
import Theorems.hex_36.hex_a8.Thm_MarshallHall_forgetSubquiverPath_cons
import Theorems.hex_e0.hex_14.Thm_MarshallHall_forgetSubquiverPath_nil
import Theorems.hex_d3.hex_af.Thm_MarshallHall_leftMulEquiv_inv_apply
import Theorems.hex_00.hex_6d.Thm_MarshallHall_leftMulEquiv_mul
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
import Theorems.hex_70.hex_59.Thm_MarshallHall_symPathHom_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.actionStates_cons
attribute [local simp] MarshallHall.actionStates_nil
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.forgetSubquiverPath_cons
attribute [local simp] MarshallHall.forgetSubquiverPath_nil
attribute [local simp] MarshallHall.rightMulEquiv_mk
attribute [local simp] MarshallHall.symPathHom_nil
attribute [local simp] MarshallHall.wordValue_cons
attribute [local simp] MarshallHall.wordValue_eq_freeGroup_mk
attribute [local simp] MarshallHall.wordValue_nil



set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
set_option backward.isDefEq.respectTransparency false
namespace MarshallHall
theorem _root_.solution
    (H : Subgroup (FreeGroup α)) {O : Type u}
    [MulAction (FreeGroup α) O]
    [IsFreeGroupoid (ActionCategory (FreeGroup α) O)]
    (q : O → LeftCosetQuotient H)
    (T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators
      (ActionCategory (FreeGroup α) O))))
    (hT : ∀ {a b} (e : a ⟶ b), e ∈ T a b →
      goodSymmetricEdge H q e)
    [Arborescence T]
    {a : T} (p : @Path (WideSubquiver.toType
      (Symmetrify (IsFreeGroupoid.Generators
        (ActionCategory (FreeGroup α) O))) T) T.quiver (root T) a) :
    leftMulEquiv H (IsFreeGroupoid.SpanningTree.homOfPath T p).val
      (q (root T).back) = q a.back := by
  induction p with
  | nil =>
      simp [IsFreeGroupoid.SpanningTree.homOfPath]
  | @cons b c p e ih =>
      rw [IsFreeGroupoid.SpanningTree.homOfPath]
      rcases e with ⟨e | e, heT⟩
      · have heP : goodSymmetricEdge H q (Sum.inl e) := by
          exact hT (Sum.inl e) heT
        simp only [ActionCategory.comp_val, Sum.recOn]
        rw [leftMulEquiv_mul, ih]
        exact heP
      · have heP : goodSymmetricEdge H q (Sum.inr e) := by
          exact hT (Sum.inr e) heT
        simp only [ActionCategory.comp_val, Sum.recOn]
        rw [leftMulEquiv_mul, ih]
        have heP' :
            leftMulEquiv H
                (IsFreeGroupoid.of (G := ActionCategory (FreeGroup α) O) e).val
                (q c.back) = q b.back := by
          exact heP
        have h := congrArg
            (leftMulEquiv H
              ((IsFreeGroupoid.of (G := ActionCategory (FreeGroup α) O) e).val)⁻¹) heP'
        rw [leftMulEquiv_inv_apply] at h
        rw [← CategoryTheory.Groupoid.inv_eq_inv]
        exact h.symm
end MarshallHall
