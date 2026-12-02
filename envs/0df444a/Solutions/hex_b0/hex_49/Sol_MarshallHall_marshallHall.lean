-- Prove2me | solution 1 for MarshallHall.marshallHall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:48.944225+00:00
-- url     : https://prove2.me/submissions/db35e83c-0e26-424e-a9ae-2f38d7a7edf2

import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
import Definitions.hex_dc.hex_b7.Def_MarshallHall_Hall
import Theorems.hex_14.hex_9d.Thm_MarshallHall_finite_core_free_factor
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
import Theorems.hex_4e.hex_83.Thm_MarshallHall_coreStateSet_finite
import Theorems.hex_4f.hex_dd.Thm_MarshallHall_exists_wordValue_of_mem_allActionStates
import Theorems.hex_36.hex_a8.Thm_MarshallHall_forgetSubquiverPath_cons
import Theorems.hex_e0.hex_14.Thm_MarshallHall_forgetSubquiverPath_nil
import Theorems.hex_05.hex_15.Thm_MarshallHall_mem_corePoints_of_generator_suffix
import Theorems.hex_fb.hex_96.Thm_MarshallHall_mem_corePoints_of_separating_suffix
import Theorems.hex_bc.hex_e3.Thm_MarshallHall_mem_coreStateSet
import Theorems.hex_b8.hex_86.Thm_MarshallHall_one_mem_coreStateSet
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
import Theorems.hex_70.hex_59.Thm_MarshallHall_symPathHom_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
import Theorems.hex_d0.hex_e1.Thm_MarshallHall_wordValue_mem_actionStates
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
namespace MarshallHall
theorem _root_.solution
    {α : Type u} [finite : Finite α]
    (H : Subgroup (FreeGroup α))
    [fg : Group.FG H] :
    Nonempty (MarshallHallWitness H) := by
  classical
  letI : DecidableEq α := Classical.decEq α
  obtain ⟨S, hS⟩ := (Group.fg_iff_subgroup_fg H).mp
    (inferInstance : Group.FG H)
  let A : Set (LeftCosetQuotient H) :=
    coreStateSet H S (1 : FreeGroup α)
  have hAfin : A.Finite := by
    exact coreStateSet_finite H S 1
  letI : Fintype A := hAfin.fintype
  let q0 : LeftCosetQuotient H := Quotient.mk'' (1 : FreeGroup α)
  have hq0 : q0 ∈ A := by
    exact one_mem_coreStateSet H S 1
  let base : A := ⟨q0, hq0⟩
  let genPerm : α → Equiv.Perm A := fun a =>
    Equiv.extendSubtype (restrictedEquiv A (leftMulEquiv H (FreeGroup.of a)))
  let rho : FreeGroup α →* Equiv.Perm A := FreeGroup.lift genPerm
  letI : MulAction (FreeGroup α) A := MulAction.compHom A rho
  have genPerm_apply {a : α} {z : A}
      (hz : leftMulEquiv H (FreeGroup.of a) z.1 ∈ A) :
      genPerm a z = ⟨leftMulEquiv H (FreeGroup.of a) z.1, hz⟩ := by
    apply Subtype.ext
    dsimp [genPerm]
    have h := Equiv.extendSubtype_apply_of_mem
      (restrictedEquiv A (leftMulEquiv H (FreeGroup.of a))) z hz
    simpa [restrictedEquiv] using congrArg Subtype.val h
  have genPerm_inv_apply {a : α} {z : A}
      (hz : leftMulEquiv H (FreeGroup.of a)⁻¹ z.1 ∈ A) :
      (genPerm a).symm z =
        ⟨leftMulEquiv H (FreeGroup.of a)⁻¹ z.1, hz⟩ := by
    let y : A := ⟨leftMulEquiv H (FreeGroup.of a)⁻¹ z.1, hz⟩
    have hy : leftMulEquiv H (FreeGroup.of a) y.1 ∈ A := by
      have he : leftMulEquiv H (FreeGroup.of a)
          (leftMulEquiv H (FreeGroup.of a)⁻¹ z.1) = z.1 := by
        exact (leftMulEquiv H (FreeGroup.of a)).apply_symm_apply z.1
      rw [show y.1 = leftMulEquiv H (FreeGroup.of a)⁻¹ z.1 by rfl, he]
      exact z.2
    have hforward : genPerm a y = z := by
      rw [genPerm_apply hy]
      exact Subtype.ext (by
        exact (leftMulEquiv H (FreeGroup.of a)).apply_symm_apply z.1)
    have hback := congrArg (genPerm a).symm hforward
    simpa [y] using hback.symm
  have rho_singleton (x : α × Bool) :
      rho (FreeGroup.mk [x]) =
        if x.2 then genPerm x.1 else (genPerm x.1).symm := by
    cases x with
    | mk a b =>
        cases b <;> simp [rho, FreeGroup.lift_mk, Equiv.Perm.inv_def]
  have word_action : ∀ (w : List (α × Bool)),
      coreCondition A w →
      ((rho (FreeGroup.mk w)) base : A).1 =
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) := by
    intro w
    induction w with
    | nil =>
        intro hcore
        simp [rho, wordValue, q0, base]
    | cons x w ih =>
        rcases x with ⟨a, b⟩
        cases b with
        | false =>
            intro hcore
            have htail : coreCondition A w := by
              intro u hu x hx
              exact hcore u (by
                simp only [List.tails, List.mem_cons]
                exact Or.inr hu) x hx
            have hi := ih htail
            have hwfinal :
                (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) ∈ A := by
              exact hcore w (by simp [List.tails]) _
                (wordValue_mem_actionStates w)
            have hi' : rho (FreeGroup.mk w) base =
                ⟨Quotient.mk'' (wordValue w), hwfinal⟩ := by
              apply Subtype.ext
              exact hi
            have hfinal :
                (Quotient.mk'' (wordValue ((a, false) :: w)) :
                  LeftCosetQuotient H) ∈ A := by
              exact hcore ((a, false) :: w) (by simp [List.tails]) _
                (wordValue_mem_actionStates ((a, false) :: w))
            have htarget :
                leftMulEquiv H (FreeGroup.of a)⁻¹
                    (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) ∈ A := by
              rw [leftMulEquiv_mk]
              simpa [wordValue, signedLetter] using hfinal
            calc
              ((rho (FreeGroup.mk ((a, false) :: w))) base : A).1 =
                  ((rho (FreeGroup.mk [(a, false)]))
                    (rho (FreeGroup.mk w) base) : A).1 := by
                rw [show FreeGroup.mk ((a, false) :: w) =
                    FreeGroup.mk [(a, false)] * FreeGroup.mk w by
                  rw [FreeGroup.mul_mk]
                  rfl, rho.map_mul, Equiv.Perm.mul_apply]
              _ = ((genPerm a).symm
                    ⟨Quotient.mk'' (wordValue w), hwfinal⟩ : A).1 := by
                rw [hi', rho_singleton]
                rfl
              _ = (leftMulEquiv H (FreeGroup.of a)⁻¹
                    (Quotient.mk'' (wordValue w) : LeftCosetQuotient H)) := by
                rw [genPerm_inv_apply htarget]
              _ = (Quotient.mk'' (wordValue ((a, false) :: w)) :
                    LeftCosetQuotient H) := by
                rw [leftMulEquiv_mk]
                simp [wordValue, signedLetter]
        | true =>
            intro hcore
            have htail : coreCondition A w := by
              intro u hu x hx
              exact hcore u (by
                simp only [List.tails, List.mem_cons]
                exact Or.inr hu) x hx
            have hi := ih htail
            have hwfinal :
                (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) ∈ A := by
              exact hcore w (by simp [List.tails]) _
                (wordValue_mem_actionStates w)
            have hi' : rho (FreeGroup.mk w) base =
                ⟨Quotient.mk'' (wordValue w), hwfinal⟩ := by
              apply Subtype.ext
              exact hi
            have hfinal :
                (Quotient.mk'' (wordValue ((a, true) :: w)) :
                  LeftCosetQuotient H) ∈ A := by
              exact hcore ((a, true) :: w) (by simp [List.tails]) _
                (wordValue_mem_actionStates ((a, true) :: w))
            have htarget :
                leftMulEquiv H (FreeGroup.of a)
                    (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) ∈ A := by
              rw [leftMulEquiv_mk]
              simpa [wordValue, signedLetter] using hfinal
            calc
              ((rho (FreeGroup.mk ((a, true) :: w))) base : A).1 =
                  ((rho (FreeGroup.mk [(a, true)]))
                    (rho (FreeGroup.mk w) base) : A).1 := by
                rw [show FreeGroup.mk ((a, true) :: w) =
                    FreeGroup.mk [(a, true)] * FreeGroup.mk w by
                  rw [FreeGroup.mul_mk]
                  rfl, rho.map_mul, Equiv.Perm.mul_apply]
              _ = (genPerm a
                    ⟨Quotient.mk'' (wordValue w), hwfinal⟩ : A).1 := by
                rw [hi', rho_singleton]
                rfl
              _ = (leftMulEquiv H (FreeGroup.of a)
                    (Quotient.mk'' (wordValue w) : LeftCosetQuotient H)) := by
                rw [genPerm_apply htarget]
              _ = (Quotient.mk'' (wordValue ((a, true) :: w)) :
                    LeftCosetQuotient H) := by
                rw [leftMulEquiv_mk]
                simp [wordValue, signedLetter]
  have hS_core : ∀ s ∈ S, coreCondition A s.toWord := by
    intro s hs u hu x hx
    change (Quotient.mk'' x : LeftCosetQuotient H) ∈
      coreStateSet H S (1 : FreeGroup α)
    exact mem_coreStateSet
      (mem_corePoints_of_generator_suffix (g := (1 : FreeGroup α)) hs hu hx)
  have reach : ∀ z : MulAction.orbit (FreeGroup α) base, ∃ w,
      coreCondition A w ∧
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) =
          (z.1 : A).1 := by
    intro z
    have hzA : (z.1 : A).1 ∈
        coreStateSet H S (1 : FreeGroup α) := by
      exact z.1.2
    rcases hzA with ⟨x, hx, hqx⟩
    rcases Finset.mem_union.mp hx with hxS | hxone
    · rcases Finset.mem_biUnion.mp hxS with ⟨s, hs, hxs⟩
      obtain ⟨w, hw, hword⟩ :=
        exists_wordValue_of_mem_allActionStates s.toWord hxs
      refine ⟨w, ?_, ?_⟩
      · intro v hv y hy
        have hvS : v ∈ List.tails s.toWord := by
          apply (List.mem_tails v s.toWord).2
          exact (List.mem_tails v w).1 hv |>.trans
            ((List.mem_tails w s.toWord).1 hw)
        simpa [A] using
          (mem_coreStateSet (H := H) (S := S) (g := (1 : FreeGroup α))
            (mem_corePoints_of_generator_suffix (g := (1 : FreeGroup α))
              hs hvS hy))
      · rw [← hword]
        exact hqx
    · obtain ⟨w, hw, hword⟩ :=
        exists_wordValue_of_mem_allActionStates (1 : FreeGroup α).toWord hxone
      refine ⟨w, ?_, ?_⟩
      · intro v hv y hy
        have hvG : v ∈ List.tails (1 : FreeGroup α).toWord := by
          apply (List.mem_tails v (1 : FreeGroup α).toWord).2
          exact (List.mem_tails v w).1 hv |>.trans
            ((List.mem_tails w (1 : FreeGroup α).toWord).1 hw)
        simpa [A] using
          (mem_coreStateSet (H := H) (S := S) (g := (1 : FreeGroup α))
            (mem_corePoints_of_separating_suffix (g := (1 : FreeGroup α))
              hvG hy))
      · rw [← hword]
        exact hqx
  exact finite_core_free_factor H A base (by
    change q0 = Quotient.mk'' (1 : FreeGroup α)
    rfl) S hS hS_core (by
      intro w hw
      exact word_action w hw) reach
end MarshallHall
