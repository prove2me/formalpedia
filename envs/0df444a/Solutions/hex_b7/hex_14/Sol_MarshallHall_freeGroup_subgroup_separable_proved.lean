-- Prove2me | solution 1 for MarshallHall.freeGroup_subgroup_separable_proved
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:57:30.002069+00:00
-- url     : https://prove2.me/submissions/96cb7ee7-85a9-47fe-a195-8b72c7aa5cf7

import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Mathlib.GroupTheory.Finiteness
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
import Theorems.hex_4e.hex_83.Thm_MarshallHall_coreStateSet_finite
import Theorems.hex_bc.hex_e3.Thm_MarshallHall_mem_coreStateSet
import Theorems.hex_b8.hex_86.Thm_MarshallHall_one_mem_coreStateSet
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_c7.hex_52.Thm_MarshallHall_leftCoset_mk_eq_one_iff
import Theorems.hex_05.hex_15.Thm_MarshallHall_mem_corePoints_of_generator_suffix
import Theorems.hex_fb.hex_96.Thm_MarshallHall_mem_corePoints_of_separating_suffix
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
import Theorems.hex_d0.hex_e1.Thm_MarshallHall_wordValue_mem_actionStates
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
attribute [local simp] MarshallHall.actionStates_cons
attribute [local simp] MarshallHall.actionStates_nil
attribute [local simp] MarshallHall.rightMulEquiv_mk
attribute [local simp] MarshallHall.wordValue_cons
attribute [local simp] MarshallHall.wordValue_eq_freeGroup_mk
attribute [local simp] MarshallHall.wordValue_nil



set_option autoImplicit true
open Set Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
namespace MarshallHall
theorem _root_.solution
    {α : Type*} [Finite α]
    (H : Subgroup (FreeGroup α))
    [Group.FG H]
    (g : FreeGroup α)
    (hg : g ∉ H) :
    ∃ K : Subgroup (FreeGroup α),
      H ≤ K ∧ K.index ≠ 0 ∧ g ∉ K := by
  classical
  letI : DecidableEq α := Classical.decEq α
  obtain ⟨S, hS⟩ := (Group.fg_iff_subgroup_fg H).mp (inferInstance : Group.FG H)
  let A : Set (LeftCosetQuotient H) := coreStateSet H S g
  have hAfin : A.Finite := by
    exact coreStateSet_finite H S g
  letI : Fintype A := hAfin.fintype
  let q0 : LeftCosetQuotient H := Quotient.mk'' (1 : FreeGroup α)
  have hq0 : q0 ∈ A := by
    exact one_mem_coreStateSet H S g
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
      (∀ u ∈ List.tails w, ∀ x ∈ actionStates u,
        (Quotient.mk'' x : LeftCosetQuotient H) ∈ A) →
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
            have htail : ∀ u ∈ List.tails w, ∀ x ∈ actionStates u,
                (Quotient.mk'' x : LeftCosetQuotient H) ∈ A := by
              intro u hu x hx
              apply hcore u (by
                simp only [List.tails, List.mem_cons]
                exact Or.inr hu) x hx
            have hi := ih htail
            have hwfinal :
                (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) ∈ A := by
              exact hcore w (by simp [List.tails]) _ (wordValue_mem_actionStates w)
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
            have htail : ∀ u ∈ List.tails w, ∀ x ∈ actionStates u,
                (Quotient.mk'' x : LeftCosetQuotient H) ∈ A := by
              intro u hu x hx
              apply hcore u (by
                simp only [List.tails, List.mem_cons]
                exact Or.inr hu) x hx
            have hi := ih htail
            have hwfinal :
                (Quotient.mk'' (wordValue w) : LeftCosetQuotient H) ∈ A := by
              exact hcore w (by simp [List.tails]) _ (wordValue_mem_actionStates w)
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

  let K : Subgroup (FreeGroup α) := MulAction.stabilizer (FreeGroup α) base
  have gen_mem : ∀ s ∈ S, s ∈ K := by
    intro s hs
    have hcore_s : ∀ u ∈ List.tails s.toWord, ∀ x ∈ actionStates u,
        (Quotient.mk'' x : LeftCosetQuotient H) ∈ A := by
      intro u hu x hx
      change (Quotient.mk'' x : LeftCosetQuotient H) ∈ coreStateSet H S g
      exact mem_coreStateSet (mem_corePoints_of_generator_suffix hs hu hx)
    have hs_action : ((rho s) base : A).1 =
        (Quotient.mk'' s : LeftCosetQuotient H) := by
      have h := word_action s.toWord hcore_s
      simpa [wordValue_eq_freeGroup_mk, FreeGroup.mk_toWord] using h
    have hsH : s ∈ H := by
      rw [← hS]
      exact Subgroup.subset_closure hs
    have hs_quotient : (Quotient.mk'' s : LeftCosetQuotient H) = q0 := by
      dsimp [q0]
      exact (leftCoset_mk_eq_one_iff H s).2 hsH
    apply (MulAction.mem_stabilizer_iff).2
    apply Subtype.ext
    change ((rho s) base : A).1 = q0
    rw [hs_action, hs_quotient]
  have hHK : H ≤ K := by
    rw [← hS]
    exact (Subgroup.closure_le K).2 gen_mem
  have hKindex : K.index ≠ 0 := by
    dsimp [K]
    rw [MulAction.index_stabilizer]
    exact Nat.ne_of_gt ((Set.ncard_pos (s := MulAction.orbit (FreeGroup α) base)).2
      (MulAction.nonempty_orbit base))
  have hcore_g : ∀ u ∈ List.tails g.toWord, ∀ x ∈ actionStates u,
      (Quotient.mk'' x : LeftCosetQuotient H) ∈ A := by
    intro u hu x hx
    change (Quotient.mk'' x : LeftCosetQuotient H) ∈ coreStateSet H S g
    exact mem_coreStateSet (mem_corePoints_of_separating_suffix hu hx)
  have hg_action : ((rho g) base : A).1 =
      (Quotient.mk'' g : LeftCosetQuotient H) := by
    have h := word_action g.toWord hcore_g
    simpa [wordValue_eq_freeGroup_mk, FreeGroup.mk_toWord] using h
  refine ⟨K, hHK, hKindex, ?_⟩
  intro hgK
  have hfix := (MulAction.mem_stabilizer_iff.mp hgK)
  have hfix' : ((rho g) base : A).1 = q0 := by
    change (rho g) base = base at hfix
    exact congrArg Subtype.val hfix
  have hquot : (Quotient.mk'' g : LeftCosetQuotient H) = q0 :=
    hg_action.symm.trans hfix'
  have hquot' : (Quotient.mk'' g : LeftCosetQuotient H) =
      Quotient.mk'' (1 : FreeGroup α) := by
    simpa [q0] using hquot
  exact hg ((leftCoset_mk_eq_one_iff H g).1 hquot')
end MarshallHall
