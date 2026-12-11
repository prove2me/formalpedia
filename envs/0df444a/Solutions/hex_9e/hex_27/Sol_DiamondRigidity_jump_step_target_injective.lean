-- Prove2me | solution 1 for DiamondRigidity.jump_step_target_injective
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:44:26.665612+00:00
-- url     : https://prove2.me/submissions/fe6f2232-2cf0-436a-91f9-46d74f971e9a

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_ca.hex_02.Thm_DiamondRigidity_gridLt_setCoord
import Theorems.hex_09.hex_dc.Thm_DiamondRigidity_not_incomp_below_of_bot_mem
import Theorems.hex_b8.hex_0a.Thm_DiamondRigidity_setCoord_ne
import Theorems.hex_a6.hex_b9.Thm_DiamondRigidity_setCoord_self

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} {dims : Fin n → Nat} {F : GridPt n → Prop}
    (hU : ∀ x, F x → InGrid dims x) (h0F : F (gridZero n))
    (hdf : DiamondFree (gridPoset n) F)
    {u u' : GridPt n} {i i' : Fin n} {r r' : Nat}
    (huF : F u) (hu'F : F u') (hwF : F (setCoord u i r))
    (hur : u i < r) (hu'r' : u' i' < r')
    (heq : setCoord u i r = setCoord u' i' r') : i = i' ∧ r = r' := by
  have h0min : ∀ x, InGrid dims x → gridLe (gridZero n) x := fun _ _ _ => Nat.zero_le _
  have hlt1 : (gridPoset n).lt u (setCoord u i r) := gridLt_setCoord u i hur
  have hlt2 : (gridPoset n).lt u' (setCoord u i r) := by
    rw [heq]; exact gridLt_setCoord u' i' hu'r'
  have hnotinc := not_incomp_below_of_bot_mem (gridPoset n) hU h0min h0F hdf huF hu'F hwF hlt1 hlt2
  have hi_eq : i = i' := by
    by_cases hval : i.val = i'.val
    · exact Fin.ext hval
    · exfalso
      -- On coordinate i: u i < r = setCoord u i r i = setCoord u' i' r' i = u' i
      have h_ui_lt : u i < u' i := by
        have h1 := congrArg (fun f => f i) heq
        rw [setCoord_self, setCoord_ne u' i' r' hval] at h1
        omega
      -- On coordinate i': u' i' < r' = setCoord u' i' r' i' = setCoord u i r i' = u i'
      have h_ui'_lt : u' i' < u i' := by
        have h2 := congrArg (fun f => f i') heq
        rw [setCoord_ne u i r (fun h => hval h.symm), setCoord_self] at h2
        omega
      -- Hence u and u' are incomparable, contradicting the Out-Tree Lemma!
      apply hnotinc
      refine ⟨fun hle => ?_, fun hle => ?_⟩
      · have := hle i'; omega
      · have := hle i; omega
  subst hi_eq
  refine ⟨rfl, ?_⟩
  have h1 := congrArg (fun f => f i) heq
  rw [setCoord_self, setCoord_self] at h1
  exact h1
