-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markedClockCannotJumpOffContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:51:54.188338+00:00
-- url     : https://prove2.me/submissions/52d5333e-ca3e-4eb5-88bb-8c1f0ea89957

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal BigOperators
set_option autoImplicit false

/-- A locally finite marked-contact clock cannot jump across an observed
level at a positive time which is not a record contact. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (marks : Nat → Omega → NNReal) (w : Omega)
    (hcount : ∀ t : NNReal, ∃ h : Set.Finite
      {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w},
      L t w = ∑ i ∈ Finset.range (h.toFinset.card + 1), marks i w)
    (n t : NNReal) (hnt : n ≤ t)
    (hn : X t w ≠ runningMaximum X t w)
    (hbefore : ∀ v, v < t → L v w ≤ L n w) :
    L t w ≤ L n w := by
  classical
  rcases lt_or_eq_of_le hnt with hnt | rfl
  · obtain ⟨hfin, hval⟩ := hcount t
    let S := hfin.toFinset
    have hlt (v : NNReal) (hv : v ∈ S) : v < t := by
      have hh := hfin.mem_toFinset.mp hv
      exact lt_of_le_of_ne hh.2.1 (fun he => hn (he ▸ hh.2.2))
    let a := S.sup id
    have hat : a < t := by
      have hgen (A : Finset NNReal) (hA : ∀ v ∈ A, v < t) : A.sup id < t := by
        induction A using Finset.induction_on with
        | empty => simpa using (lt_of_le_of_lt zero_le hnt)
        | insert v A hv ih =>
          rw [Finset.sup_insert]
          exact max_lt (hA v (Finset.mem_insert_self _ _))
            (ih (fun u hu => hA u (Finset.mem_insert_of_mem hu)))
      exact hgen S hlt
    obtain ⟨hfin', hval'⟩ := hcount a
    have heq : hfin'.toFinset = S := by
      ext v
      simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      constructor
      · intro hv
        exact ⟨hv.1, hv.2.1.trans hat.le, hv.2.2⟩
      · intro hv
        have hvS : v ∈ S := hfin.mem_toFinset.mpr hv
        exact ⟨hv.1, Finset.le_sup (f := id) hvS, hv.2.2⟩
    rw [hval]
    have h := hbefore a hat
    rw [hval', heq] at h
    exact h
  · exact le_rfl
