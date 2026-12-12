-- Prove2me | solution 1 for MindUploadingTheory.external_bit_boundary_required
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:17:02.794898+00:00
-- url     : https://prove2.me/submissions/0bffc05d-18d9-40f2-afa3-3dc6a3877235

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MindUploadingTheory

theorem solution (ε : ℝ) :
    mutBoundaryOptimal mutBinaryBoundary ε true ↔ 0 ≤ ε ∧ ε < (1 / 2 : ℝ) := by
  have E1 : ∀ d : Bool → Bool, mutBoundaryExpected mutBinaryBoundary true () d =
      (1/2) * ((if d false = false then 0 else 1) + (if d true = true then 0 else 1)) := by
    intro d; simp [mutBoundaryExpected, mutBinaryBoundary]; split_ifs <;> norm_num
  have E0 : ∀ d : Bool → Bool, mutBoundaryExpected mutBinaryBoundary false () d = 1/2 := by
    intro d; simp [mutBoundaryExpected, mutBinaryBoundary]
    cases d false <;> norm_num
  have B1 : mutBoundaryBayes mutBinaryBoundary true () = 0 := by
    unfold mutBoundaryBayes
    apply le_antisymm
    · have := csInf_le (s := Set.range (mutBoundaryExpected mutBinaryBoundary true ())) ⟨0, by
        rintro _ ⟨d, rfl⟩; rw [E1]; split_ifs <;> norm_num⟩ ⟨id, rfl⟩
      rw [E1] at this; simpa using this
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨d, rfl⟩; rw [E1]; split_ifs <;> norm_num
  have B0 : mutBoundaryBayes mutBinaryBoundary false () = 1/2 := by
    unfold mutBoundaryBayes
    have : Set.range (mutBoundaryExpected mutBinaryBoundary false ()) = {1/2} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨d, rfl⟩; exact E0 d
      · rintro rfl; exact ⟨id, E0 id⟩
    rw [this, csInf_singleton]
  have R : ∀ b, mutBoundaryRisk mutBinaryBoundary b = mutBoundaryBayes mutBinaryBoundary b () := by
    intro b; unfold mutBoundaryRisk
    have : Set.range (mutBoundaryBayes mutBinaryBoundary b) = {mutBoundaryBayes mutBinaryBoundary b ()} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, rfl⟩; rfl
      · rintro rfl; exact ⟨(), rfl⟩
    rw [this, csSup_singleton]
  unfold mutBoundaryOptimal
  constructor
  · rintro ⟨h1, h2⟩
    rw [R, B1] at h1
    refine ⟨h1, ?_⟩
    by_contra hge; push_neg at hge
    have := h2 false (by rw [R, B0]; exact hge)
    simp [mutBinaryBoundary] at this
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨by rw [R, B1]; exact h0, ?_⟩
    intro c hc
    cases c
    · rw [R, B0] at hc; linarith
    · exact le_rfl


