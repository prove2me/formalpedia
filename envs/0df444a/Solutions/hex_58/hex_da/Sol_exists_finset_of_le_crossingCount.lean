-- Prove2me | solution 1 for exists_finset_of_le_crossingCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:23.193753+00:00
-- url     : https://prove2.me/submissions/4e8b0d0b-0eed-4ca5-b346-451383cf396f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {U : ℝ → E →L[ℂ] E} {α : ℝ} {I : Set ℝ} {n : ℕ}
    (h : (n : ℕ∞) ≤ crossingCount U α I) :
    ∃ s : Finset ℝ, ↑s ⊆ I ∧ (n : ℕ∞) ≤ ∑ t ∈ s, crossingMult U α t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp, by simp⟩
  have hlt : ((n - 1 : ℕ) : ℕ∞) < crossingCount U α I :=
    lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hn one_pos) h
  unfold crossingCount at hlt
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hsI, hs'⟩ := lt_iSup_iff.1 hs
  refine ⟨s, hsI, ?_⟩
  have h1 := Order.add_one_le_of_lt hs'
  have e : ((n - 1 : ℕ) : ℕ∞) + 1 = n := by
    rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel hn]
  rwa [e] at h1
