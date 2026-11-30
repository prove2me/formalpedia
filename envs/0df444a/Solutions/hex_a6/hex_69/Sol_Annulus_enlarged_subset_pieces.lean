-- Prove2me | solution 1 for Annulus.enlarged_subset_pieces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:31.327022+00:00
-- url     : https://prove2.me/submissions/e7b2c24c-6343-4504-94b9-97140f456e51

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (Q : Plank) {w : ℝ} (hw : 0 < w) {x : Plane}
    (hx : x ∈ enlarged Q w) : ∃ j < nPieces Q w, x ∈ (piece Q hw j).carrier := by
  simp only [enlarged, mem_setOf_eq, abs_le] at hx
  set k := nPieces Q w
  set t := inner ℝ x Q.n - (Q.mid - k * w / 2)
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have htk : t ≤ k * w := by simp only [t]; linarith
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  have htdef : t = inner ℝ x Q.n - (Q.mid - k * w / 2) := rfl
  refine ⟨min ⌊t / w⌋₊ (k - 1), by omega, ?_⟩
  simp only [Plank.carrier, piece, mem_setOf_eq]
  change _ ≤ _ ∧ _ ≤ Q.mid - (k : ℝ) * w / 2 + _ * w + w
  rw [show Q.mid - ((nPieces Q w : ℕ) : ℝ) * w / 2 = Q.mid - (k : ℝ) * w / 2 from rfl]
  rcases le_total ⌊t / w⌋₊ (k - 1) with h | h
  · rw [min_eq_left h]
    have h1 := Nat.floor_le (div_nonneg ht0 hw.le)
    have h2 := Nat.lt_floor_add_one (t / w)
    rw [le_div_iff₀ hw] at h1
    rw [div_lt_iff₀ hw] at h2
    constructor <;> nlinarith
  · rw [min_eq_right h]
    have h1 := Nat.floor_le (div_nonneg ht0 hw.le)
    have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
    rw [hk1]
    have : ((k - 1 : ℕ) : ℝ) ≤ ⌊t / w⌋₊ := by exact_mod_cast h
    rw [hk1] at this
    rw [le_div_iff₀ hw] at h1
    constructor <;> nlinarith
end Annulus
