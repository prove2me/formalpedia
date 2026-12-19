-- Prove2me | solution 1 for PrimeGap186.trial_signed_energy_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:54:15.715686+00:00
-- url     : https://prove2.me/submissions/cd423a51-2493-446f-9fc1-620420278787

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_61.hex_de.Thm_PrimeGap186_trial_normalized_signature_grouping
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 1500000 in
theorem solution (N k d S D : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (a : ℕ → Fin N → ℝ) (t : Fin N → ℝ) (c : ℕ → Fin k → ℝ)
    (sig : Fin k → Multiset ℕ) (q : ℕ → Multiset ℕ → ℤ)
    (L U : ℕ → Multiset ℕ → ℕ) :
    let M := fun (a : Fin N → ℝ) n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    let f := fun p : Fin k × Fin k => sig p.1 + sig p.2
    let F := Finset.univ.image f
    let G := ∑ r ∈ Finset.range N, ∑ b, ∑ e,
      c r b * c r e * M (fun j => z * a r j) d r (sig b + sig e)
    let low := ∑ r ∈ Finset.range N, ∑ s ∈ F,
      q r s * ((if 0 ≤ q r s then L r s else U r s):ℤ)
    let high := ∑ r ∈ Finset.range N, ∑ s ∈ F,
      q r s * ((if 0 ≤ q r s then U r s else L r s):ℤ)
    (∀ r < N, ∀ s ∈ F, (q r s:ℝ) = D *
      ∑ p : Fin k × Fin k with f p = s, c r p.1 * c r p.2) →
    (∀ r < N, ∀ s ∈ F, (L r s:ℝ) ≤ S*M (a r) d r s ∧
      (S:ℝ)*M (a r) d r s ≤ U r s) →
    z^d * low ≤ (D:ℝ)*S*G ∧ (D:ℝ)*S*G ≤ z^d * high := by
  intro M f F G low high hq hm
  let V := fun r s => (q r s:ℝ) * (S*M (a r) d r s)
  have he : (D:ℝ)*S*G = z^d * ∑ r ∈ Finset.range N, ∑ s ∈ F, V r s := by
    unfold G
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have h : (∑ b, ∑ e, c r b * c r e * M (fun j => z * a r j) d r (sig b + sig e)) =
        z^d * ∑ s ∈ F, (∑ p : Fin k × Fin k with f p = s, c r p.1 * c r p.2) *
          M (a r) d r s :=
      trial_normalized_signature_grouping N d r k (a r) t z (c r) sig
    rw [h,← mul_assoc,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    unfold V
    rw [hq r (Finset.mem_range.mp hr) s hs]
    ring
  rw [he]
  have hpos := pow_nonneg hz d
  constructor
  · apply mul_le_mul_of_nonneg_left _ hpos
    unfold low
    rw [Int.cast_sum]
    apply Finset.sum_le_sum
    intro r hr
    rw [Int.cast_sum]
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨hl,hu⟩ := hm r (Finset.mem_range.mp hr) s hs
    unfold V
    rw [Int.cast_mul]
    split
    · exact mul_le_mul_of_nonneg_left (by simpa using hl) (by exact_mod_cast ‹0 ≤ q r s›)
    · exact mul_le_mul_of_nonpos_left (by simpa using hu) (by exact_mod_cast le_of_not_ge ‹¬ 0 ≤ q r s›)
  · apply mul_le_mul_of_nonneg_left _ hpos
    unfold high
    rw [Int.cast_sum]
    apply Finset.sum_le_sum
    intro r hr
    rw [Int.cast_sum]
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨hl,hu⟩ := hm r (Finset.mem_range.mp hr) s hs
    unfold V
    rw [Int.cast_mul]
    split
    · exact mul_le_mul_of_nonneg_left (by simpa using hu) (by exact_mod_cast ‹0 ≤ q r s›)
    · exact mul_le_mul_of_nonpos_left (by simpa using hl) (by exact_mod_cast le_of_not_ge ‹¬ 0 ≤ q r s›)
