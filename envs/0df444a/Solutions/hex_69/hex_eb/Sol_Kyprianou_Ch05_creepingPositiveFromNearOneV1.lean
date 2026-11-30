-- Prove2me | solution 1 for Kyprianou.Ch05.creepingPositiveFromNearOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:08:54.800594+00:00
-- url     : https://prove2.me/submissions/dd0d4373-4c98-4dbf-9b2c-760a1d86c287

import Theorems.hex_50.hex_15.Thm_Kyprianou_Ch05_creepingPositiveMultiplesV1
import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Near-origin positivity follows from the limit at zero. Subdivide an arbitrary positive barrier into equal positive steps and use the accepted positive-multiples theorem. -/
theorem solution
    (p : ℝ → ℝ) (hZero : p 0 = 1)
    (hMul : ∀ a b : ℝ, 0 < a → 0 < b → p a * p b ≤ p (a+b))
    (hLim : Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1)) :
    ∀ x : ℝ, 0 ≤ x → 0 < p x := by
  intro x hx
  rcases eq_or_lt_of_le hx with h | hxpos
  · rw [← h,hZero]
    norm_num
  obtain ⟨δ,hδ,hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hLim 1 zero_lt_one
  obtain ⟨n,hn⟩ := exists_nat_gt (x/δ)
  have hnpos : 0 < (n.succ : ℝ) := by positivity
  let h := x / (n.succ : ℝ)
  have hh : 0 < h := div_pos hxpos hnpos
  have hhd : h < δ := by
    dsimp [h]
    apply (div_lt_iff₀ hnpos).mpr
    have ht := (div_lt_iff₀ hδ).mp hn
    have hnle : (n : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.le_succ n
    calc
      x < (n : ℝ)*δ := ht
      _ ≤ (n.succ : ℝ)*δ := mul_le_mul_of_nonneg_right hnle hδ.le
      _ = δ*(n.succ : ℝ) := mul_comm _ _
  have hpdist := hclose (show h ∈ Ioi (0 : ℝ) from hh)
    (show dist h 0 < δ by simpa [Real.dist_eq,abs_of_pos hh] using hhd)
  rw [Real.dist_eq,abs_lt] at hpdist
  have hp : 0 < p h := by linarith [hpdist.1]
  have hpos := Kyprianou.Ch05.creepingPositiveMultiplesV1 p hMul h hh hp n
  have he : (n.succ : ℝ) * h = x := by dsimp [h]; field_simp
  rwa [he] at hpos

