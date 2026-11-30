-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_grid_terminal_telescope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:40:39.244344+00:00
-- url     : https://prove2.me/submissions/8b52e512-6e0e-49e4-85f7-ecc2219c40e5

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (v : ℕ → ℝ≥0) (N : ℕ) (θ : ℝ≥0)
    (hv : Monotone v) (h0 : v 0 = 0) (hN : v N = θ)
    (hθ : 0 < θ) (z : ℝ) :
    (∑ i ∈ Finset.range N, if v i < v (i+1) ∧ v (i+1) = θ then z else 0) = z := by 
  classical
  let f : ℕ → ℝ := fun i => if v i = θ then z else 0
  have he : ∀ i ∈ Finset.range N,
      (if v i < v (i+1) ∧ v (i+1) = θ then z else 0) = f (i+1) - f i := by
    intro i hi
    have hle := hv (Nat.le_succ i)
    have hmax : v (i+1) ≤ θ := hN ▸ hv (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    by_cases hr : v (i+1) = θ
    · by_cases hl : v i = θ
      · simp [f,hr,hl]
      · have hlt : v i < v (i+1) := lt_of_le_of_ne hle (fun h => hl (h.trans hr))
        have ht : v i < θ := hr ▸ hlt
        simp [f,hr,hl,ht]
    · have hl : v i ≠ θ := fun h => hr (le_antisymm hmax (h ▸ hle))
      simp [f,hr,hl]
  rw [Finset.sum_congr rfl he]
  have htel : ∀ j : ℕ, (∑ i ∈ Finset.range j, (f (i+1) - f i)) = f j - f 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ,ih]; ring
  rw [htel]
  simp [f,h0,hN,ne_of_lt hθ]
