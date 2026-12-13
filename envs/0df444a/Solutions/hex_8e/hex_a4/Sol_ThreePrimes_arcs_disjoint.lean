-- Prove2me | solution 1 for ThreePrimes.arcs_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:26:13.804618+00:00
-- url     : https://prove2.me/submissions/0805c385-21f3-42b8-8157-06d3131ba7fa

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs
import Theorems.hex_12.hex_84.Thm_ThreePrimes_distInt_frac_sub_ge

section
open Finset

namespace ElliottHalberstam

theorem distInt_le_abs_sub_intCast (x : ℝ) (z : ℤ) : distInt x ≤ |x - z| := round_le x z

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

section
open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical

namespace ThreePrimes

theorem distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  calc distInt (x - y) ≤ |x - y - ((round x - round y : ℤ) : ℝ)| :=
        distInt_le_abs_sub_intCast _ _
    _ = |(x - round x) - (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_sub _ _
    _ = distInt x + distInt y := rfl

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes
theorem solution {M N L P : ℕ} (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N) :
    (arcIdx P : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (arc M N L) := by
  intro x hx y hy hxy
  rw [Function.onFun, Finset.disjoint_left]
  intro j hjx hjy
  simp only [arc, mem_filter] at hjx hjy
  have h := distInt_sub_le ((j : ℝ) / M - (y.2 : ℝ) / y.1) ((j : ℝ) / M - (x.2 : ℝ) / x.1)
  have hsub : ((j : ℝ) / M - (y.2 : ℝ) / y.1) - ((j : ℝ) / M - (x.2 : ℝ) / x.1) =
      (x.2 : ℝ) / x.1 - (y.2 : ℝ) / y.1 := by ring
  rw [hsub] at h
  have hge := distInt_frac_sub_ge hx hy hxy
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hLP' : 2 * (L : ℝ) * P ^ 2 < N := by exact_mod_cast hLP
  have : 1 / (P : ℝ) ^ 2 ≤ 2 * ((L : ℝ) / N) := by linarith [hjx.2, hjy.2]
  rw [div_le_iff₀ (by positivity)] at this
  have : 1 ≤ 2 * L * P ^ 2 / (N : ℝ) := by
    calc (1 : ℝ) ≤ 2 * (L / N) * P ^ 2 := this
      _ = 2 * L * P ^ 2 / N := by ring
  rw [le_div_iff₀ hN] at this
  linarith
