-- Prove2me | solution 1 for HKOT23.GKKT.bernstein_dimension_moment_ae
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:41.477857+00:00
-- url     : https://prove2.me/submissions/da787735-cf39-470c-acdd-24064be3a343

import Mathlib
import Theorems.hex_a3.hex_ea.Thm_HKOT23_GKKT_bernstein_dimension_moment
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (hRm : Measurable R)
    (B : ℝ) (hB : ∀ᵐ x ∂μ, R x ≤ B) (n p : ℕ) (hn : 0 < n) (hp : p ≤ n)
    (a : ℝ) (ha : 320*(n:ℝ) ≤ a)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < R x} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r)) :
    (∫ x, (R x)^(2*p) ∂μ) ≤ 2*(320*(n:ℝ)/a)^p := by
  let S := fun x => min (R x) (max B 0)
  have hS : ∀ x, 0 ≤ S x := fun x => le_min (hR x) (le_max_right _ _)
  have hSm : Measurable S := hRm.min measurable_const
  have hSB : ∀ x, S x ≤ max B 0 := fun x => min_le_right _ _
  have heq : S =ᵐ[μ] R := by
    filter_upwards [hB] with x hx
    exact min_eq_left (hx.trans (le_max_left _ _))
  have htailS : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < S x} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r) := by
    intro r hr
    have hs : {x | r < S x} ⊆ {x | r < R x} := by
      intro x hx
      change r < R x
      exact lt_of_lt_of_le hx (min_le_left (R x) (max B 0))
    exact (measureReal_mono hs (measure_ne_top μ _)).trans (htail r hr)
  have h := HKOT23.GKKT.bernstein_dimension_moment μ S hS hSm (max B 0) hSB n p hn hp a ha htailS
  have hi : (∫ x, (S x)^(2*p) ∂μ)=(∫ x, (R x)^(2*p) ∂μ) :=
    integral_congr_ae (heq.fun_comp (fun r : ℝ => r^(2*p)))
  rwa [hi] at h
