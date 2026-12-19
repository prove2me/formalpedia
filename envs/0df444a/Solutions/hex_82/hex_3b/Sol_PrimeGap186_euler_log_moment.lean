-- Prove2me | solution 1 for PrimeGap186.euler_log_moment
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:56:23.296745+00:00
-- url     : https://prove2.me/submissions/d1c20275-952e-4f4f-8087-01ad77a505ce

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set Filter
open scoped Topology
theorem solution :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t)) = -Real.eulerMascheroniConstant := by
  let f := fun t : ℝ => Real.log t * Real.exp (-t)
  have he : Complex.Gamma =ᶠ[𝓝 (1:ℂ)] Complex.GammaIntegral := by
    have ho : IsOpen {s : ℂ | 0 < s.re} :=
      Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [ho.mem_nhds (show (1:ℂ) ∈ {s : ℂ | 0 < s.re} by simp)] with s hs
    exact Complex.Gamma_eq_integral hs
  have hd := (Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)).congr_of_eventuallyEq he
  have hv := hd.unique Complex.hasDerivAt_Gamma_one
  have hr : (∫ t in Ioi 0, f t) = -Real.eulerMascheroniConstant := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_neg]
    simpa [f] using hv
  refine ⟨?_, hr⟩
  by_contra h
  have hz : (∫ t in Ioi 0, f t) = 0 := integral_undef h
  linarith [Real.one_half_lt_eulerMascheroniConstant]
