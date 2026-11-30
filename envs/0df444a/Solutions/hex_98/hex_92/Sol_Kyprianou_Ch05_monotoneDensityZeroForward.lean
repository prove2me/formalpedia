-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensityZeroForward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:14.874551+00:00
-- url     : https://prove2.me/submissions/7603ad0a-5be5-4106-b487-b7492cab981f

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_59.hex_0b.Thm_Kyprianou_Ch05_monotoneDensityForwardFilter
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
theorem solution
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L) (hRho : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hMeasurable : Measurable u)
    (hLocallyFinite : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hEventuallyMonotone : UltimatelyMonotoneAtZero u) :
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) →
    Tendsto (fun x : Real => u x / (x ^ (rho - 1) * L x / Real.Gamma rho)) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) := by
  intro h
  apply monotoneDensityForwardFilter U u L rho (nhdsWithin (0 : Real) (Ioi 0))
    self_mem_nhdsWithin hL.1 hRho hDensity hNonnegative hLocallyFinite
  · intro a ha
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hi : Tendsto (fun x : Real => x) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hi.const_mul a
    · filter_upwards [self_mem_nhdsWithin (a := (0 : Real)) (s := Ioi 0)] with x hx
      exact mul_pos ha hx
  · intro a ha
    simpa using hL.2 a ha
  · intro a b ha ha1 hb
    obtain ⟨delta,hd,hmono⟩ := hEventuallyMonotone
    have hb0 : 0 < b := by linarith
    have hsmall : ∀ᶠ x : Real in nhdsWithin (0 : Real) (Ioi 0), x < delta/b :=
      (eventually_lt_nhds (div_pos hd hb0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (a := (0 : Real)) (s := Ioi 0),hsmall] with x hx hs
    have hsub : Icc (a*x) (b*x) ⊆ Ioc 0 delta := fun z hz =>
      ⟨(mul_pos ha hx).trans_le hz.1, hz.2.trans (by nlinarith [(lt_div_iff₀ hb0).mp hs])⟩
    exact hmono.imp (fun h => h.mono hsub) (fun h => h.mono hsub)
  · exact h
