-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_clip_second_at_minimum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:48:16.916976+00:00
-- url     : https://prove2.me/submissions/67146bac-75a6-46a4-9e2d-d29bad9cce6f

import Theorems.hex_e1.hex_99.Thm_LoeffenRenaud2010_Bridges_barrier_clip_derivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (htan : HasDerivAt g 1 b) (hD : ∀ t > 0, t < b → DifferentiableAt ℝ g t)
    (h2 : DifferentiableAt ℝ (deriv g) b)
    (hmin : ∀ᶠ t in 𝓝 b, 1 ≤ deriv g t) :
    let v := fun t => if t ≤ b then g t else t-b+g b
    iteratedDeriv 2 g b=0 ∧ iteratedDeriv 2 v b=0 := by
  let v := fun t => if t ≤ b then g t else t-b+g b
  have hh : IsLocalMin (deriv g) b := by
    change ∀ᶠ t in 𝓝 b, deriv g b ≤ deriv g t
    rw [htan.deriv]
    exact hmin
  have h0 := hh.hasDerivAt_eq_zero h2.hasDerivAt
  have hG : HasDerivAt (deriv g) 0 b := h0 ▸ h2.hasDerivAt
  obtain ⟨hl,hr⟩ := LoeffenRenaud2010.Bridges.barrier_clip_derivative g b htan hD
  have hV0 : deriv v b=1 := (hr b le_rfl).deriv
  have hVL : HasDerivWithinAt (deriv v) 0 (Iio b) b := by
    apply hG.hasDerivWithinAt.congr_of_eventuallyEq
    · have hpos : Ioi (0 : ℝ) ∈ 𝓝[Iio b] b := nhdsWithin_le_nhds (Ioi_mem_nhds hb)
      filter_upwards [hpos,self_mem_nhdsWithin (s := Iio b) (a := b)] with t ht ht'
      exact (hl t ht ht').deriv
    · rw [hV0,htan.deriv]
  have hVR : HasDerivWithinAt (deriv v) 0 (Ioi b) b := by
    apply (hasDerivWithinAt_const b (Ioi b) (1 : ℝ)).congr
    · intro t ht
      exact (hr t (mem_Ioi.mp ht).le).deriv
    · exact hV0
  have hV : HasDerivAt (deriv v) 0 b :=
    hasDerivAt_iff_tendsto_slope_left_right.mpr
      ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hVL,
        (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hVR⟩
  change iteratedDeriv 2 g b=0 ∧ iteratedDeriv 2 v b=0
  simp only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  exact ⟨h0,hV.deriv⟩
