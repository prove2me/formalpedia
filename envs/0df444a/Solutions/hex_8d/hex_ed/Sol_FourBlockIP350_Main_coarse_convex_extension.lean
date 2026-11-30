-- Prove2me | solution 1 for FourBlockIP350.Main.coarse_convex_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:03:10.392246+00:00
-- url     : https://prove2.me/submissions/8b07e2a8-0e05-43e5-ade5-e28aa3f8588d

import Mathlib
import Definitions.hex_0c.hex_04.Def_FourBlockIP350_Main_LatticeConvexity
import Theorems.hex_c4.hex_28.Thm_FourBlockIP350_Main_finite_envelope

open FourBlockIP350.Main
open scoped BigOperators

theorem solution {k : ℕ} (hk : 0 < k) (h : ZVec k → ℝ)
    (hh : MidpointConvex h) (τ : ZVec k) :
    ConvexExtensible (fun v => h (τ + (k : ℤ) • v)) := by
  set h' : ZVec k → ℝ := fun u => h (τ + u) with hh'
  have hmc : MidpointConvex h' := by
    intro a b w hab
    have := hh (τ + a) (τ + b) (τ + w) (by rw [smul_add, ← hab]; abel)
    simpa [hh'] using this
  obtain ⟨_, hconv, hval⟩ := finite_envelope hk h' hmc
  let g : RVec k →ₗ[ℝ] RVec k := (k : ℝ) • LinearMap.id
  refine ⟨(fun z => (ConvexEnvelope h' z).toReal) ∘ g, ?_, ?_⟩
  · have := hconv.comp_linearMap g
    simpa using this
  · intro x
    have hx : g (realVec x) = realVec ((k : ℤ) • x) := by
      funext j; simp [g, realVec]
    simp only [Function.comp_apply, hx]
    rw [hval _ ⟨x, rfl⟩]
    simp [hh']
