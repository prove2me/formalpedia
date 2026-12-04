-- Prove2me | solution 1 for FiniteEnergyPlane.eventually_eq_of_hasFDerivAt_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:01:58.566466+00:00
-- url     : https://prove2.me/submissions/97430515-19de-496b-b8cd-5e86680ef3d9

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace



set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology Asymptotics

theorem eventually_eq_of_hasFDerivAt_of_injective_aux {α E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x)
    (hinj : Function.Injective f') {l : Filter α} {p : α → E} (hp : Tendsto p l (𝓝 x))
    (heq : ∀ᶠ a in l, f (p a) = f x) : ∀ᶠ a in l, p a = x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (f' : E →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot.mpr hinj)
  -- a bound `‖v‖ ≤ C ‖f' v‖`
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ v : E, ‖v‖ ≤ C * ‖f' v‖ := by
    let gr : LinearMap.range (f' : E →ₗ[ℝ] F) →ₗ[ℝ] E :=
      g.domRestrict (LinearMap.range (f' : E →ₗ[ℝ] F))
    let gc : LinearMap.range (f' : E →ₗ[ℝ] F) →L[ℝ] E := LinearMap.toContinuousLinearMap gr
    refine ⟨‖gc‖ + 1, by positivity, fun v => ?_⟩
    have hv : gc ⟨f' v, v, rfl⟩ = v := by
      have e1 : gc ⟨f' v, v, rfl⟩ = g (f' v) := rfl
      rw [e1]
      exact congrArg (fun h : E →ₗ[ℝ] E => h v) hg
    calc ‖v‖ = ‖gc ⟨f' v, v, rfl⟩‖ := by rw [hv]
      _ ≤ ‖gc‖ * ‖(⟨f' v, v, rfl⟩ : LinearMap.range (f' : E →ₗ[ℝ] F))‖ := gc.le_opNorm _
      _ = ‖gc‖ * ‖f' v‖ := rfl
      _ ≤ (‖gc‖ + 1) * ‖f' v‖ := by gcongr; linarith
  have ho := hf.isLittleO.comp_tendsto hp
  have hε : (0 : ℝ) < 1 / (2 * C) := by positivity
  filter_upwards [ho.def hε, heq] with a ha hae
  simp only [Function.comp, hae, sub_self, zero_sub, norm_neg] at ha
  have h1 := hC (p a - x)
  have h2 : ‖p a - x‖ ≤ ‖p a - x‖ / 2 := by
    calc ‖p a - x‖ ≤ C * ‖f' (p a - x)‖ := h1
      _ ≤ C * (1 / (2 * C) * ‖p a - x‖) := by gcongr
      _ = ‖p a - x‖ / 2 := by field_simp
  have : ‖p a - x‖ = 0 := by linarith [norm_nonneg (p a - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

theorem solution {α E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x)
    (hinj : Function.Injective f') {l : Filter α} {p : α → E} (hp : Tendsto p l (𝓝 x))
    (heq : ∀ᶠ a in l, f (p a) = f x) : ∀ᶠ a in l, p a = x :=
  eventually_eq_of_hasFDerivAt_of_injective_aux hf hinj hp heq
