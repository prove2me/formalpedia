-- Prove2me | solution 1 for LiCriterion.generating_function_on_finset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:50.345841+00:00
-- url     : https://prove2.me/submissions/d4f6d7fb-7847-4762-b496-7e0440f63a6b

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_04.hex_f6.Thm_LiCriterion_logDeriv_phi_finite
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (S : Finset ℂ) (hS0 : 0 ∉ S) (hS1 : ∀ ρ ∈ S, ρ ≠ (1 : ℂ)) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let fS := fun s => ∏ ρ ∈ S, (1 - s/ρ)
      let φS := fun w => fS (1/(1-w))
      logDeriv φS z
        = ∑ ρ ∈ S, (1/(1 - z) - 1/((1 - 1/ρ) - z)) := by
  classical
  -- Neighborhood where |z|<1
  have evBall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := by
    have : IsOpen {z : ℂ | ‖z‖ < 1} :=
      (isOpen_lt continuous_norm (continuous_const : Continuous fun _ : ℂ => (1 : ℝ)))
    exact IsOpen.mem_nhds this (by simp)
  -- Neighborhood avoiding all finitely many points z = 1 - 1/ρ
  have evSafe : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ ρ ∈ S, z ≠ 1 - 1/ρ := by
    -- For each ρ, 1 - 1/ρ ≠ 0 since ρ ≠ 1 by hS1, hence {z | z ≠ 1 - 1/ρ}
    -- is an open neighborhood of 0. Intersect finitely many such neighborhoods.
    have hEach : ∀ ρ ∈ S, ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 1 - 1/ρ := by
      intro ρ hρ
      have hρ1 : ρ ≠ 1 := hS1 ρ hρ
      have hne : (1 : ℂ) - 1/ρ ≠ 0 := by
        intro h
        have : 1/ρ = 1 := by simpa [sub_eq_add_neg] using sub_eq_zero.mp h
        have : ρ = 1 := by
          field_simp at this
          simpa using this
        exact hρ1 this
      have hopen : IsOpen {z : ℂ | z ≠ 1 - 1/ρ} :=
        (isClosed_singleton (x := (1 - 1/ρ))).isOpen_compl
      have hmem : (0 : ℂ) ∈ {z : ℂ | z ≠ 1 - 1/ρ} := by
        have : 0 ≠ 1 - 1/ρ := by simpa [ne_comm] using hne
        simpa using this
      exact IsOpen.mem_nhds hopen hmem
    -- Combine over finite S
    exact (Finset.eventually_all S).2 hEach
  -- Use the finite log-derivative identity on this neighborhood
  filter_upwards [evBall, evSafe] with z hz_ball hz_safe
  -- Expand definitions
  simp only
  -- Apply the finite lemma at z
  have :
      let fS := fun s => ∏ ρ ∈ S, (1 - s/ρ)
      let φS := fun w => fS (1/(1-w))
      logDeriv φS z
        = ∑ ρ ∈ S, (1/(1 - z) - 1/((1 - 1/ρ) - z)) := by
    intro fS φS
    exact logDeriv_phi_finite S hS0 hz_ball (by
      intro ρ hρ; exact hz_safe ρ hρ)
  simpa using this
end LiCriterion
