-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.IsoOpen.eventually_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:11:20.824136+00:00
-- url     : https://prove2.me/submissions/49587fdb-40ec-4c15-8a68-ad22c3c5348d

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_sq_near_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen
namespace GlobalTheory.CompanionTheory.SaGen.IsoOpen
theorem _root_.solution {X K : Type} [TopologicalSpace X] [NontriviallyNormedField K] [CompleteSpace K]
    (h2 : (2 : K) ≠ 0) (s g n : X → K) (x₀ : X) (cs : Continuous s) (cg : Continuous g) (cn : Continuous n)
    (s0 : s x₀ = 2) (g0 : g x₀ = -2) (n0 : n x₀ = 0) :
    ∀ᶠ p in 𝓝 x₀, s p ≠ 0 ∧ s p * g p - n p ≠ 0 ∧ ∃ t : K, t * t * (s p * g p - n p) = -(s p * s p) := by
  have hD0 : s x₀ * g x₀ - n x₀ ≠ 0 := by
    rw [s0, g0, n0]
    intro h
    exact mul_ne_zero h2 h2 (by linear_combination -h)
  have cD : Continuous fun p => s p * g p - n p := (cs.mul cg).sub cn
  have hq : ContinuousAt (fun p => -(s p * s p) / (s p * g p - n p)) x₀ :=
    ((cs.mul cs).neg.continuousAt).div cD.continuousAt hD0
  have q0 : -(s x₀ * s x₀) / (s x₀ * g x₀ - n x₀) = 1 := by
    rw [div_eq_one_iff_eq hD0, s0, g0, n0]
    ring
  have e1 : ∀ᶠ p in 𝓝 x₀, ∃ t : K, t * t = -(s p * s p) / (s p * g p - n p) := by
    have ht : Filter.Tendsto (fun p => -(s p * s p) / (s p * g p - n p)) (𝓝 x₀) (𝓝 1) := by
      have := hq.tendsto
      rwa [q0] at this
    exact ht.eventually (sq_near_one h2)
  have e2 : ∀ᶠ p in 𝓝 x₀, s p ≠ 0 := cs.continuousAt.eventually_ne (by rw [s0]; exact h2)
  have e3 : ∀ᶠ p in 𝓝 x₀, s p * g p - n p ≠ 0 := cD.continuousAt.eventually_ne hD0
  filter_upwards [e1, e2, e3] with p h1 h2' h3'
  obtain ⟨t, ht⟩ := h1
  exact ⟨h2', h3', t, by rw [ht, div_mul_cancel₀ _ h3']⟩
end GlobalTheory.CompanionTheory.SaGen.IsoOpen
