-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HolFamily.iteratedDeriv_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T12:38:15.243155+00:00
-- url     : https://prove2.me/submissions/d3325c2b-7209-472f-8200-1bfa846ca239

import Mathlib
import Definitions.hex_ff.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnIteratedDerivFamily
import Definitions.hex_da.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicFunctionalHolomorphicDerivative
import Theorems.hex_b6.hex_d5.Thm_GlobalTheory_CompanionTheory_HolFamily_continuousOn_deriv_param
import Theorems.hex_45.hex_69.Thm_GlobalTheory_CompanionTheory_HolFamily_deriv_param_invariant
import Theorems.hex_cd.hex_e3.Thm_GlobalTheory_CompanionTheory_HolFamily_hasDerivAt_functional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolFamily
namespace GlobalTheory.CompanionTheory.HolFamily
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
    (Lf : (G → ℂ) → ℂ)
    (hlin : ∀ (a : ℂ) (f f' : G → ℂ), Continuous f → Continuous f' →
      (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) → (∀ γ ∈ Γ, ∀ g, f' (γ * g) = f' g) →
      Lf (a • f + f') = a * Lf f + Lf f')
    {C : Set G} (hC : IsCompact C)
    (hb : ∀ (f : G → ℂ) (M : ℝ), Continuous f → (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) →
      (∀ x ∈ C, ‖f x‖ ≤ M) → ‖Lf f‖ ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (j : ℕ) :
    ∀ E : ℂ → G → ℂ, (∀ g, DifferentiableOn ℂ (E · g) U) →
      ContinuousOn (fun y : ℂ × G => E y.1 y.2) (U ×ˢ Set.univ) →
      (∀ z ∈ U, ∀ γ ∈ Γ, ∀ g, E z (γ * g) = E z g) →
      ∀ z ∈ U, iteratedDeriv j (fun z => Lf (E z)) z = Lf fun g => iteratedDeriv j (E · g) z := by
  induction j with
  | zero =>
    intro E _ _ _ z _
    simp
  | succ j ih =>
    intro E hd hc hinv z hz
    have key := ih (fun z g => deriv (E · g) z) (fun g => (hd g).deriv hU)
      (continuousOn_deriv_param hU hd hc) (deriv_param_invariant Γ hU hinv) z hz
    have hloc : deriv (fun z => Lf (E z)) =ᶠ[𝓝 z] fun z => Lf (fun g => deriv (E · g) z) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (hasDerivAt_functional Γ Lf hlin hC hb hU hd hc hinv hw).deriv
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq j hloc, key]
    congr 1
    funext g
    rw [iteratedDeriv_succ']
end GlobalTheory.CompanionTheory.HolFamily
