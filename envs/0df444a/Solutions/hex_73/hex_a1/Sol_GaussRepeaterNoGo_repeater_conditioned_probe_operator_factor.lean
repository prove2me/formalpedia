-- Prove2me | solution 1 for GaussRepeaterNoGo.repeater_conditioned_probe_operator_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:17:34.245116+00:00
-- url     : https://prove2.me/submissions/551476df-911a-455b-b080-b16cd8ebaf5e

import Mathlib
import Theorems.hex_e7.hex_b5.Thm_GaussRepeaterNoGo_repeater_conditioned_probe_fractionally_extendible
import Theorems.hex_fb.hex_23.Thm_GaussRepeaterNoGo_gaussian_branch_operator_factor
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace

open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo
theorem _root_.solution {N s K : ℕ} (γ : Fin (s+2) → ℝ)
    (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1) (hη : 0 < ∏ i, γ i)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hA : IsPureLoss N (∏ i, γ i) A)
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (ρ : State (Occupation (Fin N) × Occupation (Fin N)))
    (V : OscillatorCovariance (Fin N ⊕ Fin N)) (hV : V.transpose = V)
    (d : (Fin N ⊕ Fin N) × Fin 2 → ℝ)
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)
        (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)) ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))) :
    ∀ᵐ x, ∃ (p : ℝ) (σ : State (Occupation (Fin N) × Occupation (Fin N)))
      (T : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      0 < p ∧ IsTraceClassChannel T ∧ tensorApply (R x) ρ.coefficients =
        (p : ℂ) • tensorApply T (tensorApply A σ.coefficients) := by
  filter_upwards [repeater_conditioned_probe_fractionally_extendible γ hγ R hR ρ V hV d hρ] with x hx
  obtain ⟨p,τ,W,m,hp,hW,hKer,hCut,hτ⟩ := hx
  obtain ⟨σ,T,hT,hFactor⟩ := gaussian_branch_operator_factor hη A hA τ W hW m hτ hCut
  exact ⟨p,σ,T,hp,hT,hKer.trans (congrArg (fun Z => (p : ℂ) • Z) hFactor)⟩

end GaussRepeaterNoGo
