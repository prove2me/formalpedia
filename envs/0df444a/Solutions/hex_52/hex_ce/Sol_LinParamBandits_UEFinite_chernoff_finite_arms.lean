-- Prove2me | solution 1 for LinParamBandits.UEFinite.chernoff_finite_arms
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T07:19:14.688698+00:00
-- url     : https://prove2.me/submissions/ea39b532-f6b8-45da-bab6-b3a68dd78685

import Mathlib
import Definitions.hex_ec.hex_77.Def_LinParamBandits_UEFinite_Model
import Definitions.hex_75.hex_c6.Def_LinParamBandits_UEFinite_UEPolicy
import Theorems.hex_46.hex_2d.Thm_LinParamBandits_UEGeneral_chernoff_finite_arms

open MeasureTheory ProbabilityTheory

namespace LinParamBanditsUEFiniteAux
open LinParamBandits.UEFinite

theorem assumption1_of {r : ℕ} {𝒰 : Set (LinParamBandits.LowerBound.Vec r)}
    {ν : Kernel (LinParamBandits.LowerBound.Vec r) ℝ} {b : Fin r → LinParamBandits.LowerBound.Vec r}
    {σ₀ ū lam₀ : ℝ} (hσ₀ : 0 < σ₀) (hū : 0 < ū) (hlam₀ : 0 < lam₀)
    (hnoise : NoiseAssumption 𝒰 ν σ₀) (harms : ArmAssumption 𝒰 b ū lam₀) :
    LinParamBandits.UEGeneral.Assumption1 𝒰 ν b σ₀ ū lam₀ :=
  { σ₀_pos := hσ₀, ubar_pos := hū, lam0_pos := hlam₀
    mean_zero := fun u hu => (hnoise u hu).1
    mgf_le := fun u hu => (hnoise u hu).2
    norm_le := harms.1, b_mem := harms.2.1
    b_linearIndependent := harms.2.2.1, b_minEig := harms.2.2.2 }

theorem isUE_of {r : ℕ} {𝒰 : Set (LinParamBandits.LowerBound.Vec r)}
    {b : Fin r → LinParamBandits.LowerBound.Vec r} {σ₀ ū lam₀ : ℝ}
    {ψ : LinParamBandits.UEGeneral.Policy r} (hψ : IsUE 𝒰 b σ₀ ū lam₀ ψ) :
    LinParamBandits.UEGeneral.IsUE 𝒰 b σ₀ ū lam₀ ψ :=
  { act_mem := hψ.1
    act_init := hψ.2.1
    act_argmax := fun t ht h _ v hv => hψ.2.2 t h ht v hv }

end LinParamBanditsUEFiniteAux

open LinParamBandits.UEFinite LinParamBanditsUEFiniteAux in
theorem solution
    (σ₀ ū lam₀ : ℝ) (hσ₀ : 0 < σ₀) (hū : 0 < ū) (hlam₀ : 0 < lam₀)
    (r : ℕ) (hr : 2 ≤ r) (𝒰 : Set (LinParamBandits.LowerBound.Vec r)) (h𝒰fin : 𝒰.Finite) (h𝒰ne : 𝒰.Nonempty)
    (ν : Kernel (LinParamBandits.LowerBound.Vec r) ℝ) (hν : IsMarkovKernel ν) (hnoise : NoiseAssumption 𝒰 ν σ₀)
    (b : Fin r → LinParamBandits.LowerBound.Vec r) (harms : ArmAssumption 𝒰 b ū lam₀)
    (ψ : LinParamBandits.UEGeneral.Policy r) (hψ : IsUE 𝒰 b σ₀ ū lam₀ ψ)
    (t : ℕ) (ht : r ≤ t) (x z : LinParamBandits.LowerBound.Vec r) (ζ : ℝ) (hζ : 0 < ζ) :
    LinParamBandits.UEGeneral.histMeasure ν z ψ t {h | inner ℝ x (LinParamBandits.UEGeneral.Zhat h - z) > ζ * σ₀ * normC h x} ≤
        ENNReal.ofReal ((t : ℝ) ^ (5 * 𝒰.ncard) * Real.exp (-ζ ^ 2 / 2)) ∧
    LinParamBandits.UEGeneral.histMeasure ν z ψ t {h | inner ℝ (ψ.act t h - x) (LinParamBandits.UEGeneral.Zhat h - z) >
        ζ * σ₀ * normC h (ψ.act t h - x)} ≤
        ENNReal.ofReal ((t : ℝ) ^ (5 * 𝒰.ncard) * Real.exp (-ζ ^ 2 / 2)) := by
  have := hν
  exact LinParamBandits.UEGeneral.chernoff_finite_arms hr h𝒰fin.isCompact h𝒰ne
    (assumption1_of hσ₀ hū hlam₀ hnoise harms) (isUE_of hψ) h𝒰fin t ht x z ζ hζ
