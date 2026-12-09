-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.profileOriginHamiltonian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:20:08.212562+00:00
-- url     : https://prove2.me/submissions/5adf3c58-3787-4776-88c2-616d89ab81e2

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_cb.hex_86.Thm_Renaud2019_Parisian_Bridges_killedGeneratorZeroBV
import Theorems.hex_ca.hex_0e.Thm_Renaud2019_Parisian_Bridges_killedGeneratorZeroMatchingSlope
import Mathlib.Tactic

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (hp : 0 < p) (W : ℝ → ℝ) (b : ℝ) (hgb : 0 < parisianDeriv L p q W b) :
    let θ := phi L (p+q)
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    0 < θ → L.ψ θ = p+q →
    g 0 = θ-p*W 0 →
    (∀ x ≤ 0, f x = (g b)⁻¹*Real.exp (θ*x)) →
    HasDerivWithinAt f (g 0/g b) (Ici 0) 0 →
    (L.BoundedVariation → 0 < L.drift ∧ W 0 = 1/L.drift) →
    (0 < L.σ → W 0 = 0 ∧ boundarySecond f 0 =
      (if b = 0 then 0 else (θ*g 0-p*(2/L.σ^2))/g b)) →
    (0 < L.σ → b = 0 → p*(2/L.σ^2) ≤ θ^2) →
    (0 < L.σ ∨ L.BoundedVariation) → killedGenerator L p q f 0 ≤ 0 := by
  classical
  dsimp only
  intro hθ hψ hg0 hneg hD hBV hGauss hZero h
  let θ := phi L (p+q)
  let g := parisianDeriv L p q W
  let f := barrierProfile L p q W b
  let k := (g b)⁻¹
  change killedGenerator L p q f 0 ≤ 0
  have hgb' : g b ≠ 0 := hgb.ne'
  rcases h with hσ | hBV'
  · obtain ⟨hW0,hF2⟩ := hGauss hσ
    have hg : g 0 = θ := by change g 0 = θ; rw [show g 0 = θ-p*W 0 from hg0,hW0,mul_zero,sub_zero]
    have hR : HasDerivWithinAt f (θ*k) (Ici 0) 0 := by
      change HasDerivWithinAt f (g 0/g b) (Ici 0) 0 at hD
      rw [hg,div_eq_mul_inv] at hD
      exact hD
    rw [Bridges.killedGeneratorZeroMatchingSlope L f p q θ k hψ hneg hR]
    change boundarySecond f 0 = (if b = 0 then 0 else (θ*g 0-p*(2/L.σ^2))/g b) at hF2
    rw [hF2,hg]
    by_cases hz : b = 0
    · rw [if_pos hz]
      have hσ2 : 0 < L.σ^2 := by positivity
      have HH : (p*2)/L.σ^2 ≤ θ^2 := by rw [mul_div_assoc]; exact hZero hσ hz
      have hθ2 := (div_le_iff₀ hσ2).mp HH
      have hh : p ≤ L.σ^2/2*θ^2 := by nlinarith
      have hk : 0 ≤ k := inv_nonneg.mpr hgb.le
      calc
        _ = (p-L.σ^2/2*θ^2)*k := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hk
    · rw [if_neg hz]
      have hσ' : L.σ ≠ 0 := hσ.ne'
      have H : p*k+L.σ^2/2*((θ*θ-p*(2/L.σ^2))/g b-θ^2*k) = 0 := by
        unfold k
        field_simp [hgb',hσ']
        <;> ring
      exact H.le
  · obtain ⟨hd,hW0⟩ := hBV hBV'
    rw [Bridges.killedGeneratorZeroBV L f p q θ k (g 0/g b) hBV' hθ.le hψ hneg hD]
    change g 0 = θ-p*W 0 at hg0
    rw [hg0,hW0]
    have H : p*k+L.drift*((θ-p*(1/L.drift))/g b-θ*k) = 0 := by
      unfold k
      field_simp [hd.ne',hgb']
      <;> ring
    exact H.le
