-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compoundApproximationExponentLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:41.872596+00:00
-- url     : https://prove2.me/submissions/33818975-5385-4e18-be2d-02c6bc2ac0bb

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d1.hex_cd.Thm_RefractedLevy2010_Bridges_truncatedSpectrallyNegativeExponentLimit
import Theorems.hex_37.hex_48.Thm_RefractedLevy2010_Bridges_gaussianPoissonLaplaceLimit

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (r : ℕ → ℝ) (hr : ∀ n,0≤r n) (hR : Tendsto r atTop (𝓝 0))
    (v : ℕ → ℕ) (hv : ∀ n,0<v n) (hV : Tendsto v atTop atTop)
    (θ : ℝ) (hθ : 0≤θ) :
    Tendsto (fun n =>
      laplaceExponent X.c 0 (X.ν.restrict (Iic (-r n))) θ +
        (v n:ℝ)^2*(Real.exp (-(X.σ/(v n:ℝ))*θ)-1+(X.σ/(v n:ℝ))*θ)) atTop (𝓝 (X.ψ θ)) := by
  let w (n : ℕ) := v n-1
  have hw : Tendsto w atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [(tendsto_atTop.mp hV) (a+1)] with n hn
    dsimp [w]; omega
  have hw' (n : ℕ) : (w n:ℝ)+1=(v n:ℝ) := by
    dsimp only [w]
    rw [Nat.cast_sub (hv n),Nat.cast_one,sub_add_cancel]
  have hG := (Bridges.gaussianPoissonLaplaceLimit X.σ θ).comp hw
  simp only [Function.comp_def,hw'] at hG
  let C := X.σ^2*θ^2/2
  have hJ := (Bridges.truncatedSpectrallyNegativeExponentLimit X θ hθ r hr hR).sub_const C
  have H := hJ.add hG
  change Tendsto _ atTop (𝓝 (X.ψ θ-C+C)) at H
  rw [sub_add_cancel] at H
  refine H.congr fun n => ?_
  change laplaceExponent X.c X.σ (X.ν.restrict (Iic (-r n))) θ-C+_ = _
  have E : laplaceExponent X.c X.σ (X.ν.restrict (Iic (-r n))) θ-C =
      laplaceExponent X.c 0 (X.ν.restrict (Iic (-r n))) θ := by
    unfold laplaceExponent
    dsimp [C]
    ring
  rw [E]
  congr 2 <;> ring
