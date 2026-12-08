-- Prove2me | solution 1 for Noba2018.Periodic.scale_preliminaries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:46:16.508875+00:00
-- url     : https://prove2.me/submissions/442c6aba-88c7-4b59-ac20-ba1146a183a4

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_77.hex_1f.Thm_Noba2018_Periodic_Bridges_rightSecantOfFiniteDerivative
import Theorems.hex_03.hex_62.Thm_AvramDividend_Classical_gaussian_scale_right_derivative_of_positive_esscher_root
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Theorems.hex_5e.hex_7d.Thm_Noba2018_Periodic_Bridges_finiteNegativeActivityBV
import Theorems.hex_82.hex_eb.Thm_Noba2018_Periodic_Bridges_finiteActivityActualOriginSecant
import Theorems.hex_e2.hex_ff.Thm_Noba2018_Periodic_Bridges_bvInfiniteOriginSecant
import Theorems.hex_4a.hex_26.Thm_Noba2018_Periodic_Bridges_actualPureJumpExponentDoubling
import Theorems.hex_63.hex_35.Thm_Noba2018_Periodic_Bridges_pureJumpOriginSecantOfGrowth
import Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
import Theorems.hex_71.hex_fa.Thm_Noba2018_Periodic_Bridges_actualTiltedScaleLimit
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem gaussianOriginSecantLocal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hσ : 0 < L.σ) : rightSlopeZero W = ((2/L.σ^2 : ℝ) : EReal) := by
  obtain ⟨hp,hroot,_⟩ := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL q hq
  have h := gaussian_scale_right_derivative_of_positive_esscher_root L q hq W hW hσ
    (phi L q) hp hroot.1.2
  have hs := Noba2018.Periodic.Bridges.rightSecantOfFiniteDerivative W _ (by positivity) hW.2.2.1 h
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp hs).liminf_eq

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (_hV : IsScaleFunction L (q+r) V) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = q} (phi L q) ∧
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = q+r} (phi L (q+r)) ∧
    0 < phi L q ∧ phi L q < phi L (q+r) ∧
    (L.BoundedVariation → W 0 = 1/L.drift) ∧
    (¬ L.BoundedVariation → W 0 = 0) ∧
    (0 < L.σ → rightSlopeZero W = ((2/L.σ^2 : ℝ) : EReal)) ∧
    (L.σ = 0 → L.ν (Iio (0 : ℝ)) = ⊤ → rightSlopeZero W = ⊤) ∧
    (L.σ = 0 → L.ν (Iio (0 : ℝ)) < ⊤ →
      rightSlopeZero W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal)) ∧
    MonotoneOn (fun x => Real.exp (-phi L q*x)*W x) (Ici 0) ∧
    Tendsto (fun x => Real.exp (-phi L q*x)*W x) atTop
      (𝓝 (1/deriv L.ψ (phi L q))) := by
  obtain ⟨hp,hqRoot,hDom⟩ :=
    Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL q hq
  obtain ⟨hp',hrRoot,_⟩ :=
    Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  have hRootLt : phi L q < phi L (q+r) := (hDom _ hp'.le).2 (by
    rw [hrRoot.1.2]
    linarith)
  refine ⟨hqRoot,hrRoot,hp,hRootLt,
    Noba2018.Periodic.Bridges.boundedActualOrigin L hL q W hW,
    Noba2018.Periodic.Bridges.unboundedActualOrigin L q hq W hW,
    gaussianOriginSecantLocal L hL q hq W hW,
    ?_,?_,Noba2018.Periodic.Bridges.actualTiltedScaleLimit L hL q hq W hW⟩
  · intro hσ hν
    by_cases hBV : L.BoundedVariation
    · exact Noba2018.Periodic.Bridges.bvInfiniteOriginSecant L hL q hq W hW hBV hν
    · have hνs : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂L.ν) = ⊤ :=
        top_unique (le_of_not_gt fun h => hBV ⟨hσ,h⟩)
      have hdbl := Noba2018.Periodic.Bridges.actualPureJumpExponentDoubling L hσ hνs q hq.le
      have hA := (Noba2018.Periodic.gaussianExponentAsymptotics L).1
      rw [hσ] at hA
      have hA' : Tendsto (fun θ : ℝ => L.ψ θ/θ^2) atTop (𝓝 0) := by simpa using hA
      have hi : Tendsto (fun θ : ℝ => θ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hqA : Tendsto (fun θ : ℝ => q/θ^2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv,inv_pow] using (hi.pow 2).const_mul q
      have hD : Tendsto (fun θ : ℝ => (L.ψ θ-q)/θ^2) atTop (𝓝 0) := by
        simpa only [sub_div,sub_zero] using hA'.sub hqA
      exact Noba2018.Periodic.Bridges.pureJumpOriginSecantOfGrowth L hL q hq W hW
        (Noba2018.Periodic.Bridges.unboundedActualOrigin L q hq W hW hBV) hdbl hD
  · intro hσ hf
    exact Noba2018.Periodic.Bridges.finiteActivityActualOriginSecant L hL q hq W hW
      (Noba2018.Periodic.Bridges.finiteNegativeActivityBV L hσ hf) hf
