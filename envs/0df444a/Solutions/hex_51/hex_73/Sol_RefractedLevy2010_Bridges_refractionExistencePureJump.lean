-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractionExistencePureJump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:27:41.971602+00:00
-- url     : https://prove2.me/submissions/79b96462-8cfa-4d19-8c96-cde3172f0906

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_93.hex_90.Thm_RefractedLevy2010_Bridges_ubvCharacteristicWitness
import Theorems.hex_1b.hex_aa.Thm_RefractedLevy2010_Bridges_levyTripletPhase
import Theorems.hex_57.hex_d4.Thm_RefractedLevy2010_Bridges_phaseNonconcentration
import Theorems.hex_ac.hex_ad.Thm_RefractedLevy2010_Bridges_adaptedAvoidanceExistence
import Theorems.hex_f9.hex_bc.Thm_AvramDividend_Classical_unbounded_psi_discount_denominator_eventually_linear

open MeasureTheory ProbabilityTheory Set Filter Complex AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hσ : X.σ = 0) (hUBV : ¬ X.BoundedVariation)
    (b x : ℝ) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U := by
  letI := X.isProbability
  obtain ⟨θ,hθ,hψ⟩ := unbounded_psi_discount_denominator_eventually_linear X hUBV 0 le_rfl 1
  have hpos : 0 < X.ψ θ := lt_of_lt_of_le zero_lt_one hθ |>.trans
    (by simpa only [one_mul,add_zero] using hψ θ le_rfl)
  obtain ⟨T,_,hN,hI,hChar⟩ := RefractedLevy2010.Bridges.ubvCharacteristicWitness X θ
    (zero_le_one.trans hθ) hpos hσ hUBV
  let ψ := Kyprianou.Ch01.levyTripleExponent T
  obtain ⟨hψc,hψ0,hψlim⟩ := RefractedLevy2010.Bridges.levyTripletPhase T hN hI
  let Y (t : ℝ) (ω : Ω) := X.X t.toNNReal ω/t
  let phase (t ξ : ℝ) := ((t : ℂ)*ψ (ξ/t)).im
  let amp (t ξ : ℝ) := ((t : ℂ)*ψ (ξ/t)).re
  have hYm (t : ℝ) : Measurable (Y t) :=
    ((X.adapted t.toNNReal).mono (𝓕.le _) le_rfl).div_const t
  have hPh (t : ℝ) : Continuous (phase t) := by
    exact continuous_im.comp (continuous_const.mul (hψc.comp (continuous_id.div_const t)))
  have hPh0 (t : ℝ) : phase t 0 = 0 := by simp [phase,ψ,hψ0]
  have hcos (t ξ : ℝ) (ht : 0 < t) :
      (∫ ω, Real.cos (ξ*Y t ω) ∂P) = Real.exp (amp t ξ)*Real.cos (phase t ξ) := by
    have hm : Measurable (X.X t.toNNReal) := (X.adapted t.toNNReal).mono (𝓕.le _) le_rfl
    let g (z : ℝ) := Complex.exp (((ξ/t : ℝ) : ℂ) * (z : ℂ) * I)
    have hg : Continuous g := by unfold g; fun_prop
    have H := hChar t.toNNReal (ξ/t)
    rw [Real.coe_toNNReal _ ht.le,charFun_apply_real] at H
    change (∫ z,g z ∂P.map (X.X t.toNNReal)) = _ at H
    rw [integral_map hm.aemeasurable hg.measurable.aestronglyMeasurable] at H
    have hIi : Integrable (fun ω => g (X.X t.toNNReal ω)) P :=
      (integrable_const (1 : ℝ)).mono (hg.measurable.comp hm).aestronglyMeasurable
        (Eventually.of_forall fun ω => by simp [g,Complex.norm_exp,Complex.mul_re,Complex.mul_im])
    have Hre : (∫ ω, (g (X.X t.toNNReal ω)).re ∂P) = Real.exp (amp t ξ)*Real.cos (phase t ξ) := by
      have hRe : (∫ ω, (g (X.X t.toNNReal ω)).re ∂P) = (∫ ω, g (X.X t.toNNReal ω) ∂P).re := integral_re hIi
      rw [hRe,H,Complex.exp_re]
    rw [← Hre]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    dsimp only [g]
    rw [Complex.exp_re]
    simp [Complex.mul_im,Complex.mul_re,Y]
    apply congrArg Real.cos
    ring
  have hbad := RefractedLevy2010.Bridges.phaseNonconcentration P Y hYm phase amp hPh0 hPh hψlim hcos δ
  apply RefractedLevy2010.Bridges.adaptedAvoidanceExistence X hcomplete δ b x hδ.1.le
  intro H
  apply hbad
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  congr 1
  ext ω
  change (|X.X t.toNNReal ω| ≤ δ*t) ↔ (|X.X t.toNNReal ω/t| ≤ δ)
  have ht' : 0 < t := mem_Ioi.mp ht
  rw [abs_div,abs_of_pos ht',div_le_iff₀ ht']
