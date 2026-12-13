-- Prove2me | solution 1 for RefractedLevy2010.example1Corrected
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:11:27.041964+00:00
-- url     : https://prove2.me/submissions/eb3d83fd-5f01-4a57-a7d5-049151c2ed42

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_25.hex_30.Thm_RefractedLevy2010_theorem5_ruin
import Theorems.hex_9a.hex_f6.Thm_RefractedLevy2010_Bridges_mittagLefflerRealSummable
import Theorems.hex_f6.hex_bf.Thm_RefractedLevy2010_Bridges_stableScaleLaplaceIdentification
import Theorems.hex_69.hex_28.Thm_RefractedLevy2010_Bridges_stableScaleWExpression
import Theorems.hex_b9.hex_38.Thm_RefractedLevy2010_Bridges_finiteMeanFromNonnegativeLaplace
import Theorems.hex_ea.hex_e2.Thm_RefractedLevy2010_Bridges_levyMeanFromMarginalLaplace
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (α c : ℝ) (hα : 1 < α) (hα2 : α < 2) (hc : δ < c)
    (hψ : ∀ θ ≥ (0 : ℝ), X.ψ θ = Real.rpow θ α + c*θ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    (∀ y : ℝ, Summable
      (fun n : ℕ => y^n / Real.Gamma ((α-1)*(n : ℝ)+1))) ∧
    IsScaleFunction X 0 (stableScale α c) ∧
    IsScale (fun θ => X.ψ θ - δ*θ) 0 (stableScale α (c-δ)) ∧
    exitValue P 0 (lower U 0) Set.univ =
      1 - (c-δ)/(c-δ+δ*mittagLeffler (α-1) (-c*Real.rpow b (α-1))) *
        (1-mittagLeffler (α-1) (-c*Real.rpow x (α-1)) +
          c*δ*(α-1)/(c-δ) * (∫ y in b..x,
            (if 0 ≤ x-y then
              1-mittagLeffler (α-1) (-(c-δ)*Real.rpow (x-y) (α-1)) else 0) *
            deriv (mittagLeffler (α-1)) (-c*Real.rpow y (α-1)) *
              Real.rpow y (α-2))) := by
  letI := X.isProbability
  have hc0 : 0 < c := hδ.1.trans hc
  have hc' : 0 < c-δ := sub_pos.mpr hc
  obtain ⟨W,V,p,r,hW,hV,_,_,_⟩ := RefractedLevy2010.scalePair X δ hδ 0 le_rfl
  have hW' : IsScale X.ψ 0 W := by simpa only [IsScale,IsScaleFunction,neg_mul] using hW
  have hVψ (θ : ℝ) (hθ : 0 ≤ θ) : X.ψ θ-δ*θ = θ^α+(c-δ)*θ := by
    rw [hψ θ hθ,Real.rpow_eq_pow]
    ring
  have ew := Bridges.stableScaleLaplaceIdentification α c hα hc0 X.ψ W hψ hW'
  have ev := Bridges.stableScaleLaplaceIdentification α (c-δ) hα hc' (fun θ => X.ψ θ-δ*θ) V hVψ hV
  rw [ew] at hW
  rw [ev] at hV
  refine ⟨Bridges.mittagLefflerRealSummable (α-1) (sub_pos.mpr hα),hW,hV,?_⟩
  have hMeanI : Integrable (X.X 1) P := by
    apply Bridges.finiteMeanFromNonnegativeLaplace P (X.X 1) ((X.adapted 1).mono (𝓕.le 1) le_rfl)
    · intro s hs
      exact (X.laplace 1 s hs.le).1
    · intro s hs
      have hS := (X.laplace 1 s hs.le).2
      change (∫ ω,Real.exp (s*X.X 1 ω) ∂P) = Real.exp (((1:ℝ≥0):ℝ)*(X.ψ s)) at hS
      rw [hS,NNReal.coe_one,one_mul,Real.one_le_exp_iff,hψ s hs.le]
      exact add_nonneg (Real.rpow_nonneg hs.le _) (mul_nonneg hc0.le hs.le)
  have hMz := Bridges.levyMeanFromMarginalLaplace X hMeanI
  have hrp := Real.hasDerivAt_rpow_const (x := 0) (p := α) (Or.inr hα.le)
  have hd0 : α*(0:ℝ)^(α-1) = 0 := by rw [Real.zero_rpow (sub_pos.mpr hα).ne',mul_zero]
  rw [hd0] at hrp
  have hDr := hrp.fun_add ((hasDerivAt_id (0:ℝ)).const_mul c)
  have hDr' : HasDerivWithinAt X.ψ c (Ici 0) 0 := by
    have hBase : HasDerivWithinAt (fun s : ℝ => s^α+c*s) c (Ici 0) 0 := by
      simpa only [id_eq,mul_one,zero_add] using hDr.hasDerivWithinAt (s := Ici (0:ℝ))
    exact hBase.congr (fun s hs => hψ s hs) (hψ 0 le_rfl)
  have hDiff := uniqueDiffWithinAt_Ici (0 : ℝ)
  have hMean : (∫ ω,X.X 1 ω ∂P) = c :=
    (hMz.derivWithin hDiff).symm.trans (hDr'.derivWithin hDiff)
  have hr := RefractedLevy2010.theorem5_ruin X hcomplete δ hδ b x U hU
    (stableScale α c) (stableScale α (c-δ)) hW hV hMeanI (hMean.symm ▸ hc) hx hb
  rw [hMean] at hr
  rw [hr]
  have hw := Bridges.stableScaleWExpression α c δ b x hα hc0 hc hb hx
  have hbD : 1-δ*stableScale α c b =
      (c-δ+δ*mittagLeffler (α-1) (-c*b^(α-1)))/c := by
    rw [stableScale,if_neg hb.not_gt,Real.rpow_eq_pow]
    field_simp [hc0.ne']
    ring
  rw [hbD,div_div_eq_mul_div]
  rw [show (c-δ)*c/(c-δ+δ*mittagLeffler (α-1) (-c*b^(α-1))) *
      w (stableScale α c) (stableScale α (c-δ)) δ b x 0 =
        (c-δ)/(c-δ+δ*mittagLeffler (α-1) (-c*b^(α-1))) *
          (c*w (stableScale α c) (stableScale α (c-δ)) δ b x 0) from by ring,
      hw]
  simp only [Real.rpow_eq_pow]
