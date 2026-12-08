-- Prove2me | solution 1 for LoeffenRenaud2010.lemma51
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:30:01.668811+00:00
-- url     : https://prove2.me/submissions/2db19efd-2ddb-455b-baba-9765aa491064
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8c.hex_4c.Thm_LoeffenRenaud2010_Bridges_actual_affine_verification_aggregation
import Theorems.hex_c8.hex_91.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_affine_verification_upper
import Theorems.hex_0e.hex_61.Thm_LoeffenRenaud2010_Bridges_actual_infinite_mean_run_optimal
import Theorems.hex_d7.hex_3a.Thm_LoeffenRenaud2010_Bridges_actual_infinite_mean_surviving_terminal_loss
import Theorems.hex_53.hex_53.Thm_LoeffenRenaud2010_Bridges_actual_zero_ruin_strategy_value
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (hadm : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.admissible X x (D x))
    (hv : ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.strategyValue X q x S K (D x) = (v x : EReal))
    (hneg : ∀ x < (0 : ℝ), v x = S+K*x)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (hzero : S ≤ v 0)
    (hHJB : ∀ x > (0 : ℝ), 1 ≤ deriv v x ∧
      LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ)) :
    ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.valueFunction X q x S K = (v x : EReal) := by
  by_cases hm : LoeffenRenaud2010.finiteMean X.ν
  · have hd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ v t :=
      (hreg.differentiableOn (by norm_num) t ht).differentiableAt (Ioi_mem_nhds ht)
    exact LoeffenRenaud2010.Bridges.actual_affine_verification_aggregation X q S K v hcont hd hzero
      (fun t ht => (hHJB t ht).1) D hadm hv
      (LoeffenRenaud2010.Bridges.actual_finite_mean_affine_verification_upper X hX hcomplete
        q hq S K hK hK1 hm v hneg hcont hreg hac hzero hHJB)
  · have hRun := LoeffenRenaud2010.Bridges.actual_infinite_mean_run_optimal X hX hcomplete
      q hq S K hK hK1 hm
    intro x hx
    have hP : P {w | 0 < ruinTime X x (D x) w}=0 := by
      by_contra ht
      have hp : 0 < P {w | 0 < ruinTime X x (D x) w} := pos_iff_ne_zero.mpr ht
      have H := LoeffenRenaud2010.Bridges.actual_infinite_mean_surviving_terminal_loss X x q S K
        hq.le hK hm (D x) (hadm x hx) hp
      have hv' := hv x hx
      simp only [LoeffenRenaud2010.strategyValue,if_neg (not_lt_of_ge hx),H,if_pos rfl] at hv'
      exact EReal.coe_ne_bot _ hv'.symm
    have hR : ∀ᵐ w ∂P, ruinTime X x (D x) w=0 := by
      rw [ae_iff]
      simpa only [pos_iff_ne_zero] using hP
    rw [hRun x hx,← hv x hx,LoeffenRenaud2010.Bridges.actual_zero_ruin_strategy_value
      X q x S K hx (D x) (hadm x hx).1 hR]
