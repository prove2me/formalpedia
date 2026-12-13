-- Prove2me | solution 1 for KLP2012.Bridges.cashLimitFromClockExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:50:41.073246+00:00
-- url     : https://prove2.me/submissions/ae33c8c6-f225-4b40-8b38-26f812b5daec

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 < q)
    (rate : ℝ → Ω → ℝ) (hm : Measurable (Function.uncurry rate))
    (hRate : ∀ t ω,0 ≤ rate t ω ∧ rate t ω ≤ δ)
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ)
    (θ : ℕ → Ω → ℝ≥0∞) (hθ : ∀ n,Measurable (θ n))
    (hLe : ∀ n ω,θ n ω ≤ τ ω)
    (hCover : ∀ ω t,0 ≤ t → ENNReal.ofReal t < τ ω → ∀ᶠ n in atTop,ENNReal.ofReal t < θ n ω)
    (B : ℝ)
    (hBudget : ∀ n,
      (∫ ω,∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < θ n ω},Real.exp (-q*t)*rate t ω ∂volume ∂P) ≤ B) :
    (∫ ω,∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < τ ω},Real.exp (-q*t)*rate t ω ∂volume ∂P) ≤ B := by
  let D (t : ℝ) := (Ici 0).indicator (fun u=>Real.exp (-q*u)*δ) t
  let K (μ : Ω → ℝ≥0∞) (p : Ω×ℝ) :=
    if 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < μ p.1 then Real.exp (-q*p.2)*rate p.2 p.1 else 0
  have hD : Integrable D volume := by
    apply (integrable_indicator_iff measurableSet_Ici).2
    rw [IntegrableOn,←restrict_Ioi_eq_restrict_Ici]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0).mul_const δ
  have hKm (μ : Ω → ℝ≥0∞) (hμ : Measurable μ) : Measurable (K μ) := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hμ.comp measurable_fst))
    · exact ((measurable_const.mul measurable_snd).exp).mul (hm.comp measurable_swap)
    · exact measurable_const
  have hKn (μ : Ω → ℝ≥0∞) (p : Ω×ℝ) :
      ‖K μ p‖≤D p.2 := by
    dsimp only [K,D]
    by_cases hp : 0 ≤ p.2
    · rw [indicator_of_mem (mem_Ici.mpr hp)]
      split_ifs
      · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hRate _ _).1)]
        exact mul_le_mul_of_nonneg_left (hRate _ _).2 (Real.exp_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (Real.exp_nonneg _) hδ
    · rw [indicator_of_notMem (show p.2 ∉ Ici (0:ℝ) from hp),if_neg (fun H=>hp H.1),norm_zero]
  have hMajor : Integrable (fun p : Ω×ℝ=>D p.2) (P.prod volume) := by
    simpa only [one_mul] using (integrable_const (1:ℝ) (μ:=P)).mul_prod hD
  have hKI (μ : Ω → ℝ≥0∞) (hμ : Measurable μ) : Integrable (K μ) (P.prod volume) :=
    hMajor.mono' (hKm μ hμ).aestronglyMeasurable (ae_of_all _ (hKn μ))
  have hC (p : Ω×ℝ) : Tendsto (fun n=>K (θ n) p) atTop (𝓝 (K τ p)) := by
    apply tendsto_const_nhds.congr'
    by_cases hp : 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < τ p.1
    · filter_upwards [hCover p.1 p.2 hp.1 hp.2] with n hn
      simp [K,hp,hn]
    · exact Eventually.of_forall (fun n=>by
        have hn : ¬ (0 ≤ p.2 ∧ ENNReal.ofReal p.2 < θ n p.1) :=
          fun hh=>hp ⟨hh.1,hh.2.trans_le (hLe n p.1)⟩
        simp [K,hp,hn])
  have hDCT := tendsto_integral_filter_of_dominated_convergence (fun p : Ω×ℝ=>D p.2)
    (Eventually.of_forall (fun n=>(hKm (θ n) (hθ n)).aestronglyMeasurable))
    (Eventually.of_forall (fun n=>ae_of_all _ (hKn (θ n)))) hMajor (ae_of_all _ hC)
  have hE (μ : Ω → ℝ≥0∞) (hμ : Measurable μ) :
      (∫ p,K μ p ∂(P.prod volume))=
        ∫ ω,∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < μ ω},Real.exp (-q*t)*rate t ω ∂volume ∂P := by
    rw [integral_prod _ (hKI μ hμ)]
    congr 1
    funext ω
    rw [←integral_indicator (s:={t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < μ ω})
      (measurableSet_le measurable_const measurable_id |>.inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : 0 ≤ t ∧ ENNReal.ofReal t < μ ω <;> simp [K,ht]

  simp_rw [hE τ hτ] at hDCT
  apply le_of_tendsto hDCT
  filter_upwards [] with n
  rw [hE (θ n) (hθ n)]
  exact hBudget n
