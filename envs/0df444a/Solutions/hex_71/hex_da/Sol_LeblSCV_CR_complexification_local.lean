-- Prove2me | solution 1 for LeblSCV.CR.complexification_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:10:41.00401+00:00
-- url     : https://prove2.me/submissions/e6605d35-7b65-4696-bf20-ce7cb8ad241e

import Mathlib

set_option autoImplicit false

open scoped NNReal ENNReal Topology

namespace LeblSCV.CR.CxAux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the complexified `k`-th term. -/
noncomputable def cxTerm {k : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin k => (ι → ℝ)) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => (ι → ℂ)) ℂ :=
  ∑ i : Fin k → ι, (p (fun j => Pi.single (i j) 1)) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
      (fun j => ContinuousLinearMap.proj (i j))

lemma cxTerm_apply {k : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin k => (ι → ℝ)) ℂ)
    (v : Fin k → ι → ℂ) :
    cxTerm p v = ∑ i : Fin k → ι, p (fun j => Pi.single (i j) 1) * ∏ j, v j (i j) := by
  simp [cxTerm]

lemma cxTerm_real {k : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin k => (ι → ℝ)) ℂ)
    (w : ι → ℝ) : cxTerm p (fun _ => fun l => (w l : ℂ)) = p (fun _ => w) := by
  rw [cxTerm_apply]
  have hw : w = ∑ l, w l • (Pi.single l (1 : ℝ) : ι → ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ContinuousMultilinearMap.map_smul_univ, Complex.real_smul]
  push_cast
  ring

lemma norm_cxTerm_le {k : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin k => (ι → ℝ)) ℂ) :
    ‖cxTerm p‖ ≤ (Fintype.card ι : ℝ) ^ k * ‖p‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun v => ?_)
  rw [cxTerm_apply]
  calc ‖∑ i : Fin k → ι, p (fun j => Pi.single (i j) 1) * ∏ j, v j (i j)‖
      ≤ ∑ i : Fin k → ι, ‖p (fun j => Pi.single (i j) 1) * ∏ j, v j (i j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin k → ι, ‖p‖ * ∏ j, ‖v j‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_mul, norm_prod]
        refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _)
        · refine (p.le_opNorm _).trans (le_of_eq ?_)
          simp [Pi.norm_single]
        · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun j _ => norm_le_pi_norm (v j) (i j))
    _ = (Fintype.card ι : ℝ) ^ k * ‖p‖ * ∏ j, ‖v j‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- the complexified series. -/
noncomputable def cxSeries (p : FormalMultilinearSeries ℝ (ι → ℝ) ℂ) :
    FormalMultilinearSeries ℂ (ι → ℂ) ℂ := fun k => cxTerm (p k)

end LeblSCV.CR.CxAux

open LeblSCV.CR.CxAux in
/-- Local complexification (Lebl, Proposition 3.1.3, local step of the proof): a real-analytic
function near `x₀ ∈ ℝ^ι` extends to a holomorphic function near `x₀ ∈ ℂ^ι`. -/
theorem solution {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℂ) (x₀ : ι → ℝ)
    (hf : AnalyticAt ℝ f x₀) :
    ∃ (V : Set (ι → ℂ)) (F : (ι → ℂ) → ℂ), IsOpen V ∧ Convex ℝ V ∧
      (fun i => (x₀ i : ℂ)) ∈ V ∧ AnalyticOnNhd ℂ F V ∧
      ∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ V → F (fun i => (x i : ℂ)) = f x := by
  classical
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ, hρ0, hρr⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ≥0∞) < r := by
    obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    exact ⟨ρ, by exact_mod_cast hρ0, hρr⟩
  obtain ⟨C, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
  set N : ℝ≥0 := (Fintype.card ι : ℝ≥0) + 1 with hN
  have hNpos : (0 : ℝ≥0) < N := by positivity
  set q := cxSeries p with hq
  have hqrad : ((ρ / N : ℝ≥0) : ℝ≥0∞) ≤ q.radius := by
    refine q.le_radius_of_bound C (fun k => ?_)
    calc ‖q k‖ * ((ρ / N : ℝ≥0) : ℝ) ^ k
        ≤ ((Fintype.card ι : ℝ) ^ k * ‖p k‖) * ((ρ : ℝ) / N) ^ k := by
          refine mul_le_mul_of_nonneg_right (norm_cxTerm_le (p k)) (by positivity)
      _ ≤ ((N : ℝ) ^ k * ‖p k‖) * ((ρ : ℝ) / N) ^ k := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (norm_nonneg _))
            (by positivity)
          simp [hN]
      _ = ‖p k‖ * (ρ : ℝ) ^ k := by
          have : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
          rw [div_pow]; field_simp
      _ ≤ C := hC.2 k
  have hqpos : 0 < q.radius :=
    lt_of_lt_of_le (by simp [hρ0.ne', hNpos.ne']) hqrad
  set z₀ : ι → ℂ := fun i => (x₀ i : ℂ)
  have hF : HasFPowerSeriesOnBall (fun z => q.sum (z - z₀)) q (0 + z₀) q.radius :=
    (q.hasFPowerSeriesOnBall hqpos).comp_sub z₀
  rw [zero_add] at hF
  set ε : ℝ := ((ρ / N : ℝ≥0) : ℝ)
  have hε : 0 < ε := by simp only [ε]; positivity
  refine ⟨Metric.ball z₀ ε, fun z => q.sum (z - z₀), Metric.isOpen_ball, convex_ball _ _,
    Metric.mem_ball_self hε, ?_, ?_⟩
  · intro z hz
    refine hF.analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_dist]
    refine lt_of_lt_of_le ?_ hqrad
    rw [Metric.mem_ball] at hz
    rw [show ((ρ / N : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ε by
      simp only [ε, ENNReal.ofReal_coe_nnreal]]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hz
  · intro x hx
    rw [Metric.mem_ball] at hx
    have hdist : dist x x₀ = dist (fun i => (x i : ℂ)) z₀ := by
      simp only [dist_pi_def, z₀, Complex.isometry_ofReal.nndist_eq]
    have hxr : x - x₀ ∈ Metric.eball (0 : ι → ℝ) r := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_le_of_lt ?_ hρr
      have : ‖x - x₀‖ < ρ := by
        rw [← dist_eq_norm, hdist]
        refine hx.trans_le ?_
        simp only [ε, NNReal.coe_div]
        exact div_le_self (by positivity) (by simp [hN])
      rw [← ofReal_norm]
      rw [show (ρ : ℝ≥0∞) = ENNReal.ofReal ρ by simp]
      exact ENNReal.ofReal_le_ofReal this.le
    have hs := hp.hasSum hxr
    rw [add_sub_cancel] at hs
    show q.sum ((fun i => (x i : ℂ)) - z₀) = f x
    rw [FormalMultilinearSeries.sum, ← hs.tsum_eq]
    congr 1
    ext k
    have : ((fun i => (x i : ℂ)) - z₀) = fun i => ((x - x₀) i : ℂ) := by
      ext i; simp [z₀]
    rw [this]
    exact cxTerm_real (p k) (x - x₀)

