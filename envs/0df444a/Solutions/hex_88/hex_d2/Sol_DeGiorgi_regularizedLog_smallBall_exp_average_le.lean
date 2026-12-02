-- Prove2me | solution 1 for DeGiorgi.regularizedLog_smallBall_exp_average_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:39:23.062353+00:00
-- url     : https://prove2.me/submissions/3ff4af57-5008-4492-91ca-0c26d4cf191a

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_30.hex_15.Thm_P2M_DeGiorgi_crossoverC__pos_c97431b9ff04
import Theorems.hex_99.hex_d5.Thm_DeGiorgi_c_crossover_mul_bmo_le_half
import Theorems.hex_95.hex_35.Thm_DeGiorgi_ball_subset_unitBall_of_mem_halfBall_of_le_eighth
import Theorems.hex_c5.hex_a0.Thm_DeGiorgi_doubled_subball_subset_unitBall_of_closedBall_subset_eighth
import Theorems.hex_68.hex_7b.Thm_DeGiorgi_regularizedLogMeasurable_measurable
import Theorems.hex_1e.hex_9b.Thm_DeGiorgi_regularizedLogMeasurable_integrableOn_ball
import Theorems.hex_aa.hex_9d.Thm_DeGiorgi_regularizedLogMeasurable_ball_meanOscillation
import Theorems.hex_d6.hex_26.Thm_DeGiorgi_C_JN_pos
import Theorems.hex_ba.hex_d5.Thm_DeGiorgi_C_poinc_val_pos
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_c8.hex_70.Thm_DeGiorgi_john_nirenberg_local
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_4b.hex_48.Thm_DeGiorgi_smoothTransition_lipschitz
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
set_option maxHeartbeats 800000
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε)
    {x₀ : E}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ)) :
    let v := regularizedLogMeasurable (A := A) hu_pos hsuper hε
    let p := c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)
    IntegrableOn
      (fun z => Real.exp (p * |v z - ⨍ y in Metric.ball x₀ (1 / 48 : ℝ), v y ∂volume|))
      (Metric.ball x₀ (1 / 48 : ℝ)) volume ∧
    (⨍ z in Metric.ball x₀ (1 / 48 : ℝ),
      Real.exp (p * |v z - ⨍ y in Metric.ball x₀ (1 / 48 : ℝ), v y ∂volume|) ∂volume)
      ≤ 1 + C_JN d := by
  intro v p
  let B : Set E := Metric.ball x₀ (1 / 48 : ℝ)
  let μ : Measure E := volume.restrict B
  let avg : ℝ := ⨍ y in B, v y ∂volume
  let f : E → ℝ := fun z => ‖v z - avg‖
  let M : ℝ := c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)
  let β : ℝ := 1 / (C_JN d * M)
  letI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ, B] using
      (measure_ball_lt_top (μ := volume) (x := x₀) (r := (1 / 48 : ℝ)))
  have hΛsqrt_pos : 0 < A.1.Λ ^ ((1 : ℝ) / 2) := by
    have hΛge : 1 ≤ A.1.Λ := by
      have := A.1.hΛ
      rw [A.2] at this
      simpa using this
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hΛge) _
  have hbmo_scale_pos : 0 < c_crossover_bmo_scale d := by
    let B1 : Set E := Metric.ball (0 : E) 1
    have hvol_pos : 0 < volume.real B1 := by
      exact ENNReal.toReal_pos
        (measure_ball_pos (μ := volume) (0 : E) (by norm_num : (0 : ℝ) < 1)).ne'
        (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := (1 : ℝ))).ne
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hCp_pos : 0 < C_poinc_val d := C_poinc_val_pos (d := d) hd_pos
    have hMst_ge_one : (1 : ℝ) ≤ (Mst : ℝ) := by
      have hLip := smoothTransition_lipschitz
      simpa using hLip.dist_le_mul 1 0
    have hMst_pos : 0 < (Mst : ℝ) := by
      linarith
    unfold c_crossover_bmo_scale
    have h1 : 0 < (volume.real B1) ^ (-(1 / 2 : ℝ)) := by
      exact Real.rpow_pos_of_pos hvol_pos _
    have h2 : 0 < (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
      exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _
    have h3 : 0 < 8 * (Mst : ℝ) * (volume.real B1) ^ ((1 : ℝ) / 2) := by
      refine mul_pos ?_ ?_
      · exact mul_pos (by positivity) hMst_pos
      · exact Real.rpow_pos_of_pos hvol_pos _
    have hleft_pos :
        0 < ((volume.real B1) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) := by
      exact mul_pos h1 hCp_pos
    have hfirst_pos :
        0 <
          ((volume.real B1) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) *
            (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
      exact mul_pos hleft_pos h2
    have htotal_pos :
        0 <
          (((volume.real B1) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) *
            (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2)) *
            (8 * (Mst : ℝ) * (volume.real B1) ^ ((1 : ℝ) / 2)) := by
      exact mul_pos hfirst_pos h3
    simpa [c_crossover_bmo_scale, B1, mul_assoc] using htotal_pos
  have hM_pos : 0 < M := by
    dsimp [M]
    exact mul_pos hbmo_scale_pos hΛsqrt_pos
  have hp_pos : 0 < p := by
    dsimp [p]
    exact div_pos (crossoverC'_pos (d := d)) hΛsqrt_pos
  have hCM_pos : 0 < C_JN d * M := by
    exact mul_pos (C_JN_pos d) hM_pos
  have hβ_pos : 0 < β := by
    dsimp [β]
    positivity
  have hp_le_halfbeta : p ≤ β / 2 := by
    have hmain :
        p * (C_JN d * M) ≤ 1 / 2 := by
      dsimp [p, M]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        c_crossover_mul_bmo_le_half (d := d) (A := A)
    have htwo : p * (2 * (C_JN d * M)) ≤ 1 := by
      nlinarith
    have hden_pos : 0 < 2 * (C_JN d * M) := by positivity
    have hdiv : p ≤ 1 / (2 * (C_JN d * M)) := by
      exact (le_div_iff₀ hden_pos).2 htwo
    simpa [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hBsub : Metric.ball x₀ (1 / 8 : ℝ) ⊆ Metric.ball (0 : E) 1 :=
    ball_subset_unitBall_of_mem_halfBall_of_le_eighth hx₀ le_rfl
  have hv_int :
      IntegrableOn v (Metric.ball x₀ (1 / 8 : ℝ)) volume :=
    regularizedLogMeasurable_integrableOn_ball (d := d) (A := A) hu_pos hsuper hBsub hε
  have hv_bmo :
      ∀ (z : E) (s : ℝ), 0 < s →
        Metric.closedBall z s ⊆ Metric.ball x₀ (1 / 8 : ℝ) →
        (⨍ x in Metric.ball z s,
          ‖v x - ⨍ y in Metric.ball z s, v y ∂volume‖ ∂volume) ≤ M := by
    intro z s hs hsub
    have h2sub :
        Metric.closedBall z (2 * s) ⊆ Metric.ball (0 : E) 1 :=
      doubled_subball_subset_unitBall_of_closedBall_subset_eighth hx₀ hs hsub
    simpa [M, show (2 * s) / 2 = s by ring] using
      regularizedLogMeasurable_ball_meanOscillation (d := d) (A := A)
        hu_pos hsuper (x₀ := z) (R := 2 * s) (by positivity) h2sub hε
  have hsixR : 6 * (1 / 48 : ℝ) = 1 / 8 := by ring
  have hv_int_small :
      IntegrableOn v (Metric.ball x₀ (6 * (1 / 48 : ℝ))) volume := by
    rw [hsixR]
    exact hv_int
  have hv_bmo_small :
      ∀ (z : E) (s : ℝ), 0 < s →
        Metric.closedBall z s ⊆ Metric.ball x₀ (6 * (1 / 48 : ℝ)) →
        (⨍ x in Metric.ball z s,
          ‖v x - ⨍ y in Metric.ball z s, v y ∂volume‖ ∂volume) ≤ M := by
    intro z s hs hsub
    have hsub' : Metric.closedBall z s ⊆ Metric.ball x₀ (1 / 8 : ℝ) := by
      rw [hsixR] at hsub
      exact hsub
    exact hv_bmo z s hs hsub'
  have hJN :
      ∀ {t : ℝ}, 0 < t →
        μ {a : E | t < f a} ≤
          ENNReal.ofReal (C_JN d) * μ Set.univ *
            ENNReal.ofReal (Real.exp (-t / (C_JN d * M))) := by
    intro t ht
    have hbase :=
      john_nirenberg_local (d := d) (u := v) (x₀ := x₀) (R := (1 / 48 : ℝ))
        (M := M) (by norm_num) hM_pos
        (regularizedLogMeasurable_measurable (d := d) (A := A) hu_pos hsuper hε)
        hv_int_small hv_bmo_small ht
    have hset : B ∩ {a : E | t < f a} = {x : E | x ∈ B ∧ t < |v x - avg|} := by
      ext x; simp [f]
    rw [Measure.restrict_apply_univ, Measure.restrict_apply' measurableSet_ball, Set.inter_comm, hset]
    simpa [B, avg, M] using hbase
  have hf_nonneg : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => norm_nonneg _
  have hf_meas : AEMeasurable f μ := by
    have hv_meas : Measurable v :=
      regularizedLogMeasurable_measurable (d := d) (A := A) hu_pos hsuper hε
    exact ((hv_meas.sub measurable_const).norm).aemeasurable
  have hg_int :
      ∀ t > 0, IntervalIntegrable (fun s : ℝ => p * Real.exp (p * s)) volume 0 t := by
    intro t ht
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hg_nonneg :
      ∀ᵐ t ∂volume.restrict (Set.Ioi 0), 0 ≤ p * Real.exp (p * t) := by
    filter_upwards with t
    positivity
  have hLayer :=
    MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul μ hf_nonneg hf_meas hg_int hg_nonneg
  have hderiv :
      deriv (fun s : ℝ => Real.exp (p * s)) = fun s => p * Real.exp (p * s) := by
    funext s
    calc
      deriv (fun s : ℝ => Real.exp (p * s)) s = Real.exp (p * s) * (p * 1) := by
        exact (((Real.hasDerivAt_exp (p * s)).comp s ((hasDerivAt_id s).const_mul p)).deriv)
      _ = Real.exp (p * s) * p := by ring
      _ = p * Real.exp (p * s) := by ring
  have hprimitive :
      ∀ a : ℝ, ∫ s in 0..a, p * Real.exp (p * s) = Real.exp (p * a) - 1 := by
    intro a
    rw [intervalIntegral.integral_deriv_eq_sub' (f := fun s : ℝ => Real.exp (p * s)) hderiv
        (fun s _ =>
          ((Real.hasDerivAt_exp (p * s)).comp s ((hasDerivAt_id s).const_mul p)).differentiableAt)
        ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn)
        ]
    simp
  have hLayer' :
      ∫⁻ z, ENNReal.ofReal (Real.exp (p * f z) - 1) ∂μ =
        ∫⁻ t in Set.Ioi 0, μ {a : E | t < f a} * ENNReal.ofReal (p * Real.exp (p * t)) := by
    calc
      ∫⁻ z, ENNReal.ofReal (Real.exp (p * f z) - 1) ∂μ
          = ∫⁻ z, ENNReal.ofReal (∫ t in 0..f z, p * Real.exp (p * t)) ∂μ := by
              apply lintegral_congr_ae
              exact Eventually.of_forall fun z => by simp [hprimitive (f z)]
      _ =
          ∫⁻ t in Set.Ioi 0, μ {a : E | t < f a} * ENNReal.ofReal (p * Real.exp (p * t)) :=
            hLayer
  have hcoeff :
      p - β ≤ -(β / 2) := by
    linarith
  have hmajor :
      ∫⁻ t in Set.Ioi 0, μ {a : E | t < f a} * ENNReal.ofReal (p * Real.exp (p * t))
        ≤ ENNReal.ofReal (C_JN d) * μ Set.univ *
            ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (p * Real.exp (-(β / 2) * t)) := by
    calc
      ∫⁻ t in Set.Ioi 0, μ {a : E | t < f a} * ENNReal.ofReal (p * Real.exp (p * t))
          ≤
            ∫⁻ t in Set.Ioi 0,
              ENNReal.ofReal (C_JN d) * μ Set.univ *
                ENNReal.ofReal (p * Real.exp (-(β / 2) * t)) := by
                  refine lintegral_mono_ae ?_
                  rw [ae_restrict_iff' measurableSet_Ioi]
                  filter_upwards with t ht
                  have htail := hJN ht
                  have hexp_le :
                      Real.exp (-t / (C_JN d * M)) * Real.exp (p * t) ≤
                        Real.exp (-(β / 2) * t) := by
                    have hexp_eq :
                        Real.exp (-t / (C_JN d * M)) * Real.exp (p * t) =
                          Real.exp ((p - β) * t) := by
                      rw [← Real.exp_add]
                      congr 1
                      dsimp [β]
                      field_simp [hCM_pos.ne']
                      ring
                    rw [hexp_eq]
                    apply Real.exp_le_exp.mpr
                    have ht_nonneg : 0 ≤ t := le_of_lt ht
                    gcongr
                  calc
                    μ {a : E | t < f a} * ENNReal.ofReal (p * Real.exp (p * t))
                        ≤ (ENNReal.ofReal (C_JN d) * μ Set.univ *
                            ENNReal.ofReal (Real.exp (-t / (C_JN d * M)))) *
                          ENNReal.ofReal (p * Real.exp (p * t)) := by
                            exact mul_le_mul_of_nonneg_right htail (by positivity)
                    _ = ENNReal.ofReal (C_JN d) * μ Set.univ *
                          ENNReal.ofReal
                            (Real.exp (-t / (C_JN d * M)) * (p * Real.exp (p * t))) := by
                          rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc, mul_assoc]
                    _ ≤ ENNReal.ofReal (C_JN d) * μ Set.univ *
                          ENNReal.ofReal (p * Real.exp (-(β / 2) * t)) := by
                          have hinner_le :
                              Real.exp (-t / (C_JN d * M)) * (p * Real.exp (p * t)) ≤
                                p * Real.exp (-(β / 2) * t) := by
                            calc
                              Real.exp (-t / (C_JN d * M)) * (p * Real.exp (p * t))
                                  = p *
                                      (Real.exp (-t / (C_JN d * M)) *
                                        Real.exp (p * t)) := by ring
                              _ ≤ p * Real.exp (-(β / 2) * t) := by
                                    gcongr
                          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hinner_le)
                            (by positivity : 0 ≤ ENNReal.ofReal (C_JN d) * μ Set.univ)
      _ = ENNReal.ofReal (C_JN d) * μ Set.univ *
            ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (p * Real.exp (-(β / 2) * t)) := by
              rw [show
                    (fun t : ℝ =>
                      ENNReal.ofReal (C_JN d) * μ Set.univ *
                        ENNReal.ofReal (p * Real.exp (-(β / 2) * t))) =
                      fun t : ℝ =>
                        (ENNReal.ofReal (C_JN d) * μ Set.univ) *
                          ENNReal.ofReal (p * Real.exp (-(β / 2) * t)) by
                    funext t
                    ring]
              rw [lintegral_const_mul'' _ (by measurability)]
  have hmajor_int :
      IntegrableOn (fun t : ℝ => p * Real.exp (-(β / 2) * t)) (Set.Ioi 0) volume := by
    have hneg : -(β / 2) < 0 := by linarith
    exact (integrableOn_exp_mul_Ioi (a := -(β / 2)) hneg 0).const_mul p
  have hmajor_lintegral :
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (p * Real.exp (-(β / 2) * t)) =
        ENNReal.ofReal (∫ t in Set.Ioi 0, p * Real.exp (-(β / 2) * t)) := by
    symm
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hmajor_int
      (by
        filter_upwards with t
        positivity)
  have hmajor_val :
      ∫ t in Set.Ioi 0, p * Real.exp (-(β / 2) * t) ≤ 1 := by
    have hneg : -(β / 2) < 0 := by linarith
    have hexp_eq :
        ∫ t in Set.Ioi 0, Real.exp (-(β / 2) * t) = 2 / β := by
      simpa using (integral_exp_mul_Ioi (a := -(β / 2)) hneg 0)
    rw [integral_const_mul, hexp_eq]
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    rw [show p * (2 / β) = (2 * p) / β by
      field_simp [hβ_ne]]
    have htwo : 2 * p ≤ β := by linarith
    exact (div_le_iff₀ hβ_pos).2 (by simpa using htwo)
  have hlin_bound :
      ∫⁻ z, ENNReal.ofReal (Real.exp (p * f z) - 1) ∂μ ≤
        ENNReal.ofReal (C_JN d * μ.real Set.univ) := by
    have hμ_univ_ne_top : μ Set.univ ≠ ∞ := by
      simpa [μ, B] using
        (measure_ball_lt_top (μ := volume) (x := x₀) (r := (1 / 48 : ℝ))).ne
    calc
      ∫⁻ z, ENNReal.ofReal (Real.exp (p * f z) - 1) ∂μ
          = ∫⁻ t in Set.Ioi 0, μ {a : E | t < f a} * ENNReal.ofReal (p * Real.exp (p * t)) := hLayer'
      _ ≤ ENNReal.ofReal (C_JN d) * μ Set.univ *
          ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (p * Real.exp (-(β / 2) * t)) := hmajor
      _ = ENNReal.ofReal (C_JN d) * μ Set.univ *
          ENNReal.ofReal (∫ t in Set.Ioi 0, p * Real.exp (-(β / 2) * t)) := by
            rw [hmajor_lintegral]
      _ ≤ ENNReal.ofReal (C_JN d) * μ Set.univ * ENNReal.ofReal 1 := by
            gcongr
      _ = ENNReal.ofReal (C_JN d) * μ Set.univ := by simp
      _ = ENNReal.ofReal (C_JN d) * ENNReal.ofReal (μ.real Set.univ) := by
            congr 1
            rw [measureReal_def, ENNReal.ofReal_toReal hμ_univ_ne_top]
      _ = ENNReal.ofReal (C_JN d * μ.real Set.univ) := by
            rw [ENNReal.ofReal_mul (C_JN_pos d).le]
  have hlin_finite :
      ∫⁻ z, ENNReal.ofReal (Real.exp (p * f z) - 1) ∂μ ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt hlin_bound (by simp : ENNReal.ofReal (C_JN d * μ.real Set.univ) < ∞))
  have hF_meas :
      AEMeasurable (fun z => ENNReal.ofReal (Real.exp (p * f z) - 1)) μ := by
    exact (hf_meas.const_mul p).exp.sub_const 1 |>.ennreal_ofReal
  have hF_int :
      Integrable (fun z => Real.exp (p * f z) - 1) μ := by
    refine (integrable_toReal_of_lintegral_ne_top hF_meas hlin_finite).congr ?_
    filter_upwards with z
    have hnonneg : 0 ≤ Real.exp (p * f z) - 1 := by
      have hpf_nonneg : 0 ≤ p * f z := by
        exact mul_nonneg hp_pos.le (by simp [f])
      have hexp_ge : 1 ≤ Real.exp (p * f z) := by
        simpa using (Real.one_le_exp_iff.mpr hpf_nonneg)
      exact sub_nonneg.mpr hexp_ge
    simp [hnonneg]
  have hF_nonneg :
      0 ≤ᵐ[μ] fun z => Real.exp (p * f z) - 1 := by
    filter_upwards with z
    have hpf_nonneg : 0 ≤ p * f z := by
      exact mul_nonneg hp_pos.le (by simp [f])
    have hexp_ge : 1 ≤ Real.exp (p * f z) := by
      simpa using (Real.one_le_exp_iff.mpr hpf_nonneg)
    exact sub_nonneg.mpr hexp_ge
  have hF_le :
      ∫ z, (Real.exp (p * f z) - 1) ∂μ ≤ C_JN d * μ.real Set.univ := by
    have hof :
        ENNReal.ofReal (∫ z, (Real.exp (p * f z) - 1) ∂μ) ≤
          ENNReal.ofReal (C_JN d * μ.real Set.univ) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF_int hF_nonneg]
      exact hlin_bound
    have hμ_nonneg : 0 ≤ μ.real Set.univ := by
      rw [measureReal_def]
      exact ENNReal.toReal_nonneg
    have hrhs_nonneg : 0 ≤ C_JN d * μ.real Set.univ := by
      exact mul_nonneg (C_JN_pos d).le hμ_nonneg
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).mp hof
  have hμ_pos : 0 < μ.real Set.univ := by
    have hμ_univ :
        μ Set.univ = volume (Metric.ball x₀ (1 / 48 : ℝ)) := by
      simp [μ, B]
    rw [measureReal_def, hμ_univ]
    exact ENNReal.toReal_pos
      (measure_ball_pos (μ := volume) x₀ (by norm_num : (0 : ℝ) < 1 / 48)).ne'
      (measure_ball_lt_top (μ := volume) (x := x₀) (r := (1 / 48 : ℝ))).ne
  have havg_eq :
      (⨍ z, Real.exp (p * f z) ∂μ) =
        1 + (μ.real Set.univ)⁻¹ * ∫ z, (Real.exp (p * f z) - 1) ∂μ := by
    have hconst_int : Integrable (fun _ : E => (1 : ℝ)) μ := integrable_const 1
    rw [MeasureTheory.average_eq]
    rw [show (∫ z, Real.exp (p * f z) ∂μ) =
        ∫ z, ((Real.exp (p * f z) - 1) + 1) ∂μ by
          apply integral_congr_ae
          exact Eventually.of_forall fun z => by ring]
    rw [integral_add hF_int hconst_int, integral_const]
    rw [smul_eq_mul, smul_eq_mul, mul_one]
    field_simp [hμ_pos.ne']
    ring
  have havg_le :
      (⨍ z, Real.exp (p * f z) ∂μ) ≤ 1 + C_JN d := by
    rw [havg_eq]
    have hterm :
        (μ.real Set.univ)⁻¹ * ∫ z, (Real.exp (p * f z) - 1) ∂μ ≤ C_JN d := by
      rw [show (μ.real Set.univ)⁻¹ * ∫ z, (Real.exp (p * f z) - 1) ∂μ =
          (∫ z, (Real.exp (p * f z) - 1) ∂μ) / μ.real Set.univ by
            field_simp [hμ_pos.ne']]
      exact (div_le_iff₀ hμ_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hF_le)
    simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hterm 1
  have hExp_int : Integrable (fun z => Real.exp (p * f z)) μ := by
    have hconst_int : Integrable (fun _ : E => (1 : ℝ)) μ := integrable_const 1
    refine (hF_int.add hconst_int).congr ?_
    filter_upwards with z
    have hpoint : (Real.exp (p * f z) - 1) + 1 = Real.exp (p * f z) := by ring
    simp [hpoint]
  have hExp_int_ball :
      IntegrableOn
        (fun z => Real.exp (p * |v z - ⨍ y in Metric.ball x₀ (1 / 48 : ℝ), v y ∂volume|))
        (Metric.ball x₀ (1 / 48 : ℝ)) volume := by
    simpa [IntegrableOn, μ, B, f, avg, Real.norm_eq_abs] using hExp_int
  have havg_ball :
      (⨍ z in Metric.ball x₀ (1 / 48 : ℝ),
        Real.exp (p * |v z - ⨍ y in Metric.ball x₀ (1 / 48 : ℝ), v y ∂volume|) ∂volume)
        ≤ 1 + C_JN d := by
    simpa [μ, B, f, avg, Real.norm_eq_abs] using havg_le
  exact ⟨hExp_int_ball, havg_ball⟩
end DeGiorgi
