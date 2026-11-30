-- Prove2me | solution 1 for cut_gram_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:22.635898+00:00
-- url     : https://prove2.me/submissions/8635eaea-812a-451e-8c14-c8e1f6dcb3a1

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_34.hex_84.Thm_abs_le_boundary_dist
public import Theorems.hex_87.hex_8a.Thm_cut_props
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_7d.hex_a2.Thm_DiskNice_fderiv_continuousOn
public import Theorems.hex_c9.hex_eb.Thm_DiskNice_integrableOn_ball_of_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_8b.hex_a7.Thm_abs_gradInner_le
public import Theorems.hex_b8.hex_a5.Thm_abs_setIntegral_le_layer
public import Theorems.hex_25.hex_26.Thm_contDiff_cutB
public import Theorems.hex_f3.hex_65.Thm_cutB_le_one
public import Theorems.hex_52.hex_ce.Thm_cutB_nonneg
public import Theorems.hex_a6.hex_8e.Thm_exists_bound_closedBall


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {w v : ℂ → ℝ} (hw : DiskNice w) (hv : DiskNice v) {ρ : ℂ → ℝ}
    (hρ : ContinuousOn ρ (ball 0 1)) {B : ℝ} (hB : ∀ z ∈ ball (0 : ℂ) 1, |ρ z| ≤ B) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 < t → t ≤ 1 / 2 →
      |(∫ z in ball (0 : ℂ) 1, gradInner (fderiv ℝ (fun x => cutB t x * w x) z)
          (fderiv ℝ (fun x => cutB t x * v x) z)) -
        ∫ z in ball (0 : ℂ) 1, gradInner (fderiv ℝ w z) (fderiv ℝ v z)| ≤ K * t ∧
      |(∫ z in ball (0 : ℂ) 1, ρ z * (cutB t z * w z) * (cutB t z * v z)) -
        ∫ z in ball (0 : ℂ) 1, ρ z * w z * v z| ≤ K * t := by
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨Kw, hKw0, hKw⟩ := cut_props hw
  obtain ⟨Kv, hKv0, hKv⟩ := cut_props hv
  obtain ⟨Lw, hLw0, hLw, -⟩ := abs_le_boundary_dist hw
  obtain ⟨Lv, hLv0, hLv, -⟩ := abs_le_boundary_dist hv
  obtain ⟨Bw, hBw0, hBw⟩ := exists_bound_closedBall hw.continuousOn
  obtain ⟨Bv, hBv0, hBv⟩ := exists_bound_closedBall hv.continuousOn
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (mem_ball_self one_pos))
  set K1 := 2 * (Kw * Kv) + 2 * (Lw * Lv)
  set K2 := 2 * (B * (Bw * Bv))
  have hK1n : 0 ≤ K1 := by positivity
  have hK2n : 0 ≤ K2 := mul_nonneg (by norm_num) (mul_nonneg hB0 (mul_nonneg hBw0 hBv0))
  refine ⟨(K1 + K2) * (2 * π), by positivity, fun t ht ht2 => ⟨?_, ?_⟩⟩
  · -- energy
    obtain ⟨hK1, hK2⟩ := hKw t ht ht2
    obtain ⟨hK3, hK4⟩ := hKv t ht ht2
    have hcw : ContDiffOn ℝ 2 (fun x => cutB t x * w x) (hw.choose) :=
      ((contDiff_cutB t).of_le (by norm_cast)).contDiffOn.mul hw.choose_spec.2.2.1
    have hcv : ContDiffOn ℝ 2 (fun x => cutB t x * v x) (hv.choose) :=
      ((contDiff_cutB t).of_le (by norm_cast)).contDiffOn.mul hv.choose_spec.2.2.1
    have hdw : ContinuousOn (fderiv ℝ (fun x => cutB t x * w x)) (closedBall 0 1) :=
      (hcw.continuousOn_fderiv_of_isOpen hw.choose_spec.1 (by norm_num)).mono
        hw.choose_spec.2.1
    have hdv : ContinuousOn (fderiv ℝ (fun x => cutB t x * v x)) (closedBall 0 1) :=
      (hcv.continuousOn_fderiv_of_isOpen hv.choose_spec.1 (by norm_num)).mono
        hv.choose_spec.2.1
    have gc : ∀ {P Q : ℂ → ℂ →L[ℝ] ℝ}, ContinuousOn P (closedBall 0 1) →
        ContinuousOn Q (closedBall 0 1) →
        IntegrableOn (fun z => gradInner (P z) (Q z)) (ball (0 : ℂ) 1) := fun hP hQ =>
      DiskNice.integrableOn_ball_of_continuousOn (by
        unfold gradInner
        exact ((hP.clm_apply continuousOn_const).mul (hQ.clm_apply continuousOn_const)).add
          ((hP.clm_apply continuousOn_const).mul (hQ.clm_apply continuousOn_const)))
    have i1 := gc hdw hdv
    have i2 := gc hw.fderiv_continuousOn hv.fderiv_continuousOn
    rw [← integral_sub i1 i2]
    have h := abs_setIntegral_le_layer ht ht2 (K := K1) (by positivity) (i1.sub i2)
      (fun z hz => by
        have hzc := ball_subset_closedBall hz
        rw [Pi.sub_apply]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (abs_gradInner_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hK1 z hz) (hK3 z hz) (norm_nonneg _)
            hKw0) (by norm_num)
        · refine (abs_gradInner_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hLw z hzc) (hLv z hzc) (norm_nonneg _)
            hLw0) (by norm_num))
      (fun z hz hzA => by
        simp only [Pi.sub_apply, (hK2 z hz hzA).1, (hK4 z hz hzA).1, sub_self])
    calc _ ≤ K1 * (2 * π * t) := h
      _ ≤ (K1 + K2) * (2 * π) * t := by
        have := mul_nonneg hK2n (show 0 ≤ 2 * π * t by positivity)
        linarith
  · -- mass
    have hρm : AEStronglyMeasurable ρ (volume.restrict (ball (0 : ℂ) 1)) := hρ.aestronglyMeasurable measurableSet_ball
    have i1 : IntegrableOn (fun z => ρ z * (cutB t z * w z) * (cutB t z * v z)) (ball 0 1) := by
      refine Integrable.of_bound ((hρm.mul ((((contDiff_cutB t).continuous.continuousOn.mul
        hw.continuousOn).mono ball_subset_closedBall).aestronglyMeasurable
        measurableSet_ball)).mul ((((contDiff_cutB t).continuous.continuousOn.mul
        hv.continuousOn).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball))
        (B * (Bw * Bv)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hzc := ball_subset_closedBall hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (cutB_nonneg t z), mul_assoc]
      refine mul_le_mul (hB z hz) ?_ (mul_nonneg (mul_nonneg (cutB_nonneg t z) (abs_nonneg _))
        (mul_nonneg (cutB_nonneg t z) (abs_nonneg _))) hB0
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (cutB_le_one t z)).trans
        (hBw z hzc)) ((mul_le_of_le_one_left (abs_nonneg _) (cutB_le_one t z)).trans
        (hBv z hzc)) (mul_nonneg (cutB_nonneg t z) (abs_nonneg _)) hBw0
    have i2 : IntegrableOn (fun z => ρ z * w z * v z) (ball 0 1) := by
      refine Integrable.of_bound ((hρm.mul ((hw.continuousOn.mono
        ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)).mul
        ((hv.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball))
        (B * (Bw * Bv)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hzc := ball_subset_closedBall hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul (hB z hz) (mul_le_mul (hBw z hzc) (hBv z hzc) (abs_nonneg _) hBw0)
        (by positivity) hB0
    rw [← integral_sub i1 i2]
    have h := abs_setIntegral_le_layer ht ht2 (K := K2) (by positivity) (i1.sub i2)
      (fun z hz => by
        have hzc := ball_subset_closedBall hz
        have e : ρ z * (cutB t z * w z) * (cutB t z * v z) - ρ z * w z * v z =
            ρ z * w z * v z * (cutB t z ^ 2 - 1) := by ring
        simp only [Pi.sub_apply]
        rw [e, abs_mul, abs_mul, abs_mul]
        have hb : |cutB t z ^ 2 - 1| ≤ 2 := by
          have := cutB_nonneg t z; have := cutB_le_one t z
          rw [abs_le]; constructor <;> nlinarith
        calc |ρ z| * |w z| * |v z| * |cutB t z ^ 2 - 1| ≤ B * Bw * Bv * 2 := by
              gcongr
              · exact hB z hz
              · exact hBw z hzc
              · exact hBv z hzc
          _ = K2 := by ring)
      (fun z hz hzA => by
        simp only [Pi.sub_apply, (hKw t ht ht2).2 z hz hzA |>.2]
        ring)
    calc _ ≤ K2 * (2 * π * t) := h
      _ ≤ (K1 + K2) * (2 * π) * t := by
        have := mul_nonneg hK1n (show 0 ≤ 2 * π * t by positivity)
        linarith
