-- Prove2me | solution 1 for DeGiorgi.superPowerCutoffFwd_energy_bound_reg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:16:42.607159+00:00
-- url     : https://prove2.me/submissions/76c99a5c-4e04-46ff-9e2d-98ada71c8c61

import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
import Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
import Theorems.hex_03.hex_2e.Thm_DeGiorgi_EllipticCoeff_ae_coercive_nonneg
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_47.hex_1d.Thm_DeGiorgi_EllipticCoeff_mulVec_sq_le
import Theorems.hex_54.hex_ae.Thm_DeGiorgi_EllipticCoeff_quadratic_upper
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
import Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_d3.hex_a3.Thm_DeGiorgi_aestronglyMeasurable_bilinFormIntegrandOfCoeff
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_integrable_bilinFormIntegrandOfCoeff
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_f8.hex_c4.Thm_DeGiorgi_superExactFwd_boundTerm_bound_on_ball
import Theorems.hex_80.hex_dd.Thm_DeGiorgi_superExactFwd_boundTerm_pointwise
import Theorems.hex_00.hex_8f.Thm_DeGiorgi_superExactFwd_power_deriv_sq
import Theorems.hex_db.hex_f1.Thm_DeGiorgi_superExactFwd_shiftPow_integrableOn_ball
import Theorems.hex_2f.hex_e7.Thm_DeGiorgi_superExactFwd_termB_bound_on_ball
import Theorems.hex_ec.hex_3c.Thm_DeGiorgi_superExactFwd_termB_pointwise
import Theorems.hex_e3.hex_97.Thm_DeGiorgi_superExactFwd_test_deriv_neg_pos
import Theorems.hex_26.hex_f5.Thm_DeGiorgi_superExactInv_testCutoff_nonneg_global
import Theorems.hex_42.hex_0c.Thm_DeGiorgi_superExactPowerCutoffWitness_norm_sq_le
import Theorems.hex_8b.hex_62.Thm_DeGiorgi_superExactPowerCutoff_memW01_on_ball
import Theorems.hex_07.hex_bd.Thm_DeGiorgi_superExactShiftPow_comp_aemeasurable
import Theorems.hex_db.hex_89.Thm_DeGiorgi_superExactShiftPow_nonneg
import Theorems.hex_0f.hex_46.Thm_DeGiorgi_superExactTestCutoffWitness_grad
import Theorems.hex_87.hex_a9.Thm_DeGiorgi_superExactTestCutoff_core_eq
import Theorems.hex_0b.hex_c3.Thm_DeGiorgi_superExactTestCutoff_memH01_on_unitBall
import Theorems.hex_c1.hex_00.Thm_DeGiorgi_superFderivVec_apply
import Theorems.hex_98.hex_20.Thm_DeGiorgi_super_aestronglyMeasurable_matMulE
import Theorems.hex_47.hex_47.Thm_DeGiorgi_super_fderiv_norm_zero_outside_tsupport
import Theorems.hex_a9.hex_df.Thm_DeGiorgi_super_norm_fderivVec_eq_norm_fderiv
import Theorems.hex_2e.hex_3b.Thm_DeGiorgi_weighted_absorb
import Theorems.hex_d7.hex_39.Thm_DeGiorgi_weighted_pointwise_core
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_9d.hex_82.Thm_P2M_DeGiorgi_EllipticCoeff___pos_6196f857ad02
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000
namespace DeGiorgi
theorem _root_.solution
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη ε : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2
        (superExactPowerCutoff η u ε (p / 2)) (Metric.ball (0 : E) s),
      MemW01p 2 (superExactPowerCutoff η u ε (p / 2)) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow ε p (u x) ∂volume := by
  let Ω : Set E := Metric.ball (0 : E) s
  let Ω1 : Set E := Metric.ball (0 : E) 1
  let μ : Measure E := volume.restrict Ω
  let hu1 : MemW1pWitness 2 u Ω1 := DeGiorgi.MemW1p.someWitness hsuper.1
  let hu : MemW1pWitness 2 u Ω :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  have ha_pow : p / 2 < 1 := by linarith
  have ha_test : p - 1 < 1 := by linarith
  let hwvBig : MemW1pWitness 2 (superExactPowerCutoff η u ε (p / 2)) Ω1 :=
    superExactPowerCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := p / 2)
      (s := s) (Cη := Cη) hε ha_pow hu1 hη hη_bound hη_grad_bound hη_sub_ball
  let hwv : MemW1pWitness 2 (superExactPowerCutoff η u ε (p / 2)) Ω :=
    hwvBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  have hvW01 :
      MemW01p 2 (superExactPowerCutoff η u ε (p / 2)) Ω := by
    simpa [Ω] using
      superExactPowerCutoff_memW01_on_ball (d := d) (u := u) (η := η) (ε := ε)
        (a := p / 2) (s := s) (Cη := Cη) hs hs1 hε ha_pow hu1 hη
        hη_bound hη_grad_bound hη_sub_ball
  let hwφ : MemW1pWitness 2 (superExactTestCutoff η u ε (p - 1)) Ω1 :=
    superExactTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := p - 1)
      (s := s) (Cη := Cη) hε ha_test hu1 hη hη_bound hη_grad_bound hη_sub_ball
  have hφ0 : MemH01 (superExactTestCutoff η u ε (p - 1)) Ω1 := by
    simpa [Ω1] using
      superExactTestCutoff_memH01_on_unitBall (d := d) (u := u) (η := η) (ε := ε)
        (a := p - 1) (s := s) (Cη := Cη) hs1 hε ha_test hu1 hη
        hη_bound hη_grad_bound hη_sub_ball
  have hsuper_test :
      0 ≤ bilinFormOfCoeff A.1 hu1 hwφ := by
    have htest_nonneg : ∀ x, 0 ≤ superExactTestCutoff η u ε (p - 1) x := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (superExactInv_testCutoff_nonneg_global
          (u := u) (η := η) (ε := ε) (p := -p) (s := s)
          hε hs1 hu_pos hη_sub_ball)
    exact hsuper.2 hu1 _ hφ0 hwφ
      htest_nonneg
  have hCη_nonneg : 0 ≤ Cη := by
    exact le_trans (norm_nonneg _) (hη_grad_bound (0 : E))
  have hΩ_sub_Ω1 : Ω ⊆ Ω1 := Metric.ball_subset_ball hs1
  let ψ : E → ℝ := fun x => superExactShiftPow ε (p - 1) (u x)
  let ψd : E → ℝ := fun x => -(deriv (superExactShiftReg ε (p - 1)) (u x))
  let Equad : E → ℝ := bilinFormIntegrandOfCoeff A.1 hu1 hu1
  let gradEtaNorm : E → ℝ := fun x => ‖fderiv ℝ η x‖
  let fluxNorm : E → ℝ := fun x => ‖matMulE (A.1.a x) (hu1.weakGrad x)‖
  let leftTerm : E → ℝ := fun x => η x ^ 2 * ψd x * Equad x
  let boundTerm : E → ℝ := fun x =>
    gradEtaNorm x ^ 2 * (|ψ x| ^ 2 / ψd x)
  let crossInner : E → ℝ := fun x =>
    (2 * η x * ψ x) *
      inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x)
  let crossAbs : E → ℝ := fun x =>
    2 * |η x| * |ψ x| * gradEtaNorm x * |fluxNorm x|
  let termAfun : E → ℝ := fun x =>
    η x ^ 2 *
      (deriv (superExactShiftReg ε (p / 2)) (u x)) ^ 2 *
      ‖hu1.weakGrad x‖ ^ 2
  let termBfun : E → ℝ := fun x =>
    ‖fderiv ℝ η x‖ ^ 2 *
      (superExactShiftPow ε (p / 2) (u x)) ^ 2
  let coreIntegrand : E → ℝ := fun x => -leftTerm x + crossInner x
  have hψ_aemeas : AEMeasurable ψ μ := by
    exact superExactShiftPow_comp_aemeasurable (Ω := Ω) (u := u) (ε := ε)
      (a := p - 1) hε hu
  have hψd_aemeas : AEMeasurable ψd μ := by
    have h1 : ContDiff ℝ 1 (superExactShiftReg ε (p - 1)) :=
      (superExactShiftReg_contDiff (ε := ε) (a := p - 1) hε).of_le (by simp)
    exact (h1.continuous_deriv_one.measurable.comp_aemeasurable
      hu.memLp.aestronglyMeasurable.aemeasurable).neg
  have hgradEtaNorm_aemeas : AEMeasurable gradEtaNorm μ := by
    exact (hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.aemeasurable
  have hfluxNorm_aemeas : AEMeasurable fluxNorm μ := by
    exact
      (((super_aestronglyMeasurable_matMulE A.1 hu1.weakGrad_memLp.aestronglyMeasurable).mono_measure
        (Measure.restrict_mono_set volume hΩ_sub_Ω1)).norm.aemeasurable)
  have hcore_eq :
      ∀ x, coreIntegrand x = bilinFormIntegrandOfCoeff A.1 hu1 hwφ x := by
    intro x
    have h := superExactTestCutoff_core_eq (d := d) (A := A) (u := u) (η := η) (ε := ε)
      (a := p - 1) (Cη := Cη) hε ha_test hu1 hη hη_bound
      hη_grad_bound ((show tsupport η ⊆ Metric.ball (0 : E) 1 from hη_sub_ball.trans hΩ_sub_Ω1))
      hu_pos x
    have hgrad_eq : hwφ.weakGrad x =
        (superExactTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε)
          (a := p - 1) (s := 1) (Cη := Cη) hε ha_test hu1 hη hη_bound
          hη_grad_bound (hη_sub_ball.trans hΩ_sub_Ω1)).weakGrad x := by
      apply PiLp.ext; intro i
      rw [superExactTestCutoffWitness_grad, superExactTestCutoffWitness_grad]
    calc coreIntegrand x
        = η x ^ 2 * deriv (superExactShiftReg ε (p - 1)) (u x) * Equad x + crossInner x := by
            dsimp [coreIntegrand, leftTerm, ψd, Equad, crossInner, ψ]; ring
      _ = bilinFormIntegrandOfCoeff A.1 hu1
            (superExactTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε)
              (a := p - 1) (s := 1) (Cη := Cη) hε ha_test hu1 hη hη_bound
              hη_grad_bound (hη_sub_ball.trans hΩ_sub_Ω1)) x := h
      _ = bilinFormIntegrandOfCoeff A.1 hu1 hwφ x := by
            simp only [bilinFormIntegrandOfCoeff, hgrad_eq]
  have hcore_zero_outside :
      ∀ x, x ∉ Ω → coreIntegrand x = 0 := by
    intro x hx
    have hxt : x ∉ tsupport η := fun hxη => hx (hη_sub_ball hxη)
    have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hxt
    have hfd_zero : fderiv ℝ η x = 0 := by
      exact norm_eq_zero.mp <| by
        simpa [gradEtaNorm] using
          super_fderiv_norm_zero_outside_tsupport (d := d) (f := η) hη hxt
    have hfdv_zero : superFderivVec η x = 0 := by
      apply PiLp.ext
      intro i
      simp [superFderivVec_apply, hfd_zero]
    simp [coreIntegrand, leftTerm, crossInner, hηx, hfdv_zero]
  have hindicator :
      Set.indicator Ω1 coreIntegrand = Set.indicator Ω coreIntegrand := by
    ext x
    by_cases hx : x ∈ Ω
    · have hx1 : x ∈ Ω1 := hΩ_sub_Ω1 hx
      simp [hx, hx1]
    · by_cases hx1 : x ∈ Ω1
      · simp [hx, hx1, hcore_zero_outside x hx]
      · simp [hx, hx1]
  have hcore_integral_eq :
      ∫ x in Ω1, coreIntegrand x ∂volume = ∫ x in Ω, coreIntegrand x ∂volume := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      hindicator, integral_indicator Metric.isOpen_ball.measurableSet]
  have hcore_int_big :
      Integrable (bilinFormIntegrandOfCoeff A.1 hu1 hwφ) (volume.restrict Ω1) :=
    integrable_bilinFormIntegrandOfCoeff A.1 hu1 hwφ
  have hcore_int :
      Integrable coreIntegrand μ := by
    exact (hcore_int_big.mono_measure (Measure.restrict_mono_set volume hΩ_sub_Ω1)).congr
      (ae_of_all _ fun x => (hcore_eq x).symm)
  have hweighted_grad_sq_int :
      Integrable (fun x => η x ^ 2 * ‖hu1.weakGrad x‖ ^ 2) μ := by
    have hbase : Integrable (fun x => ‖hu1.weakGrad x‖ ^ 2) μ := by
      simpa [μ, hu, MemW1pWitness.restrict] using hu.weakGrad_norm_memLp.integrable_sq
    refine Integrable.mono' hbase ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul hbase.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hη_sq_le : η x ^ 2 ≤ 1 := by
        have hη_sq_le' : η x ^ 2 ≤ (1 : ℝ) ^ 2 := by
          exact sq_le_sq.mpr (by simpa using hη_bound x)
        simpa using hη_sq_le'
      have hgrad_nonneg : 0 ≤ ‖hu1.weakGrad x‖ ^ 2 := by positivity
      have hterm_nonneg : 0 ≤ η x ^ 2 * ‖hu1.weakGrad x‖ ^ 2 := by positivity
      have hle :
          η x ^ 2 * ‖hu1.weakGrad x‖ ^ 2 ≤ ‖hu1.weakGrad x‖ ^ 2 := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hη_sq_le hgrad_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  obtain ⟨Mψd, hMψd⟩ :=
    superExactShiftReg_deriv_bounded (ε := ε) (a := p - 1) hε (by linarith)
  let Kψd : ℝ := max 1 (|Mψd|)
  have hKψd_nonneg : 0 ≤ Kψd := by
    exact le_trans zero_le_one (le_max_left _ _)
  have hbound_aemeas :
      AEMeasurable boundTerm μ := by
    exact
      ((hgradEtaNorm_aemeas.pow aemeasurable_const).mul
        ((hψ_aemeas.norm.pow aemeasurable_const).div hψd_aemeas))
  have hbound_int :
      Integrable boundTerm μ := by
    have hpow_int :
        IntegrableOn (fun x => superExactShiftPow ε p (u x)) Ω volume :=
      superExactFwd_shiftPow_integrableOn_ball (u := u) (ε := ε) (p := p) (s := s)
        hε hp hp1 hs (fun x hx => hu_pos x (hΩ_sub_Ω1 hx)) hu hpInt
    refine Integrable.mono' (hpow_int.const_mul (Cη ^ 2 / (1 - p))) hbound_aemeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hux : 0 < u x := hu_pos x (hΩ_sub_Ω1 hx)
    have hlhs_nonneg :
        0 ≤ boundTerm x := by
      have hψd_pos :
          0 < ψd x := by
        dsimp [ψd]
        exact superExactFwd_test_deriv_neg_pos (ε := ε) (p := p) hε hp hp1 hux
      dsimp [boundTerm, gradEtaNorm, ψ, ψd]
      exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hψd_pos.le)
    have hrhs_nonneg :
        0 ≤ (Cη ^ 2 / (1 - p)) * superExactShiftPow ε p (u x) := by
      exact mul_nonneg
        (div_nonneg (sq_nonneg _) (by linarith : 0 ≤ 1 - p))
        (superExactShiftPow_nonneg (ε := ε) (a := p) hε)
    have hle :
        boundTerm x ≤ (Cη ^ 2 / (1 - p)) * superExactShiftPow ε p (u x) := by
      dsimp [boundTerm, gradEtaNorm, ψ, ψd]
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        using
          (superExactFwd_boundTerm_pointwise (u := u) (η := η) (ε := ε) (p := p)
            (Cη := Cη) (x := x) hε hp hp1 hCη_nonneg hη_grad_bound hux)
    rw [Real.norm_of_nonneg hlhs_nonneg]
    exact hle
  have hleft_int :
      Integrable leftTerm μ := by
    have hleft_meas :
        AEStronglyMeasurable leftTerm μ := by
      exact ((((hη.continuous.pow 2).aemeasurable).mul hψd_aemeas).mul
        ((aestronglyMeasurable_bilinFormIntegrandOfCoeff A.1 hu1 hu1).mono_measure
          (Measure.restrict_mono_set volume hΩ_sub_Ω1)).aemeasurable).aestronglyMeasurable
    refine Integrable.mono' (hweighted_grad_sq_int.const_mul (A.1.Λ * Kψd)) hleft_meas ?_
    have hquad :
        ∀ᵐ x ∂μ, Equad x ≤ A.1.Λ * ‖hu1.weakGrad x‖ ^ 2 := by
      exact ae_restrict_of_ae_restrict_of_subset hΩ_sub_Ω1 <| by
        filter_upwards [A.1.quadratic_upper] with x hx
        simpa [Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using hx (hu1.weakGrad x)
    have hnonneg :
        ∀ᵐ x ∂μ, 0 ≤ Equad x := by
      exact ae_restrict_of_ae_restrict_of_subset hΩ_sub_Ω1 <| by
        filter_upwards [A.1.ae_coercive_nonneg] with x hx
        simpa [Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using hx (hu1.weakGrad x)
    filter_upwards [hquad, hnonneg, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxq hxn hx
    have hux : 0 < u x := hu_pos x (hΩ_sub_Ω1 hx)
    have hψd_nonneg : 0 ≤ ψd x := by
      dsimp [ψd]
      exact (superExactFwd_test_deriv_neg_pos (ε := ε) (p := p) hε hp hp1 hux).le
    have hψd_le : ψd x ≤ Kψd := by
      calc
        ψd x = |ψd x| := by rw [abs_of_nonneg hψd_nonneg]
        _ = |deriv (superExactShiftReg ε (p - 1)) (u x)| := by
              dsimp [ψd]
              rw [abs_neg]
        _ ≤ Mψd := hMψd (u x)
        _ ≤ |Mψd| := le_abs_self _
        _ ≤ Kψd := le_max_right _ _
    have hrhs_nonneg :
        0 ≤ (A.1.Λ * Kψd) * (η x ^ 2 * ‖hu1.weakGrad x‖ ^ 2) := by
      exact mul_nonneg (mul_nonneg A.1.Λ_nonneg hKψd_nonneg) (by positivity)
    have hpoint :
        ‖leftTerm x‖ ≤ (A.1.Λ * Kψd) * (η x ^ 2 * ‖hu1.weakGrad x‖ ^ 2) := by
      calc
        ‖leftTerm x‖ = leftTerm x := by
          rw [Real.norm_of_nonneg]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) hψd_nonneg) hxn
        _ = η x ^ 2 * ψd x * Equad x := by
              simp [leftTerm]
        _ ≤ η x ^ 2 * Kψd * Equad x := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hψd_le (sq_nonneg _)) hxn
        _ ≤ η x ^ 2 * Kψd * (A.1.Λ * ‖hu1.weakGrad x‖ ^ 2) := by
              exact mul_le_mul_of_nonneg_left hxq (mul_nonneg (sq_nonneg _) hKψd_nonneg)
        _ = (A.1.Λ * Kψd) * (η x ^ 2 * ‖hu1.weakGrad x‖ ^ 2) := by ring
    simpa [Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg] using hpoint
  have hcoeff :
      ∀ᵐ x ∂μ, |fluxNorm x| ^ 2 ≤ A.1.Λ * Equad x := by
    exact ae_restrict_of_ae_restrict_of_subset hΩ_sub_Ω1 <| by
      filter_upwards [A.1.mulVec_sq_le] with x hx
      simpa [fluxNorm, Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using
        hx (hu1.weakGrad x)
  have hψd_pos :
      ∀ᵐ x ∂μ, 0 < ψd x := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    dsimp [ψd]
    exact superExactFwd_test_deriv_neg_pos (ε := ε) (p := p) hε hp hp1
      (hu_pos x (hΩ_sub_Ω1 hx))
  have hcross_upper_pt :
      ∀ᵐ x ∂μ,
        crossAbs x ≤
          (1 / 2 : ℝ) * leftTerm x + 2 * A.1.Λ * boundTerm x := by
    filter_upwards [hcoeff, hψd_pos] with x hx hψx
    have hpt :=
      weighted_pointwise_core (Λ := A.1.Λ) (η := |η x|) (ζ := gradEtaNorm x)
        (ψ := ψ x) (ψd := ψd x) (Q := Equad x) (M := fluxNorm x) A.1.Λ_pos hψx hx
    have hη_sq : |η x| ^ 2 = η x ^ 2 := by
      rw [pow_two, pow_two, abs_mul_abs_self]
    have hflux_abs : |fluxNorm x| = fluxNorm x := by
      exact abs_of_nonneg (norm_nonneg _)
    simpa [crossAbs, leftTerm, boundTerm, gradEtaNorm, ψ, ψd, fluxNorm, Equad,
      hη_sq, hflux_abs, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm,
      add_assoc, add_left_comm, add_comm]
      using hpt
  have hcross_upper_int :
      Integrable (fun x => (1 / 2 : ℝ) * leftTerm x + 2 * A.1.Λ * boundTerm x) μ := by
    have htmp :
        Integrable (fun x => 2 * (A.1.Λ * boundTerm x) + (1 / 2 : ℝ) * leftTerm x) μ := by
      exact ((hbound_int.const_mul (2 * A.1.Λ)).add (hleft_int.const_mul (1 / 2 : ℝ))).congr
        (Filter.Eventually.of_forall fun x => by simp [Pi.add_apply, mul_assoc])
    simpa [mul_assoc, add_comm, add_left_comm, add_assoc] using htmp
  have hcrossAbs_int :
      Integrable crossAbs μ := by
    refine Integrable.mono' hcross_upper_int ?_ ?_
    · exact
        (by
          simpa [crossAbs, gradEtaNorm, fluxNorm, mul_assoc, mul_left_comm, mul_comm] using
            (((((hη.continuous.norm.aemeasurable).mul hψ_aemeas.norm).mul hgradEtaNorm_aemeas).mul
              hfluxNorm_aemeas.norm).const_mul (2 : ℝ)).aestronglyMeasurable)
    · filter_upwards [hcross_upper_pt] with x hx
      have hcross_nonneg : 0 ≤ crossAbs x := by
        dsimp [crossAbs, gradEtaNorm, fluxNorm]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg _))
            (norm_nonneg _))
          (abs_nonneg _)
      rw [Real.norm_of_nonneg hcross_nonneg]
      exact hx
  have hcrossInner_int :
      Integrable crossInner μ := by
    exact (hcore_int.add hleft_int).congr
      (Filter.Eventually.of_forall fun x => by simp [Pi.add_apply, coreIntegrand])
  have hcrossInner_abs_le :
      ∀ᵐ x ∂μ, |crossInner x| ≤ crossAbs x := by
    filter_upwards with x
    have hψ_nonneg : 0 ≤ ψ x := superExactShiftPow_nonneg (ε := ε) (a := p - 1) hε
    have hinner :
        |inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x)| ≤
          fluxNorm x * gradEtaNorm x := by
      have := abs_real_inner_le_norm (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x)
      change
        |inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x)| ≤
          ‖matMulE (A.1.a x) (hu1.weakGrad x)‖ * ‖fderiv ℝ η x‖
      simpa [fluxNorm, gradEtaNorm, super_norm_fderivVec_eq_norm_fderiv (d := d) (η := η) (x := x),
        mul_comm] using this
    have hflux_nonneg : 0 ≤ fluxNorm x := by simp [fluxNorm]
    dsimp [crossInner, crossAbs, gradEtaNorm, fluxNorm]
    calc
      |(2 * η x * ψ x) *
          inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x)|
          = (2 * |η x| * |ψ x|) *
            |inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hψ_nonneg]
              ring
      _ ≤ (2 * |η x| * |ψ x|) * (fluxNorm x * gradEtaNorm x) := by
            exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 2 * |η x| * |ψ x| * gradEtaNorm x * |fluxNorm x| := by
            rw [abs_of_nonneg hψ_nonneg, abs_of_nonneg hflux_nonneg]
            ring
  have hcrossInner_le :
      ∀ᵐ x ∂μ, crossInner x ≤ crossAbs x := by
    filter_upwards [hcrossInner_abs_le] with x hx
    exact (abs_le.mp hx).2
  have hcore_nonneg :
      0 ≤ ∫ x in Ω, coreIntegrand x ∂volume := by
    have hbilin_eq :
        bilinFormOfCoeff A.1 hu1 hwφ = ∫ x in Ω, coreIntegrand x ∂volume := by
      unfold bilinFormOfCoeff
      calc
        ∫ x in Ω1, bilinFormIntegrandOfCoeff A.1 hu1 hwφ x ∂volume
            = ∫ x in Ω1, coreIntegrand x ∂volume := by
                exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => (hcore_eq x).symm
        _ = ∫ x in Ω, coreIntegrand x ∂volume := hcore_integral_eq
    rw [← hbilin_eq]
    exact hsuper_test
  have hcore_split :
      ∫ x in Ω, coreIntegrand x ∂volume =
        -∫ x in Ω, leftTerm x ∂volume + ∫ x in Ω, crossInner x ∂volume := by
    change ∫ x, coreIntegrand x ∂μ = -∫ x, leftTerm x ∂μ + ∫ x, crossInner x ∂μ
    rw [show coreIntegrand = fun x => -leftTerm x + crossInner x by
          funext x
          simp [coreIntegrand]]
    change ∫ x, (-leftTerm x + crossInner x) ∂μ = -∫ x, leftTerm x ∂μ + ∫ x, crossInner x ∂μ
    calc
      ∫ x, (-leftTerm x + crossInner x) ∂μ
          = ∫ x, -leftTerm x ∂μ + ∫ x, crossInner x ∂μ := by
              simpa using integral_add hleft_int.neg hcrossInner_int
      _ = -∫ x, leftTerm x ∂μ + ∫ x, crossInner x ∂μ := by
            rw [integral_neg]
  have hleft_le_cross :
      ∫ x in Ω, leftTerm x ∂volume ≤ ∫ x in Ω, crossAbs x ∂volume := by
    have hcrossInner_le_int :
        ∫ x in Ω, crossInner x ∂volume ≤ ∫ x in Ω, crossAbs x ∂volume := by
      exact integral_mono_ae hcrossInner_int hcrossAbs_int hcrossInner_le
    linarith [hcore_nonneg, hcore_split, hcrossInner_le_int]
  have hleft_bound :
      ∫ x in Ω, leftTerm x ∂volume ≤ 4 * A.1.Λ * ∫ x in Ω, boundTerm x ∂volume := by
    exact weighted_absorb (μ := μ) (Quad := Equad) (M := fluxNorm) (η := η)
      (ζ := gradEtaNorm) (ψ := ψ) (ψd := ψd) (Λ := A.1.Λ) A.1.Λ_pos
      (by simpa [μ] using hleft_le_cross) hcoeff hψd_pos hleft_int hcrossAbs_int hbound_int
  have hTermA_pt :
      ∀ᵐ x ∂μ, termAfun x ≤ (p ^ 2 / (4 * (1 - p))) * leftTerm x := by
    have hcoer :
        ∀ᵐ x ∂μ, ‖hu1.weakGrad x‖ ^ 2 ≤ Equad x := by
      exact ae_restrict_of_ae_restrict_of_subset hΩ_sub_Ω1 <| by
        filter_upwards [A.1.coercive] with x hx
        simpa [Equad, bilinFormIntegrandOfCoeff, real_inner_comm, A.2] using hx (hu1.weakGrad x)
    filter_upwards [hcoer, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxcoer hx
    have hux : 0 < u x := hu_pos x (hΩ_sub_Ω1 hx)
    have hψd_nonneg : 0 ≤ ψd x := by
      dsimp [ψd]
      exact (superExactFwd_test_deriv_neg_pos (ε := ε) (p := p) hε hp hp1 hux).le
    have hα :
        (deriv (superExactShiftReg ε (p / 2)) (u x)) ^ 2 =
          (p ^ 2 / (4 * (1 - p))) * ψd x := by
      dsimp [ψd]
      simpa using superExactFwd_power_deriv_sq (ε := ε) (p := p) hε hp hp1 hux
    have hconst_nonneg : 0 ≤ p ^ 2 / (4 * (1 - p)) := by
      have hden : 0 ≤ 4 * (1 - p) := by nlinarith
      exact div_nonneg (sq_nonneg _) hden
    have hscaled :
        η x ^ 2 * ψd x * ‖hu1.weakGrad x‖ ^ 2 ≤ leftTerm x := by
      dsimp [leftTerm]
      exact mul_le_mul_of_nonneg_left hxcoer (mul_nonneg (sq_nonneg _) hψd_nonneg)
    calc
      termAfun x
          = (p ^ 2 / (4 * (1 - p))) * (η x ^ 2 * ψd x * ‖hu1.weakGrad x‖ ^ 2) := by
              dsimp [termAfun, leftTerm]
              rw [hα]
              ring
      _ ≤ (p ^ 2 / (4 * (1 - p))) * leftTerm x := by
            exact mul_le_mul_of_nonneg_left hscaled hconst_nonneg
  have hTermA_int :
      Integrable termAfun μ := by
    refine Integrable.mono' (hleft_int.const_mul (p ^ 2 / (4 * (1 - p)))) ?_ ?_
    · have hα_aemeas :
          AEMeasurable (fun x => deriv (superExactShiftReg ε (p / 2)) (u x)) μ := by
        have h1 : ContDiff ℝ 1 (superExactShiftReg ε (p / 2)) :=
          (superExactShiftReg_contDiff (ε := ε) (a := p / 2) hε).of_le (by simp)
        exact h1.continuous_deriv_one.measurable.comp_aemeasurable
          hu.memLp.aestronglyMeasurable.aemeasurable
      exact ((((hη.continuous.pow 2).aemeasurable).mul (hα_aemeas.pow aemeasurable_const)).mul
        (hu.weakGrad_memLp.aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const)).aestronglyMeasurable
    · filter_upwards [hTermA_pt] with x hx
      have hterm_nonneg : 0 ≤ termAfun x := by
        dsimp [termAfun]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      have hrhs_nonneg : 0 ≤ (p ^ 2 / (4 * (1 - p))) * leftTerm x := by
        exact le_trans hterm_nonneg hx
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg, abs_of_nonneg hrhs_nonneg] using hx
  have hbound_est :
      ∫ x in Ω, boundTerm x ∂volume ≤
        (Cη ^ 2 / (1 - p)) * ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume := by
    simpa [Ω, μ, boundTerm, gradEtaNorm, ψ, ψd] using
      superExactFwd_boundTerm_bound_on_ball (d := d) (u := u) (η := η) (ε := ε) (p := p)
        (s := s) (Cη := Cη) hε hp hp1 hs (fun x hx => hu_pos x (hΩ_sub_Ω1 hx)) hu hpInt hη
        hCη_nonneg hη_grad_bound
  have hTermA :
      ∫ x in Ω, termAfun x ∂volume ≤
        A.1.Λ * (p / (1 - p)) ^ 2 * Cη ^ 2 *
          ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume := by
    have hcoreA :
        ∫ x in Ω, termAfun x ∂volume ≤
          (p ^ 2 / (4 * (1 - p))) * ∫ x, leftTerm x ∂μ := by
      have hmono :
          ∫ x, termAfun x ∂μ ≤
            ∫ x, (p ^ 2 / (4 * (1 - p))) * leftTerm x ∂μ := by
        exact integral_mono_ae hTermA_int (hleft_int.const_mul (p ^ 2 / (4 * (1 - p)))) hTermA_pt
      simpa [μ, integral_const_mul] using hmono
    calc
      ∫ x in Ω, termAfun x ∂volume
          ≤ (p ^ 2 / (4 * (1 - p))) * ∫ x, leftTerm x ∂μ := hcoreA
      _ ≤ (p ^ 2 / (4 * (1 - p))) * (4 * A.1.Λ * ∫ x, boundTerm x ∂μ) := by
            have hconst_nonneg : 0 ≤ p ^ 2 / (4 * (1 - p)) := by
              have hden : 0 ≤ 4 * (1 - p) := by nlinarith
              exact div_nonneg (sq_nonneg _) hden
            exact mul_le_mul_of_nonneg_left hleft_bound hconst_nonneg
      _ ≤ (p ^ 2 / (4 * (1 - p))) *
            (4 * A.1.Λ *
              ((Cη ^ 2 / (1 - p)) * ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume)) := by
            have hconst_nonneg : 0 ≤ p ^ 2 / (4 * (1 - p)) := by
              have hden : 0 ≤ 4 * (1 - p) := by nlinarith
              exact div_nonneg (sq_nonneg _) hden
            have hΛ_nonneg : 0 ≤ 4 * A.1.Λ := by nlinarith [A.1.Λ_pos]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbound_est hΛ_nonneg) hconst_nonneg
      _ = A.1.Λ * (p / (1 - p)) ^ 2 * Cη ^ 2 *
            ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume := by
            have hp1' : 1 - p ≠ 0 := by linarith
            field_simp [hp1']
  have hTermB_int :
      Integrable termBfun μ := by
    have hpow_int :
        IntegrableOn (fun x => superExactShiftPow ε p (u x)) Ω volume :=
      superExactFwd_shiftPow_integrableOn_ball (u := u) (ε := ε) (p := p) (s := s)
        hε hp hp1 hs (fun x hx => hu_pos x (hΩ_sub_Ω1 hx)) hu hpInt
    refine Integrable.mono' (hpow_int.const_mul (Cη ^ 2)) ?_ ?_
    · exact
        (((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.aemeasurable.pow
          aemeasurable_const).mul
          ((superExactShiftPow_comp_aemeasurable (Ω := Ω) (u := u) (ε := ε)
            (a := p / 2) hε hu).pow aemeasurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hux : 0 < u x := hu_pos x (hΩ_sub_Ω1 hx)
      have hlhs_nonneg : 0 ≤ termBfun x := by positivity
      have hrhs_nonneg :
          0 ≤ Cη ^ 2 * superExactShiftPow ε p (u x) := by
        exact mul_nonneg (sq_nonneg _) (superExactShiftPow_nonneg (ε := ε) (a := p) hε)
      have hle :=
        superExactFwd_termB_pointwise (u := u) (η := η) (ε := ε) (p := p) (Cη := Cη)
          (x := x) hε hCη_nonneg hη_grad_bound hux
      rw [Real.norm_of_nonneg hlhs_nonneg]
      change ‖fderiv ℝ η x‖ ^ 2 * (superExactShiftPow ε (p / 2) (u x)) ^ 2 ≤
        Cη ^ 2 * superExactShiftPow ε p (u x)
      exact hle
  have hTermB :
      ∫ x in Ω, termBfun x ∂volume ≤
        Cη ^ 2 * ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume := by
    simpa [Ω, termBfun] using
      superExactFwd_termB_bound_on_ball (d := d) (u := u) (η := η) (ε := ε) (p := p)
        (s := s) (Cη := Cη) hε hp hp1 hs (fun x hx => hu_pos x (hΩ_sub_Ω1 hx)) hu hpInt hη
        hCη_nonneg hη_grad_bound
  have hgrad_split :
      ∫ x in Ω, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * ∫ x in Ω, termAfun x ∂volume +
          2 * ∫ x in Ω, termBfun x ∂volume := by
    have hupper_int :
        Integrable (fun x => 2 * termAfun x + 2 * termBfun x) μ := by
      exact (hTermA_int.const_mul (2 : ℝ)).add (hTermB_int.const_mul (2 : ℝ))
    have hmono :
        ∫ x, ‖hwv.weakGrad x‖ ^ 2 ∂μ ≤
          ∫ x, 2 * termAfun x + 2 * termBfun x ∂μ := by
      refine integral_mono_ae ?_ hupper_int ?_
      · simpa [pow_two, μ] using hwv.weakGrad_norm_memLp.integrable_sq
      · filter_upwards with x
        simpa [μ, hwv, hwvBig, termAfun, termBfun, add_assoc, add_left_comm, add_comm,
          mul_assoc, MemW1pWitness.restrict] using
          (superExactPowerCutoffWitness_norm_sq_le (d := d) (u := u) (η := η) (ε := ε)
            (a := p / 2) (s := s) (Cη := Cη) hε ha_pow hu1 hη hη_bound
            hη_grad_bound hη_sub_ball x)
    calc
      ∫ x in Ω, ‖hwv.weakGrad x‖ ^ 2 ∂volume = ∫ x, ‖hwv.weakGrad x‖ ^ 2 ∂μ := by
            rfl
      _ ≤ ∫ x, 2 * termAfun x + 2 * termBfun x ∂μ := hmono
      _ = 2 * ∫ x in Ω, termAfun x ∂volume +
            2 * ∫ x in Ω, termBfun x ∂volume := by
            rw [integral_add (hTermA_int.const_mul (2 : ℝ)) (hTermB_int.const_mul (2 : ℝ)),
              integral_const_mul, integral_const_mul]
  refine ⟨hwv, hvW01, ?_⟩
  have hI_nonneg :
      0 ≤ ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume := by
    apply setIntegral_nonneg_ae Metric.isOpen_ball.measurableSet
    filter_upwards with x hx
    exact superExactShiftPow_nonneg (ε := ε) (a := p) hε
  calc
    ∫ x in Ω, ‖hwv.weakGrad x‖ ^ 2 ∂volume
        ≤ 2 * ∫ x in Ω, termAfun x ∂volume +
            2 * ∫ x in Ω, termBfun x ∂volume := hgrad_split
    _ ≤ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 * Cη ^ 2 *
            ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume) +
          2 * (Cη ^ 2 * ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hTermA (by positivity))
              (mul_le_mul_of_nonneg_left hTermB (by positivity))
    _ = 2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Ω, superExactShiftPow ε p (u x) ∂volume := by
            ring
end DeGiorgi
