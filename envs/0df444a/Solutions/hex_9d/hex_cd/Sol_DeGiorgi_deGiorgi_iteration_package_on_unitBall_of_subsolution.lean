-- Prove2me | solution 1 for DeGiorgi.deGiorgi_iteration_package_on_unitBall_of_subsolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:37:10.829067+00:00
-- url     : https://prove2.me/submissions/0c8060f3-e43e-4c03-b419-1cf1ff52d9d2

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_cf.hex_04.Thm_DeGiorgi_deGiorgiRadius_gt_half
import Theorems.hex_12.hex_84.Thm_DeGiorgi_deGiorgiRadius_lt_one
import Theorems.hex_c5.hex_49.Thm_DeGiorgi_Cutoff_exists
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_c6.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_nonneg
import Theorems.hex_58.hex_c3.Thm_DeGiorgi_HasWeakPartialDeriv_ae_eq
import Theorems.hex_d3.hex_7e.Thm_DeGiorgi_MemW1pWitness_ae_eq
import Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_1a.hex_61.Thm_DeGiorgi_caccioppoli_weighted_on_ball_of_posPartApprox
import Theorems.hex_81.hex_3d.Thm_DeGiorgi_deGiorgiFderivVec_apply
import Theorems.hex_06.hex_58.Thm_DeGiorgi_deGiorgiLevel_gap
import Theorems.hex_a7.hex_99.Thm_DeGiorgi_deGiorgiRadius_gap
import Theorems.hex_37.hex_f7.Thm_DeGiorgi_deGiorgi_cutoffSobolev_on_concentricBalls_of_posPartApprox
import Theorems.hex_af.hex_a2.Thm_DeGiorgi_deGiorgi_cutoff_gradient_bound_of_weighted
import Theorems.hex_a1.hex_14.Thm_DeGiorgi_deGiorgi_norm_fderivVec_eq_norm_fderiv
import Theorems.hex_fa.hex_dc.Thm_DeGiorgi_deGiorgi_preiter_of_energy
import Theorems.hex_98.hex_20.Thm_DeGiorgi_exists_smooth_W12_approx_on_unitBall
import Theorems.hex_9d.hex_dc.Thm_DeGiorgi_isSubsolution_memW1p
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section LinftyAssembly
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d] in
private lemma setIntegral_ball_eq_of_zero_off_innerBall
    {f : E → ℝ} {x₀ : E} {r s : ℝ}
    (hrs : r < s)
    (_hf_int : IntegrableOn f (Metric.ball x₀ s) volume)
    (hzero :
      ∀ x ∈ Metric.ball x₀ s, x ∉ Metric.ball x₀ r → f x = 0) :
    ∫ x in Metric.ball x₀ s, f x ∂volume =
      ∫ x in Metric.ball x₀ r, f x ∂volume := by
  let Ω : Set E := Metric.ball x₀ s
  let B : Set E := Metric.ball x₀ r
  have hsub : B ⊆ Ω := Metric.ball_subset_ball (le_of_lt hrs)
  have hB_meas : MeasurableSet B := by
    simpa [B] using measurableSet_ball
  have h_eq :
      (fun x => f x) =ᵐ[volume.restrict Ω] B.indicator f := by
    refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
    filter_upwards with x hxΩ
    by_cases hxB : x ∈ B
    · simp [B, hxB]
    · simp [B, hxB, hzero x hxΩ hxB]
  calc
    ∫ x in Ω, f x ∂volume = ∫ x, B.indicator f x ∂(volume.restrict Ω) := by
      exact integral_congr_ae h_eq
    _ = ∫ x in B, f x ∂(volume.restrict Ω) := by
      simpa using
        (integral_indicator (μ := volume.restrict Ω) (s := B) (f := f) hB_meas)
    _ = ∫ x in B, f x ∂volume := by
      rw [Measure.restrict_restrict_of_subset hsub]
end LinftyAssembly
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u) :
    0 < K_DeGiorgi_subsolution d A ∧
      ∀ {lamStar : ℝ}, 0 < lamStar →
        IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
          (Metric.ball (0 : E) (1 / 2 : ℝ)) volume ∧
        (∀ n,
          IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
            (Metric.ball (0 : E) (deGiorgiRadius n)) volume) ∧
        (∀ n,
          deGiorgiEnergySeq u (0 : E) lamStar (n + 1) ≤
            K_DeGiorgi_subsolution d A /
              ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
                (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
              deGiorgiEnergySeq u (0 : E) lamStar n ^ (1 + 2 / (d : ℝ))) := by
  let hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1) :=
    DeGiorgi.MemW1p.someWitness (isSubsolution_memW1p hsub)
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  have happroxUnit :
      ∀ θ : ℝ,
        ∃ ψ : ℕ → E → ℝ,
          (∀ n, ContDiff ℝ 1 (ψ n)) ∧
          (∀ n, HasCompactSupport (ψ n)) ∧
          Tendsto
            (fun n =>
              eLpNorm (fun x => ψ n x - (u x - θ)) 2
                (volume.restrict (Metric.ball (0 : E) 1)))
            atTop (nhds 0) ∧
          (∀ i : Fin d,
            Tendsto
              (fun n =>
                eLpNorm
                  (fun x =>
                    (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
                  2 (volume.restrict (Metric.ball (0 : E) 1)))
              atTop (nhds 0)) := by
    intro θ
    let huShift : MemW1pWitness 2 (fun x => u x - θ) (Metric.ball (0 : E) 1) :=
      hu1.sub_const isOpen_ball θ
    rcases exists_smooth_W12_approx_on_unitBall (d := d) huShift with
      ⟨ψ, hψ_smooth, hψ_compact, hψ_fun, hψ_grad⟩
    refine ⟨ψ, ?_, hψ_compact, hψ_fun, ?_⟩
    · intro n
      exact (hψ_smooth n).of_le (by norm_num)
    · intro i
      dsimp only [huShift, MemW1pWitness.sub_const] at hψ_grad
      exact hψ_grad i
  let Kraw : ℝ :=
    (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2)
  let K : ℝ := K_DeGiorgi_subsolution d A
  have hK_eq : K = Kraw + 1 := by
    dsimp [K, Kraw, K_DeGiorgi_subsolution]
  have hKraw_nonneg : 0 ≤ Kraw := by
    dsimp [Kraw]
    have hratio_nonneg : 0 ≤ ellipticityRatio A + 1 := by
      linarith [A.ellipticityRatio_nonneg]
    have htmp_nonneg : 0 ≤ (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2 := by
      exact mul_nonneg hratio_nonneg (sq_nonneg _)
    have hfactor_nonneg : 0 ≤ 8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2 := by
      have h8_nonneg : (0 : ℝ) ≤ 8 := by norm_num
      simpa [mul_assoc] using mul_nonneg h8_nonneg htmp_nonneg
    exact mul_nonneg (sq_nonneg _) hfactor_nonneg
  have hKraw_le_K : Kraw ≤ K := by
    rw [hK_eq]
    linarith
  have hK : 0 < K := by
    rw [hK_eq]
    linarith
  refine ⟨by simpa [K] using hK, ?_⟩
  intro lamStar hLamStar
  have hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball (0 : E) (1 / 2 : ℝ)) volume := by
    let hwStar1 : MemW1pWitness 2 (positivePartSub u lamStar) (Metric.ball (0 : E) 1) :=
      positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := 1)
        zero_lt_one hu1 lamStar (happroxUnit lamStar)
    have hStarInt1 :
        IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
          (Metric.ball (0 : E) 1) volume := by
      simpa [IntegrableOn, pow_two] using hwStar1.memLp.integrable_sq
    exact hStarInt1.mono_set (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball (0 : E) (deGiorgiRadius n)) volume := by
    intro n
    let θ : ℝ := deGiorgiLevel lamStar n
    let hwθ1 : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball (0 : E) 1) :=
      positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := 1)
        zero_lt_one hu1 θ (happroxUnit θ)
    have hθInt1 :
        IntegrableOn (fun x => |positivePartSub u θ x| ^ 2)
          (Metric.ball (0 : E) 1) volume := by
      simpa [IntegrableOn, θ, pow_two] using hwθ1.memLp.integrable_sq
    exact hθInt1.mono_set (Metric.ball_subset_ball (le_of_lt (deGiorgiRadius_lt_one n)))
  have hpre :
      ∀ n,
        deGiorgiEnergySeq u (0 : E) lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u (0 : E) lamStar n ^ (1 + 2 / (d : ℝ)) := by
    intro n
    let r : ℝ := deGiorgiRadius (n + 1)
    let s : ℝ := deGiorgiRadius n
    let θ : ℝ := deGiorgiLevel lamStar n
    let lam : ℝ := deGiorgiLevel lamStar (n + 1)
    have hr : 0 < r := by
      dsimp [r]
      linarith [deGiorgiRadius_gt_half (n + 1)]
    have hs : 0 < s := by
      dsimp [s]
      linarith [deGiorgiRadius_gt_half n]
    have hrs : r < s := by
      have hgap : 0 < s - r := by
        dsimp [s, r]
        rw [deGiorgiRadius_gap]
        positivity
      linarith
    have hs_lt_one : s < 1 := by
      dsimp [s]
      exact deGiorgiRadius_lt_one n
    have hθl : θ < lam := by
      have hgap : 0 < lam - θ := by
        dsimp [lam, θ]
        rw [deGiorgiLevel_gap]
        positivity
      linarith
    have hsr_pos : 0 < s - r := sub_pos.mpr hrs
    let huS : MemW1pWitness 2 u (Metric.ball (0 : E) s) :=
      hu1.restrict isOpen_ball (Metric.ball_subset_ball (le_of_lt hs_lt_one))
    have happroxBallTheta :
        ∃ ψ : ℕ → E → ℝ,
          (∀ n, ContDiff ℝ 1 (ψ n)) ∧
          (∀ n, HasCompactSupport (ψ n)) ∧
          Tendsto
            (fun n =>
              eLpNorm (fun x => ψ n x - (u x - θ)) 2
                (volume.restrict (Metric.ball (0 : E) s)))
            atTop (nhds 0) ∧
          (∀ i : Fin d,
            Tendsto
              (fun n =>
                eLpNorm
                  (fun x =>
                    (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - huS.weakGrad x i)
                  2 (volume.restrict (Metric.ball (0 : E) s)))
              atTop (nhds 0)) := by
      rcases happroxUnit θ with ⟨ψ, hψ_smooth, hψ_compact, hψ_fun, hψ_grad⟩
      refine ⟨ψ, hψ_smooth, hψ_compact, ?_, ?_⟩
      · refine ENNReal.tendsto_nhds_zero.2 ?_
        intro ε hε
        filter_upwards [ENNReal.tendsto_nhds_zero.1 hψ_fun ε hε] with m hm
        exact le_trans
          (eLpNorm_mono_measure (fun x => ψ m x - (u x - θ))
            (Measure.restrict_mono_set volume
              (Metric.ball_subset_ball (le_of_lt hs_lt_one))))
          hm
      · intro i
        refine ENNReal.tendsto_nhds_zero.2 ?_
        intro ε hε
        filter_upwards [ENNReal.tendsto_nhds_zero.1 (hψ_grad i) ε hε] with m hm
        have hmono :
            eLpNorm
              (fun x =>
                (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - huS.weakGrad x i)
              2 (volume.restrict (Metric.ball (0 : E) s)) ≤
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
                2 (volume.restrict (Metric.ball (0 : E) 1)) := by
          exact
            eLpNorm_mono_measure
              (fun x =>
                (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
              (Measure.restrict_mono_set volume
                (Metric.ball_subset_ball (le_of_lt hs_lt_one)))
        exact le_trans hmono hm
    let R : ℝ := (r + s) / 2
    have hR : r < R := by
      dsimp [R]
      linarith
    have hR_lt_s : R < s := by
      dsimp [R]
      linarith
    obtain ⟨ηCut, _⟩ := Cutoff.exists (d := d) (0 : E) (r := r) (R := R) hr hR
    let η : E → ℝ := ηCut.toFun
    let Cη : ℝ := 2 * (Mst : ℝ) * (s - r)⁻¹
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := ηCut.smooth
    have hη_nonneg : ∀ x, 0 ≤ η x := ηCut.nonneg
    have hη_eq_one : ∀ x ∈ Metric.ball (0 : E) r, η x = 1 := ηCut.eq_one
    have hη_bound : ∀ x, |η x| ≤ 1 := by
      intro x
      rw [abs_of_nonneg (ηCut.nonneg x)]
      exact ηCut.le_one x
    have hη_sub_ball_s : tsupport η ⊆ Metric.ball (0 : E) s := by
      exact ηCut.support_subset.trans (Metric.closedBall_subset_ball hR_lt_s)
    have hη_sub_ball1 : tsupport η ⊆ Metric.ball (0 : E) 1 := by
      exact hη_sub_ball_s.trans (Metric.ball_subset_ball (le_of_lt hs_lt_one))
    have hCη : 0 ≤ Cη := by
      dsimp [Cη]
      positivity
    have hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη := by
      intro x
      have hmid :
          (((r + s) / 2 : ℝ) - r) = (s - r) / 2 := by
        ring
      have h_inv : ((((r + s) / 2 : ℝ) - r)⁻¹) = 2 * (s - r)⁻¹ := by
        rw [hmid]
        field_simp [hsr_pos.ne']
      calc
        ‖fderiv ℝ η x‖ ≤ ↑Mst * ((((r + s) / 2 : ℝ) - r)⁻¹) := by
          simpa [η, R] using ηCut.grad_bound x
        _ = 2 * (Mst : ℝ) * (s - r)⁻¹ := by
          rw [h_inv]
          ring
        _ = Cη := by
          rfl
    obtain ⟨hwηθ, hsob⟩ :=
      deGiorgi_cutoffSobolev_on_concentricBalls_of_posPartApprox
        (d := d) hd hs hr hrs huS happroxBallTheta hθl hη hη_nonneg
        hη_eq_one hη_bound hη_sub_ball_s
    let hwθ1 : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball (0 : E) 1) :=
      positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := 1)
        zero_lt_one hu1 θ (happroxUnit θ)
    let hwθs : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball (0 : E) s) :=
      hwθ1.restrict isOpen_ball (Metric.ball_subset_ball (le_of_lt hs_lt_one))
    have hweighted_unit :
        ∫ x in Metric.ball (0 : E) 1, η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ∂volume ≤
          4 * ellipticityRatio A *
            ∫ x in Metric.ball (0 : E) 1,
              ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 ∂volume := by
      simpa [hwθ1] using
        caccioppoli_weighted_on_ball_of_posPartApprox
          (d := d) (x₀ := (0 : E)) (s := 1) (u := u) (η := η) (Cη := Cη) (k := θ)
          A zero_lt_one hsub hu1 (happroxUnit θ) hη hη_nonneg hη_bound
          hCη hη_grad_bound hη_sub_ball1
    have hleft_int_unit :
        IntegrableOn (fun x => η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2)
          (Metric.ball (0 : E) 1) volume := by
      have hgradSqInt :
          Integrable (fun x => ‖hwθ1.weakGrad x‖ ^ 2)
            (volume.restrict (Metric.ball (0 : E) 1)) := by
        simpa [pow_two] using hwθ1.weakGrad_norm_memLp.integrable_sq
      refine Integrable.mono' hgradSqInt ?_ ?_
      · exact
          (((hη.continuous.pow 2).aemeasurable).mul
            hgradSqInt.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      · filter_upwards with x
        have hηx_nonneg : 0 ≤ η x := hη_nonneg x
        have hηx_le_one : η x ≤ 1 := by
          simpa [abs_of_nonneg hηx_nonneg] using hη_bound x
        have hηx_sq_le_one : η x ^ 2 ≤ 1 := by
          nlinarith
        have hgw_nonneg : 0 ≤ ‖hwθ1.weakGrad x‖ ^ 2 := by positivity
        have hprod_nonneg : 0 ≤ η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 := by positivity
        have hle :
            η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ≤ ‖hwθ1.weakGrad x‖ ^ 2 := by
          nlinarith
        simpa [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg, abs_of_nonneg hgw_nonneg] using hle
    have hright_int_unit :
        IntegrableOn (fun x => ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2)
          (Metric.ball (0 : E) 1) volume := by
      have hposSqInt :
          Integrable (fun x => |positivePartSub u θ x| ^ 2)
            (volume.restrict (Metric.ball (0 : E) 1)) := by
        simpa [pow_two] using hwθ1.memLp.integrable_sq
      refine Integrable.mono' (hposSqInt.const_mul (Cη ^ 2)) ?_ ?_
      · exact
          ((((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow 2).aemeasurable).mul
            hposSqInt.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      · filter_upwards with x
        have hfd_sq_le : ‖fderiv ℝ η x‖ ^ 2 ≤ Cη ^ 2 := by
          exact sq_le_sq.mpr (by
            simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hCη] using hη_grad_bound x)
        have hpos_nonneg : 0 ≤ |positivePartSub u θ x| ^ 2 := by positivity
        have hterm_nonneg :
            0 ≤ ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 := by positivity
        have hle :
            ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 ≤
              Cη ^ 2 * |positivePartSub u θ x| ^ 2 :=
          mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
        simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
    have hleft_eq :
        ∫ x in Metric.ball (0 : E) 1, η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ∂volume =
          ∫ x in Metric.ball (0 : E) s, η x ^ 2 * ‖hwθs.weakGrad x‖ ^ 2 ∂volume := by
      calc
        ∫ x in Metric.ball (0 : E) 1, η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ∂volume
            = ∫ x in Metric.ball (0 : E) s, η x ^ 2 * ‖hwθ1.weakGrad x‖ ^ 2 ∂volume := by
                refine setIntegral_ball_eq_of_zero_off_innerBall (x₀ := (0 : E)) hs_lt_one
                  hleft_int_unit ?_
                intro x hx1 hxs
                have hηx : η x = 0 := by
                  exact zero_outside_of_tsupport_subset
                    (Ω := Metric.ball (0 : E) s) hη_sub_ball_s hxs
                simp [hηx]
        _ = ∫ x in Metric.ball (0 : E) s, η x ^ 2 * ‖hwθs.weakGrad x‖ ^ 2 ∂volume := by
              rfl
    have hright_eq :
        ∫ x in Metric.ball (0 : E) 1, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 ∂volume =
          ∫ x in Metric.ball (0 : E) s, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2
            ∂volume := by
      refine setIntegral_ball_eq_of_zero_off_innerBall (x₀ := (0 : E)) hs_lt_one
        hright_int_unit ?_
      intro x hx1 hxs
      have hfdv_zero : deGiorgiFderivVec η x = 0 := by
        ext i
        rw [deGiorgiFderivVec_apply]
        exact fderiv_apply_zero_outside_of_tsupport_subset
          (Ω := Metric.ball (0 : E) s) (hf := hη) hη_sub_ball_s hxs i
      have hfd_zero : ‖fderiv ℝ η x‖ = 0 := by
        rw [← deGiorgi_norm_fderivVec_eq_norm_fderiv (η := η) (x := x), hfdv_zero, norm_zero]
      simp [hfd_zero]
    have hweighted_small :
        ∫ x in Metric.ball (0 : E) s, η x ^ 2 * ‖hwθs.weakGrad x‖ ^ 2 ∂volume ≤
          4 * ellipticityRatio A *
            ∫ x in Metric.ball (0 : E) s,
              ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u θ x| ^ 2 ∂volume := by
      rw [← hleft_eq, ← hright_eq]
      exact hweighted_unit
    let Iθ : ℝ := deGiorgiEnergySeq u (0 : E) lamStar n
    let Ilam : ℝ := deGiorgiEnergySeq u (0 : E) lamStar (n + 1)
    let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball (0 : E) s) :=
      deGiorgiCutoffTestWitnessWeighted
        isOpen_ball hwθs hη (by norm_num) hCη hη_bound hη_grad_bound
    have hgrad_bound_phi :
        ∫ x in Metric.ball (0 : E) s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume ≤
          (8 * (ellipticityRatio A + 1) * Cη ^ 2) * Iθ := by
      simpa [Iθ, deGiorgiEnergySeq, hwφ, s, θ] using
        deGiorgi_cutoff_gradient_bound_of_weighted
          (x₀ := (0 : E)) (s := s) (u := u) (η := η) (k := θ)
          (Cη := Cη) (Cw := ellipticityRatio A)
          A.ellipticityRatio_nonneg hwθs hη hη_nonneg hη_bound hCη hη_grad_bound
          hweighted_small
    have hgrad_ae :
        hwηθ.weakGrad =ᵐ[volume.restrict (Metric.ball (0 : E) s)] hwφ.weakGrad :=
      MemW1pWitness.ae_eq isOpen_ball hwηθ hwφ
    have henergy :
        ∫ x in Metric.ball (0 : E) s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume ≤
          (8 * (ellipticityRatio A + 1) * Cη ^ 2) * Iθ := by
      have hgrad_eq :
          ∫ x in Metric.ball (0 : E) s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume =
            ∫ x in Metric.ball (0 : E) s, ‖hwφ.weakGrad x‖ ^ 2 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad_ae] with x hx
        simp [hx]
      rw [hgrad_eq]
      exact hgrad_bound_phi
    have hθ_int :
        Integrable (fun x => |positivePartSub u θ x| ^ 2)
          (volume.restrict (Metric.ball (0 : E) s)) := by
      simpa [pow_two] using hwθs.memLp.integrable_sq
    have hIθ_nonneg : 0 ≤ Iθ := by
      dsimp [Iθ, deGiorgiEnergySeq]
      refine integral_nonneg ?_
      intro x
      positivity
    have hd_pos : 0 < (d : ℝ) := by
      linarith
    have hCenergy_nonneg : 0 ≤ 8 * (ellipticityRatio A + 1) * Cη ^ 2 := by
      nlinarith [A.ellipticityRatio_nonneg, sq_nonneg Cη]
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) s)) := by
      rw [isFiniteMeasure_restrict]
      exact measure_ball_lt_top.ne
    have hpre_raw :
        Ilam ≤
          (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
            ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := by
      have hsob' :
          Ilam ≤
            (C_gns d 2) ^ 2 *
              (∫ x in Metric.ball (0 : E) s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
              ((volume.restrict (Metric.ball (0 : E) s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by
        simpa [Ilam, deGiorgiEnergySeq, r, lam] using hsob
      exact
        deGiorgi_preiter_of_energy
          (μ := volume.restrict (Metric.ball (0 : E) s))
          (d := d) hd_pos (u := u) (θ := θ) (lam := lam)
          (Ilam := Ilam)
          (Iθ := Iθ)
          (G := ∫ x in Metric.ball (0 : E) s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume)
          (Csob := (C_gns d 2) ^ 2)
          (Cenergy := 8 * (ellipticityRatio A + 1) * Cη ^ 2)
          hθl (sq_nonneg _) hCenergy_nonneg hIθ_nonneg hθ_int hsob'
          henergy (by simp [Iθ, deGiorgiEnergySeq, s, θ])
    have hgap_pos : 0 < lam - θ := sub_pos.mpr hθl
    have hCη_sq :
        Cη ^ 2 = (2 * (Mst : ℝ)) ^ 2 * (((s - r) ^ 2)⁻¹) := by
      dsimp [Cη]
      rw [mul_pow, inv_pow]
    have hpow_gap :
        ((((lam - θ) ^ 2)⁻¹) ^ (2 / (d : ℝ))) = (lam - θ) ^ (-(4 / (d : ℝ))) := by
      calc
        ((((lam - θ) ^ 2)⁻¹) ^ (2 / (d : ℝ)))
            = ((((lam - θ) ^ 2) ^ (-(1 : ℝ))) ^ (2 / (d : ℝ))) := by
                rw [Real.rpow_neg (by positivity), Real.rpow_one]
        _ = ((lam - θ) ^ 2) ^ ((-(1 : ℝ)) * (2 / (d : ℝ))) := by
              rw [← Real.rpow_mul (by positivity : 0 ≤ (lam - θ) ^ 2)]
        _ = ((lam - θ) ^ 2) ^ (-(2 / (d : ℝ))) := by
              congr 1
              ring
        _ = ((lam - θ) ^ (2 : ℝ)) ^ (-(2 / (d : ℝ))) := by
              congr 1
              exact (Real.rpow_natCast (lam - θ) 2).symm
        _ = (lam - θ) ^ (-(4 / (d : ℝ))) := by
              rw [← Real.rpow_mul hgap_pos.le]
              congr 1
              ring
    have hIθ_pow :
        Iθ ^ (2 / (d : ℝ)) * Iθ = Iθ ^ (1 + 2 / (d : ℝ)) := by
      by_cases hIθ_zero : Iθ = 0
      · have hexp1_pos : 0 < 2 / (d : ℝ) := by positivity
        have hexp2_pos : 0 < 1 + 2 / (d : ℝ) := by linarith
        simp [hIθ_zero, Real.zero_rpow hexp1_pos.ne', Real.zero_rpow hexp2_pos.ne']
      · have hIθ_pos : 0 < Iθ := lt_of_le_of_ne hIθ_nonneg (by simpa [eq_comm] using hIθ_zero)
        have hmul_one :
            Iθ ^ (2 / (d : ℝ)) * Iθ = Iθ ^ (2 / (d : ℝ)) * Iθ ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        calc
          Iθ ^ (2 / (d : ℝ)) * Iθ = Iθ ^ (2 / (d : ℝ)) * Iθ ^ (1 : ℝ) := hmul_one
          _ = Iθ ^ ((2 / (d : ℝ)) + 1) := by
            rw [← Real.rpow_add hIθ_pos]
          _ = Iθ ^ (1 + 2 / (d : ℝ)) := by
            congr 1
            ring
    have hcoeff_eq :
        (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) *
            ((2 * (Mst : ℝ)) ^ 2 * ((s - r) ^ 2)⁻¹)) *
            ((lam - θ) ^ (4 / (d : ℝ)))⁻¹ =
          Kraw * ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)))⁻¹ := by
      dsimp [Kraw]
      conv_rhs =>
        rw [_root_.mul_inv_rev]
        rw [mul_comm]
      ring
    have hrewrite :
        (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
            ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ =
          Kraw / ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ))) * Iθ ^ (1 + 2 / (d : ℝ)) := by
      rw [hCη_sq]
      rw [Real.mul_rpow (by positivity) hIθ_nonneg]
      rw [hpow_gap]
      have hstep :
          (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * ((2 * (Mst : ℝ)) ^ 2 * (((s - r) ^ 2)⁻¹))) *
              ((lam - θ) ^ (-(4 / (d : ℝ))) * Iθ ^ (2 / (d : ℝ))) * Iθ =
            (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * ((2 * (Mst : ℝ)) ^ 2 * (((s - r) ^ 2)⁻¹))) *
              (lam - θ) ^ (-(4 / (d : ℝ))) * (Iθ ^ (2 / (d : ℝ)) * Iθ) := by
        ring
      rw [hstep, hIθ_pow]
      rw [Real.rpow_neg hgap_pos.le, div_eq_mul_inv]
      have hcoeff_mul :
          ((C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) *
              ((2 * (Mst : ℝ)) ^ 2 * ((s - r) ^ 2)⁻¹)) *
              ((lam - θ) ^ (4 / (d : ℝ)))⁻¹) *
              Iθ ^ (1 + 2 / (d : ℝ)) =
            (Kraw * ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)))⁻¹) *
              Iθ ^ (1 + 2 / (d : ℝ)) := by
        exact congrArg (fun t : ℝ => t * Iθ ^ (1 + 2 / (d : ℝ))) hcoeff_eq
      simpa [div_eq_mul_inv, mul_assoc] using hcoeff_mul
    have hIθ_pow_nonneg : 0 ≤ Iθ ^ (1 + 2 / (d : ℝ)) := by
      exact Real.rpow_nonneg hIθ_nonneg _
    have hden_pos : 0 < (s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)) := by
      have hpow_pos : 0 < (lam - θ) ^ (4 / (d : ℝ)) := by
        exact Real.rpow_pos_of_pos hgap_pos _
      positivity
    have hden_inv_nonneg : 0 ≤ ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)))⁻¹ := by
      exact inv_nonneg.mpr (le_of_lt hden_pos)
    calc
      deGiorgiEnergySeq u (0 : E) lamStar (n + 1) = Ilam := by
          rfl
      _ ≤ (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * Cη ^ 2) *
            ((((lam - θ) ^ 2)⁻¹ * Iθ) ^ (2 / (d : ℝ))) * Iθ := hpre_raw
      _ = Kraw / ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ))) * Iθ ^ (1 + 2 / (d : ℝ)) := hrewrite
      _ ≤ K / ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ))) * Iθ ^ (1 + 2 / (d : ℝ)) := by
            let D : ℝ := ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ)))⁻¹
            let P : ℝ := Iθ ^ (1 + 2 / (d : ℝ))
            have hD_nonneg : 0 ≤ D := by
              dsimp [D]
              exact hden_inv_nonneg
            have hP_nonneg : 0 ≤ P := by
              dsimp [P]
              exact hIθ_pow_nonneg
            have hKD : Kraw * D ≤ K * D :=
              mul_le_mul_of_nonneg_right hKraw_le_K hD_nonneg
            have hKDP : Kraw * D * P ≤ K * D * P :=
              mul_le_mul_of_nonneg_right hKD hP_nonneg
            simpa [D, P, div_eq_mul_inv, mul_assoc]
              using hKDP
      _ = K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
            deGiorgiEnergySeq u (0 : E) lamStar n ^ (1 + 2 / (d : ℝ)) := by
            simp [Iθ, deGiorgiEnergySeq, r, s, θ, lam]
  exact ⟨hStarInt, hAint, hpre⟩
end DeGiorgi
