-- Prove2me | solution 1 for CVQKD.Operator.lintegral_matrix_gram_columns
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:57.337423+00:00
-- url     : https://prove2.me/submissions/349b4d27-1f31-48e4-952c-af2c9b36fc38

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
import Theorems.hex_ac.hex_46.Thm_CVQKD_Resolution_columnMatrix_volume_preserving
import Theorems.hex_b1.hex_92.Thm_CVQKD_Resolution_map_toEuclideanLin_volume

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Metric
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private lemma lintegral_fun_norm_volume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : E, f ‖x‖) =
      (Module.finrank ℝ E : ℝ≥0∞) * volume (ball (0 : E) 1) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := by
  calc
    (∫⁻ x : E, f ‖x‖) =
        ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂((volume : Measure E).comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E)) := by
      symm
      simpa only [restrict_compl_singleton] using
        (lintegral_subtype_comap (μ := (volume : Measure E))
          (measurableSet_singleton (0 : E)).compl (fun x : E => f ‖x‖))
    _ = ∫⁻ x : sphere (0 : E) 1 × Ioi (0 : ℝ), f x.2
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      simpa only [Function.comp_def, homeomorphUnitSphereProd_apply_snd_coe] using
        (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (f ∘ Subtype.val ∘ Prod.snd)
    _ = (volume : Measure E).toSphere Set.univ *
        ∫⁻ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
      rw [lintegral_prod _ (show Measurable (fun x : sphere (0 : E) 1 × Ioi (0 : ℝ) => f x.2) from
        hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable]
      simp only [lintegral_const, mul_comm]
    _ = _ := by
      rw [(volume : Measure E).toSphere_apply_univ, Measure.volumeIoiPow]
      congr 1
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
        (show Measurable (fun r : Ioi (0 : ℝ) => f r) from hf.comp measurable_subtype_coe)]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r)

private lemma lintegral_square_substitution (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioi (0 : ℝ), f u) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * f (r ^ 2) := by
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := fun r : ℝ => r ^ 2) (f' := fun r => 2 * r)
    (fun r _ => (hd r).hasDerivWithinAt)
    (fun x hx y hy h => by have hx0 : 0 < x := hx; have hy0 : 0 < y := hy; nlinarith) f
  rw [square_image_Ioi] at h
  refine h.trans (setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_))
  rw [abs_of_pos (mul_pos (by norm_num) (show 0 < r from hr))]

private lemma lintegral_normSq_complex (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : ℂ, f (Complex.normSq z)) =
      ENNReal.ofReal Real.pi * ∫⁻ u in Ioi (0 : ℝ), f u := by
  simp_rw [Complex.normSq_eq_norm_sq]
  rw [lintegral_fun_norm_volume (fun r => f (r ^ 2)) (hf.comp (measurable_id.pow_const 2))]
  rw [Complex.finrank_real_complex, Complex.volume_ball]
  norm_num only [Nat.reduceSub, pow_one, ENNReal.ofReal_one, one_pow, mul_one]
  rw [lintegral_square_substitution f]
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    mul_assoc]
  rw [lintegral_const_mul' _ _ (by norm_num)]
  rw [show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]]
  simp only [mul_left_comm, one_mul]

private lemma lintegral_norm_sq_twoComplex (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : TwoComplex, f (‖z‖ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ 2) *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * f u := by
  rw [lintegral_fun_norm_volume (fun r => f (r ^ 2)) (hf.comp (measurable_id.pow_const 2)),
    twoComplex_real_finrank,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  norm_num only [Nat.reduceSub, ENNReal.ofReal_one, one_pow, one_mul, Nat.factorial]
  rw [lintegral_square_substitution (fun u => ENNReal.ofReal u * f u)]
  have hi : (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (2 * r) * (ENNReal.ofReal (r ^ 2) * f (r ^ 2))) =
      2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * f (r ^ 2) := by
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (le_of_lt hr))]
    have he : 2 * r * r ^ 2 = 2 * r ^ 3 := by ring
    rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    rw [mul_assoc]
  rw [hi, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (sq_nonneg Real.pi)]
  congr 1
  ring

private lemma det_columnRotation {z : TwoComplex} (hz : z ≠ 0) :
    (columnRotation z).det = 1 := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hu : (‖z‖ : ℂ) ^ 2 =
      z 0 * star (z 0) + z 1 * star (z 1) := by
    rw [← Complex.ofReal_pow, twoComplex_norm_sq_eq_normSq, Complex.ofReal_add]
    simp [Complex.mul_conj]
  rw [columnRotation, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    neg_mul, sub_neg_eq_add]
  rw [mul_comm (star (z 1)) (z 1), ← hu]
  field_simp

private lemma norm_sq_rotatedColumn {z : TwoComplex} (hz : z ≠ 0) (t : TwoComplex) :
    ‖rotatedColumn z t‖ ^ 2 = ‖t‖ ^ 2 := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have halg (a b c d : ℂ) :
      Complex.normSq (a*c-star b*d) + Complex.normSq (b*c+star a*d) =
      (Complex.normSq a + Complex.normSq b) * (Complex.normSq c + Complex.normSq d) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im]
    ring
  have hcoord (i : Fin 2) : rotatedColumn z t i =
      (‖z‖ : ℂ)⁻¹ *
        (if i = 0 then z 0*t 0-star (z 1)*t 1 else z 1*t 0+star (z 0)*t 1) := by
    fin_cases i <;>
      simp [rotatedColumn, columnRotation, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_add, mul_assoc]
  rw [twoComplex_norm_sq_eq_normSq, hcoord 0, hcoord 1]
  norm_num only [ite_true, Fin.one_eq_zero_iff, Nat.reduceAdd, OfNat.ofNat_ne_zero, ite_false]
  rw [map_mul, map_mul, ← mul_add, halg, ← twoComplex_norm_sq_eq_normSq,
    ← twoComplex_norm_sq_eq_normSq, Complex.normSq_inv, Complex.normSq_ofReal]
  field_simp

private lemma det_columnMatrix_rotated {z : TwoComplex} (hz : z ≠ 0) (t : TwoComplex) :
    (columnMatrix z (rotatedColumn z t)).det = (‖z‖ : ℂ) * t 1 := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hu : (‖z‖ : ℂ) ^ 2 = z 0 * star (z 0) + z 1 * star (z 1) := by
    rw [← Complex.ofReal_pow, twoComplex_norm_sq_eq_normSq, Complex.ofReal_add]
    simp [Complex.mul_conj]
  simp only [Matrix.det_fin_two, columnMatrix, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp [rotatedColumn, columnRotation, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_two]
  field_simp
  simp only [starRingEnd_apply]
  linear_combination -(t 1) * hu

private lemma rotatedColumn_measurePreserving {z : TwoComplex} (hz : z ≠ 0) :
    MeasurePreserving (rotatedColumn z) := by
  have hd := det_columnRotation hz
  have hm := map_toEuclideanLin_volume (columnRotation z) (hd ▸ one_ne_zero)
  simp only [hd, Complex.normSq_one, inv_one, ENNReal.ofReal_one, one_smul] at hm
  exact ⟨(columnRotation z).toEuclideanLin.toContinuousLinearMap.continuous.measurable, hm⟩

private lemma lintegral_complex_pair_normSq (H : ℝ → ℝ → ℝ≥0∞)
    (hH : Measurable (Function.uncurry H)) :
    (∫⁻ p : ℂ × ℂ, H (Complex.normSq p.1) (Complex.normSq p.2)) =
      ENNReal.ofReal (Real.pi ^ 2) * ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi 0, H p.1 p.2 := by
  have hm : Measurable (fun p : ℂ × ℂ => H (Complex.normSq p.1) (Complex.normSq p.2)) := by
    exact hH.comp (show Measurable (fun p : ℂ × ℂ =>
      (Complex.normSq p.1, Complex.normSq p.2)) from by fun_prop)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_normSq_complex (fun v => H _ v) (hH.comp (measurable_const.prodMk measurable_id))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hg : Measurable (fun u : ℝ => ∫⁻ v in Ioi (0 : ℝ), H u v) := by
    exact hH.lintegral_prod_right
  rw [lintegral_normSq_complex _ hg, ← mul_assoc,
    ← ENNReal.ofReal_mul Real.pi_nonneg, ← sq]
  congr 1
  exact (setLIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (s := Ioi (0 : ℝ)) (t := Ioi (0 : ℝ)) (Function.uncurry H) hH.aemeasurable).symm

private lemma lintegral_column_fiber {z : TwoComplex} (hz : z ≠ 0)
    (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    (∫⁻ w : TwoComplex,
      H (((columnMatrix z w).conjTranspose * columnMatrix z w).trace.re)
        (Complex.normSq (columnMatrix z w).det)) =
      ENNReal.ofReal (Real.pi ^ 2) * ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi 0,
        H (‖z‖ ^ 2 + p.1 + p.2) (‖z‖ ^ 2 * p.2) := by
  let F : TwoComplex → ℝ≥0∞ := fun w =>
    H (((columnMatrix z w).conjTranspose * columnMatrix z w).trace.re)
      (Complex.normSq (columnMatrix z w).det)
  have hF : Measurable F := hH.comp (show Measurable (fun w : TwoComplex =>
    (((columnMatrix z w).conjTranspose * columnMatrix z w).trace.re,
      Complex.normSq (columnMatrix z w).det)) from by
    apply Measurable.prodMk <;> unfold columnMatrix <;> fun_prop)
  rw [← (rotatedColumn_measurePreserving hz).lintegral_comp hF]
  change (∫⁻ t : TwoComplex, F (rotatedColumn z t)) = _
  have he (t : TwoComplex) : F (rotatedColumn z t) =
      H (‖z‖ ^ 2 + Complex.normSq (t 0) + Complex.normSq (t 1))
        (‖z‖ ^ 2 * Complex.normSq (t 1)) := by
    dsimp only [F]
    rw [trace_gram_columnMatrix, norm_sq_rotatedColumn hz,
      det_columnMatrix_rotated hz, map_mul, Complex.normSq_ofReal,
      twoComplex_norm_sq_eq_normSq t, add_assoc, ← sq]
  simp_rw [he]
  let G : ℝ → ℝ → ℝ≥0∞ := fun v w => H (‖z‖ ^ 2 + v + w) (‖z‖ ^ 2 * w)
  have hG : Measurable (Function.uncurry G) := hH.comp
    (show Measurable (fun p : ℝ × ℝ => (‖z‖ ^ 2 + p.1 + p.2, ‖z‖ ^ 2 * p.2)) from by fun_prop)
  have hp : Measurable (fun p : ℂ × ℂ => G (Complex.normSq p.1) (Complex.normSq p.2)) :=
    hG.comp (show Measurable (fun p : ℂ × ℂ =>
      (Complex.normSq p.1, Complex.normSq p.2)) from by fun_prop)
  have h := twoComplex_volume_preserving_pair.lintegral_comp hp
  change (∫⁻ t : TwoComplex, G (Complex.normSq (t 0)) (Complex.normSq (t 1))) = _ at h
  rw [h]
  exact lintegral_complex_pair_normSq G hG
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Metric
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (H : ℝ → ℝ → ℝ≥0∞)
    (hH : Measurable (Function.uncurry H)) :
    (∫⁻ A : ParameterMatrix, H ((A.conjTranspose * A).trace.re) (Complex.normSq A.det)) =
      ENNReal.ofReal (Real.pi ^ 4) *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u *
          ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi 0, H (u + p.1 + p.2) (u * p.2) := by
  have hF : Measurable (fun A : ParameterMatrix =>
      H ((A.conjTranspose * A).trace.re) (Complex.normSq A.det)) :=
    hH.comp (show Measurable (fun A : ParameterMatrix =>
      (((A.conjTranspose * A).trace.re), Complex.normSq A.det)) from by fun_prop)
  rw [← columnMatrix_volume_preserving.lintegral_comp hF, Measure.volume_eq_prod]
  have hcol : Measurable (fun p : TwoComplex × TwoComplex =>
      H (((columnMatrix p.1 p.2).conjTranspose * columnMatrix p.1 p.2).trace.re)
        (Complex.normSq (columnMatrix p.1 p.2).det)) :=
    hF.comp continuous_columnMatrix.measurable
  rw [lintegral_prod _ hcol.aemeasurable]
  let J : ℝ → ℝ≥0∞ := fun u =>
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi 0, H (u + p.1 + p.2) (u * p.2)
  have hJ : Measurable J := by
    have hm : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        H (q.1 + q.2.1 + q.2.2) (q.1 * q.2.2)) :=
      hH.comp (show Measurable (fun q : ℝ × (ℝ × ℝ) =>
        (q.1 + q.2.1 + q.2.2, q.1 * q.2.2)) from by fun_prop)
    exact hm.lintegral_prod_right
  have hz : ∀ᵐ z : TwoComplex, z ≠ 0 := by
    apply ae_iff.mpr
    simp
  calc
    _ = ∫⁻ z : TwoComplex, ENNReal.ofReal (Real.pi ^ 2) * J (‖z‖ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [hz] with z hz
      exact lintegral_column_fiber hz H hH
    _ = ENNReal.ofReal (Real.pi ^ 2) * ∫⁻ z : TwoComplex, J (‖z‖ ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      rw [lintegral_norm_sq_twoComplex J hJ, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg Real.pi), ← pow_add]
