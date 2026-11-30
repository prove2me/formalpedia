-- Prove2me | solution 1 for IncoherentPurity.Adaptive.fisher_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:47:23.882798+00:00
-- url     : https://prove2.me/submissions/d0d3e2de-6034-4c50-a925-395239268556

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_16.hex_72.Thm_IncoherentPurity_Adaptive_transcript_score

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

lemma aux_fbg_k_nonneg {D : ℕ} (a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) :
    0 ≤ dot a (C *ᵥ a) := by
  simpa [dot, dotProduct] using hC.dotProduct_mulVec_nonneg a

lemma aux_fbg_symm {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (u v : Fin D → ℝ) :
    u ⬝ᵥ C *ᵥ v = v ⬝ᵥ C *ᵥ u := by
  have h : Cᵀ = C := by simpa using hC.isHermitian.eq
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h]

lemma aux_fbg_updateCov_eq {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (a : Vec D) :
    updateCov C a = C - vecMulVec (updateB C a) (updateB C a) := by
  ext i j; simp [updateCov, vecMulVec]

lemma aux_fbg_updateCov_psd {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (a : Vec D) (hC : C.PosSemidef) :
    (updateCov C a).PosSemidef := by
  have hk := aux_fbg_k_nonneg a C hC
  set k := dot a (C *ᵥ a) with hkdef
  have hs : 0 < 1 + k := by linarith
  rw [aux_fbg_updateCov_eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · have := (posSemidef_vecMulVec_self_star (updateB C a)).isHermitian
    simp only [star_trivial] at this
    exact hC.isHermitian.sub this
  intro x
  simp only [star_trivial]
  set w := x ⬝ᵥ C *ᵥ a with hw
  have hxb : x ⬝ᵥ updateB C a = w / Real.sqrt (1 + k) := by
    simp [updateB, hkdef, dotProduct_smul, hw, div_eq_inv_mul]
  have hq : x ⬝ᵥ (C - vecMulVec (updateB C a) (updateB C a)) *ᵥ x
      = x ⬝ᵥ C *ᵥ x - (x ⬝ᵥ updateB C a) ^ 2 := by
    rw [sub_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op,
      dotProduct_comm (updateB C a) x]
    ring
  rw [hq, hxb, div_pow, Real.sq_sqrt hs.le]
  have h0 := hC.dotProduct_mulVec_nonneg (x + (-(w / (1 + k))) • a)
  simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul] at h0
  rw [aux_fbg_symm C hC a x, ← hw] at h0
  have hk' : a ⬝ᵥ C *ᵥ a = k := rfl
  rw [hk'] at h0
  have hxx := hC.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hxx
  set q := x ⬝ᵥ C *ᵥ x
  rw [sub_nonneg, div_le_iff₀ hs]
  field_simp at h0
  nlinarith [sq_nonneg w, sq_nonneg (w * k)]

open Complex in
lemma aux_fbg_quad (k : ℝ) (hk : 0 ≤ k) (c d : ℂ) :
    ∫ s, cexp (-((k : ℂ) / 2) * (s : ℂ) ^ 2 + c * s + d) ∂gaussianReal 0 1
      = ((Real.sqrt (1 + k))⁻¹ : ℂ) * cexp (d + c ^ 2 / (2 * (1 + k))) := by
  have hs : 0 < 1 + k := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ s : ℝ, gaussianPDFReal 0 1 s • cexp (-((k : ℂ) / 2) * (s : ℂ) ^ 2 + c * s + d)
      = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * cexp (-((1 + k : ℂ) / 2) * (s : ℂ) ^ 2 + c * s + d) := by
    intro s
    rw [gaussianPDFReal, Complex.real_smul]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [mul_one]
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_cexp_quadratic (by simp; linarith)]
  have h2 : ((Real.pi : ℂ) / -(-((1 + k : ℂ) / 2))) ^ (1 / 2 : ℂ)
      = ((Real.sqrt (2 * Real.pi / (1 + k)) : ℝ) : ℂ) := by
    rw [neg_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    field_simp
  rw [h2, Real.sqrt_div' _ hs.le, ← mul_assoc]
  congr 1
  · have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    push_cast
    field_simp
  · congr 1
    field_simp
    ring

lemma aux_fbg_inner {D : ℕ} (x u : EuclideanSpace ℝ (Fin D)) : inner ℝ x u = u.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp

open Complex in
lemma aux_fbg_lhs {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (y : ℝ)
    (t : EuclideanSpace ℝ (Fin D)) :
    charFun ((multivariateGaussian (WithLp.toLp 2 m) C).withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))) t
    = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ s, cexp (-(((a ⬝ᵥ C *ᵥ a : ℝ) : ℂ) / 2) * (s : ℂ) ^ 2
        + ((((y - a ⬝ᵥ m : ℝ) : ℂ) * I + ((a ⬝ᵥ C *ᵥ t.ofLp : ℝ) : ℂ))) * s
        + ((((m ⬝ᵥ t.ofLp : ℝ) : ℂ) * I - ((t.ofLp ⬝ᵥ C *ᵥ t.ofLp : ℝ) : ℂ) / 2)))
        ∂gaussianReal 0 1 := by
  set G := multivariateGaussian (WithLp.toLp 2 m) C
  have hfm : Measurable (fun x : EuclideanSpace ℝ (Fin D) => gaussianPDFReal (dot a x.ofLp) 1 y) := by
    unfold gaussianPDFReal dot; fun_prop
  rw [charFun_apply]
  change ∫ x, _ ∂G.withDensity (fun x => ((Real.toNNReal (gaussianPDFReal (dot a x.ofLp) 1 y)) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  -- Fourier representation of the likelihood
  have hrep : ∀ x : EuclideanSpace ℝ (Fin D),
      (Real.toNNReal (gaussianPDFReal (dot a x.ofLp) 1 y)) • cexp (((inner ℝ x t : ℝ) : ℂ) * I)
      = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ s, cexp ((((y - dot a x.ofLp) * s + inner ℝ x t : ℝ) : ℂ) * I) ∂gaussianReal 0 1 := by
    intro x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), Complex.real_smul]
    have h1 := charFun_gaussianReal (μ := 0) (v := 1) (y - dot a x.ofLp)
    rw [charFun_apply_real] at h1
    have h2 : ∫ s, cexp ((((y - dot a x.ofLp) * s + inner ℝ x t : ℝ) : ℂ) * I) ∂gaussianReal 0 1
        = (∫ s, cexp (((y - dot a x.ofLp : ℝ) : ℂ) * s * I) ∂gaussianReal 0 1)
          * cexp (((inner ℝ x t : ℝ) : ℂ) * I) := by
      rw [← integral_mul_const]
      congr 1; funext s
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2, h1, gaussianPDFReal]
    push_cast
    simp only [mul_zero, zero_mul, mul_one]
    rw [← mul_assoc]
    congr 2
    · congr 1; ring
  simp_rw [hrep]
  rw [integral_const_mul]
  congr 1
  rw [integral_integral_swap]
  · congr 1; funext s
    have h3 : ∀ x : EuclideanSpace ℝ (Fin D),
        cexp ((((y - dot a x.ofLp) * s + inner ℝ x t : ℝ) : ℂ) * I)
        = cexp (((y * s : ℝ) : ℂ) * I) *
          cexp (((inner ℝ x (t - s • WithLp.toLp 2 a) : ℝ) : ℂ) * I) := by
      intro x
      rw [← Complex.exp_add]; congr 1
      rw [aux_fbg_inner, aux_fbg_inner]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have : dot a x.ofLp = a ⬝ᵥ x.ofLp := rfl
      rw [this]; push_cast; ring
    simp_rw [h3]
    rw [integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hC, ← Complex.exp_add]
    congr 1
    rw [aux_fbg_inner]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_sub, dotProduct_smul, mulVec_sub, mulVec_smul]
    rw [aux_fbg_symm C hC t.ofLp a, dotProduct_comm m t.ofLp, dotProduct_comm m a]
    push_cast; ring
  · apply Integrable.of_bound (C := 1)
    · apply Continuous.aestronglyMeasurable
      unfold dot; fun_prop
    · refine ae_of_all _ (fun p => ?_)
      exact (Complex.norm_exp_ofReal_mul_I _).le

open Complex in
lemma aux_fbg_alg (k e β tm Q : ℝ) (hk : 0 ≤ k) :
    ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * (((Real.sqrt (1 + k)) : ℂ)⁻¹ *
      cexp ((tm : ℂ) * I - (Q : ℂ) / 2 + ((e : ℂ) * I + (β : ℂ)) ^ 2 / (2 * (1 + (k : ℂ)))))
    = ((Real.sqrt (2 * Real.pi * (1 + k)))⁻¹ * Real.exp (-e ^ 2 / (2 * (1 + k)))) •
      cexp (((tm + e / Real.sqrt (1 + k) * (1 / Real.sqrt (1 + k) * β) : ℝ) : ℂ) * I -
        ((Q - 1 / Real.sqrt (1 + k) * β * (1 / Real.sqrt (1 + k) * β) : ℝ) : ℂ) / 2) := by
  have hs : 0 < 1 + k := by linarith
  have hr : 0 < Real.sqrt (1 + k) := Real.sqrt_pos.mpr hs
  have hr2 : ((Real.sqrt (1 + k) : ℝ) : ℂ) ^ 2 = 1 + (k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]; push_cast; ring
  have hr0 : ((Real.sqrt (1 + k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Real.sqrt_mul' _ hs.le, Complex.real_smul]
  push_cast
  rw [← hr2, mul_assoc, ← Complex.exp_add, mul_inv, mul_assoc]
  congr 2
  congr 1
  linear_combination ((e : ℂ) ^ 2 / (2 * ((Real.sqrt (1 + k) : ℝ) : ℂ) ^ 2)) * I_sq

open Complex in
lemma aux_fbg_core {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (y : ℝ) :
    (multivariateGaussian (WithLp.toLp 2 m) C).withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))
    = ENNReal.ofReal (gaussianPDFReal (dot a m) (Real.toNNReal (1 + dot a (C *ᵥ a))) y) •
      multivariateGaussian (WithLp.toLp 2 (updateMean m C a y)) (updateCov C a) := by
  have hk := aux_fbg_k_nonneg a C hC
  have hs : 0 < 1 + dot a (C *ᵥ a) := by linarith
  set G := multivariateGaussian (WithLp.toLp 2 m) C
  have hfm : Measurable (fun x : EuclideanSpace ℝ (Fin D) => gaussianPDFReal (dot a x.ofLp) 1 y) := by
    unfold gaussianPDFReal dot; fun_prop
  have : IsFiniteMeasure (G.withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))) := by
    refine isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hfm.aestronglyMeasurable
      (Real.sqrt (2 * Real.pi * 1))⁻¹ (ae_of_all _ (fun x => ?_))).2
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  have : IsFiniteMeasure (ENNReal.ofReal (gaussianPDFReal (dot a m) (Real.toNNReal (1 + dot a (C *ᵥ a))) y) •
      multivariateGaussian (WithLp.toLp 2 (updateMean m C a y)) (updateCov C a)) := by
    constructor
    simp [ENNReal.ofReal_lt_top]
  apply Measure.ext_of_charFun
  funext t
  rw [aux_fbg_lhs m a C hC y t, aux_fbg_quad (a ⬝ᵥ C *ᵥ a) hk, charFun_apply, integral_smul_measure,
    ← charFun_apply, charFun_multivariateGaussian (aux_fbg_updateCov_psd C a hC),
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), aux_fbg_inner, WithLp.ofLp_toLp,
    aux_fbg_updateCov_eq]
  have hdot : ∀ u v : Vec D, dot u v = u ⬝ᵥ v := fun _ _ => rfl
  simp only [updateMean, innovation, updateB, gaussianPDFReal, hdot, add_dotProduct, smul_dotProduct,
    sub_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  rw [dotProduct_comm (C *ᵥ a) t.ofLp, aux_fbg_symm C hC t.ofLp a, Real.coe_toNNReal (1 + a ⬝ᵥ C *ᵥ a) hs.le]
  exact aux_fbg_alg _ _ _ _ _ hk

lemma aux_fbg_part2 {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (y : ℝ) :
    bayesPosterior m C a y = gaussianVector (updateMean m C a y) (updateCov C a) := by
  have hk := aux_fbg_k_nonneg a C hC
  have hs : 0 < 1 + dot a (C *ᵥ a) := by linarith
  unfold bayesPosterior gaussianVector
  set G := multivariateGaussian (WithLp.toLp 2 m) C
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i) := by fun_prop
  have hf : Measurable (fun θ : Vec D => ENNReal.ofReal (gaussianPDFReal (dot a θ) 1 y)) := by
    unfold gaussianPDFReal dot; fun_prop
  have hmap : (G.map (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i)).withDensity
      (fun θ : Vec D => ENNReal.ofReal (gaussianPDFReal (dot a θ) 1 y))
      = (G.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))).map
        (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i) := by
    ext s hs'
    rw [withDensity_apply _ hs', Measure.map_apply hg hs', withDensity_apply _ (hg hs'),
      setLIntegral_map hs' hf hg]
  rw [hmap, aux_fbg_core m a C hC y, Measure.map_smul, smul_smul]
  have hp : 0 < gaussianPDFReal (dot a m) (Real.toNNReal (1 + dot a (C *ᵥ a))) y :=
    gaussianPDFReal_pos _ _ _ (by simpa using hs)
  rw [one_div, ENNReal.inv_mul_cancel (by simpa using hp) ENNReal.ofReal_ne_top, one_smul]

lemma aux_fbg_part1 {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) :
    (responseLaw m C a).map (innovation m C a) = gaussianReal 0 1 := by
  have hk := aux_fbg_k_nonneg a C hC
  have hs : 0 < 1 + dot a (C *ᵥ a) := by linarith
  have h1 : innovation m C a = (fun y => y / Real.sqrt (1 + dot a (C *ᵥ a))) ∘ (fun y => y - dot a m) := by
    funext y; rfl
  rw [responseLaw, h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_div_const, sub_self, zero_div]
  congr 1
  ext
  simp [Real.sq_sqrt hs.le, Real.coe_toNNReal _ hs.le, hs.ne']

lemma aux_fbg_part3 {D : ℕ} (C : Matrix (Fin D) (Fin D) ℝ) (a : Vec D) :
    (C - updateCov C a).PosSemidef := by
  have : C - updateCov C a = vecMulVec (updateB C a) (star (updateB C a)) := by
    ext i j; simp [updateCov, vecMulVec]
  rw [this]; exact posSemidef_vecMulVec_self_star _


lemma aux_fbg_wd {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (y : ℝ) :
    (gaussianVector m C).withDensity (fun θ => ENNReal.ofReal (gaussianPDFReal (dot a θ) 1 y))
    = ENNReal.ofReal (gaussianPDFReal (dot a m) (Real.toNNReal (1 + dot a (C *ᵥ a))) y) •
      gaussianVector (updateMean m C a y) (updateCov C a) := by
  unfold gaussianVector
  set G := multivariateGaussian (WithLp.toLp 2 m) C
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i) := by fun_prop
  have hf : Measurable (fun θ : Vec D => ENNReal.ofReal (gaussianPDFReal (dot a θ) 1 y)) := by
    unfold gaussianPDFReal dot; fun_prop
  have hmap : (G.map (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i)).withDensity
      (fun θ : Vec D => ENNReal.ofReal (gaussianPDFReal (dot a θ) 1 y))
      = (G.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal (dot a x.ofLp) 1 y))).map
        (fun x : EuclideanSpace ℝ (Fin D) => fun i => x i) := by
    ext s hs'
    rw [withDensity_apply _ hs', Measure.map_apply hg hs', withDensity_apply _ (hg hs'),
      setLIntegral_map hs' hf hg]
  rw [hmap, aux_fbg_core m a C hC y, Measure.map_smul]

instance aux_fbg_prob {D : ℕ} (m : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) :
    IsProbabilityMeasure (gaussianVector m C) := by
  unfold gaussianVector
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma aux_fbg_mp {D : ℕ} (m : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (i : Fin D) :
    (gaussianVector m C).map (fun θ => θ i) = gaussianReal (m i) (C i i).toNNReal := by
  unfold gaussianVector
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 m) hC (i := i)).map_eq

lemma aux_fbg_mean {D : ℕ} (m : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (i : Fin D) :
    ∫ θ, θ i ∂gaussianVector m C = m i := by
  have h := integral_map (μ := gaussianVector m C) (φ := fun θ : Vec D => θ i)
    (measurable_pi_apply i).aemeasurable (f := fun x : ℝ => x) (by fun_prop)
  rw [aux_fbg_mp m C hC i, integral_id_gaussianReal] at h
  exact h.symm

lemma aux_fbg_cov {D : ℕ} (m : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (i j : Fin D) :
    ∫ θ, (θ i - m i) * (θ j - m j) ∂gaussianVector m C = C i j := by
  have h := covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 m) hC i j
  rw [covariance] at h
  unfold gaussianVector
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hm : ∀ k, ∫ x, x k ∂multivariateGaussian (WithLp.toLp 2 m) C = m k := by
    intro k
    rw [← aux_fbg_mean m C hC k, gaussianVector,
      integral_map (φ := fun x : EuclideanSpace ℝ (Fin D) => fun i => x i) (by fun_prop)
        (measurable_pi_apply k).aestronglyMeasurable]
  simp only [hm] at h
  exact h

lemma aux_fbg_prior {D : ℕ} (v : ℝ) (hv : 0 ≤ v) :
    gaussianPrior D v = gaussianVector 0 (v • (1 : Matrix (Fin D) (Fin D) ℝ)) := by
  have hpsd : (v • (1 : Matrix (Fin D) (Fin D) ℝ)).PosSemidef := PosSemidef.one.smul hv
  have key : (Measure.pi (fun _ : Fin D => gaussianReal 0 (Real.toNNReal v))).map (WithLp.toLp 2)
      = multivariateGaussian (WithLp.toLp 2 (0 : Vec D)) (v • 1) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_pi, charFun_multivariateGaussian hpsd]
    simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
    congr 1
    simp [Real.coe_toNNReal _ hv, dotProduct, Finset.sum_div, mulVec, Matrix.one_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  unfold gaussianPrior gaussianVector
  rw [← key, Measure.map_map (by fun_prop) (by fun_prop)]
  have : ((fun x : EuclideanSpace ℝ (Fin D) => fun i => x i) ∘ WithLp.toLp 2) = id := rfl
  rw [this, Measure.map_id]

/-! ## Transcripts and the Gaussian filter -/

lemma aux_fb_rp_snoc {n : ℕ} (y : Fin n → ℝ) (t : ℝ) (i : ℕ) (hi : i ≤ n) :
    responsePrefix (Fin.snoc y t : Fin (n+1) → ℝ) i = responsePrefix y i := by
  funext k
  unfold responsePrefix
  by_cases hk : k < i
  · have hkn : k < n := lt_of_lt_of_le hk hi
    simp [hk, hkn, Nat.lt_succ_of_lt hkn, Fin.snoc]
  · simp [hk]

/-- The Gaussian filter: posterior mean and covariance after the observed responses. -/
def aux_fbFilt {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω) (s : ℝ) :
    (n : ℕ) → P.Seed → (Fin n → ℝ) → Vec D × Matrix (Fin D) (Fin D) ℝ
  | 0, _, _ => (0, (s^2) • 1)
  | n+1, ω, y =>
    (updateMean (aux_fbFilt P s n ω (Fin.init y)).1 (aux_fbFilt P s n ω (Fin.init y)).2
        (P.query n (ω, responsePrefix y n)) (y (Fin.last n)),
      updateCov (aux_fbFilt P s n ω (Fin.init y)).2 (P.query n (ω, responsePrefix y n)))

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω)

lemma aux_fb_filt_snoc (s : ℝ) (n : ℕ) (ω : P.Seed) (y : Fin n → ℝ) (t : ℝ) :
    aux_fbFilt P s (n+1) ω (Fin.snoc y t) =
      (updateMean (aux_fbFilt P s n ω y).1 (aux_fbFilt P s n ω y).2 (P.query n (ω, responsePrefix y n)) t,
        updateCov (aux_fbFilt P s n ω y).2 (P.query n (ω, responsePrefix y n))) := by
  simp [aux_fbFilt, Fin.init_snoc, Fin.snoc_last, aux_fb_rp_snoc y t n le_rfl]

lemma aux_fb_cd_snoc (n : ℕ) (θ : Vec D) (ω : P.Seed) (y : Fin n → ℝ) (t : ℝ) :
    conditionalDensity P (n+1) θ (ω, Fin.snoc y t) =
      conditionalDensity P n θ (ω, y) * gaussianPDFReal (dot (P.query n (ω, responsePrefix y n)) θ) 1 t := by
  unfold conditionalDensity
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Fin.val_castSucc, Fin.snoc_castSucc]
    rw [aux_fb_rp_snoc y t i i.2.le]
  · simp [Fin.snoc_last, aux_fb_rp_snoc y t n le_rfl]

lemma aux_fb_pdf_le_one (μ x : ℝ) : gaussianPDFReal μ 1 x ≤ 1 := by
  rw [gaussianPDFReal]
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    rw [Real.one_le_sqrt]; simp; nlinarith [Real.pi_gt_three]
  refine mul_le_one₀ (inv_le_one_of_one_le₀ h1) (Real.exp_pos _).le ?_
  rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity

lemma aux_fb_cd_nonneg (n : ℕ) (θ : Vec D) (h : P.Seed × (Fin n → ℝ)) :
    0 ≤ conditionalDensity P n θ h :=
  Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)

lemma aux_fb_cd_le_one (n : ℕ) (θ : Vec D) (h : P.Seed × (Fin n → ℝ)) :
    conditionalDensity P n θ h ≤ 1 :=
  Finset.prod_le_one (fun _ _ => gaussianPDFReal_nonneg _ _ _) (fun _ _ => aux_fb_pdf_le_one _ _)

lemma aux_fb_cd_meas (n : ℕ) (h : P.Seed × (Fin n → ℝ)) :
    Measurable (fun θ => conditionalDensity P n θ h) := by
  unfold conditionalDensity gaussianPDFReal dot; fun_prop

end

instance aux_fb_prior_prob {D : ℕ} (v : ℝ) : IsProbabilityMeasure (gaussianPrior D v) := by
  unfold gaussianPrior; infer_instance

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω)

lemma aux_fb_cd_int (n : ℕ) (v : ℝ) (h : P.Seed × (Fin n → ℝ)) :
    Integrable (fun θ => conditionalDensity P n θ h) (gaussianPrior D v) :=
  Integrable.of_bound (aux_fb_cd_meas P n h).aestronglyMeasurable 1
    (ae_of_all _ (fun θ => by
      rw [Real.norm_of_nonneg (aux_fb_cd_nonneg P n θ h)]; exact aux_fb_cd_le_one P n θ h))

lemma aux_fb_qd_ofReal (n : ℕ) (v : ℝ) (h : P.Seed × (Fin n → ℝ)) :
    ENNReal.ofReal (queryDensity P n v h) =
      (gaussianPrior D v).withDensity (fun θ => ENNReal.ofReal (conditionalDensity P n θ h)) Set.univ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, queryDensity,
    ofReal_integral_eq_lintegral_ofReal (aux_fb_cd_int P n v h)
      (ae_of_all _ (fun θ => aux_fb_cd_nonneg P n θ h))]

lemma aux_fb_step (s : ℝ) (n : ℕ) (ω : P.Seed) (y : Fin n → ℝ) (t : ℝ)
    (H : (gaussianPrior D (s^2)).withDensity (fun θ => ENNReal.ofReal (conditionalDensity P n θ (ω, y)))
      = ENNReal.ofReal (queryDensity P n (s^2) (ω, y)) •
        gaussianVector (aux_fbFilt P s n ω y).1 (aux_fbFilt P s n ω y).2)
    (hC : (aux_fbFilt P s n ω y).2.PosSemidef) :
    (gaussianPrior D (s^2)).withDensity
        (fun θ => ENNReal.ofReal (conditionalDensity P (n+1) θ (ω, Fin.snoc y t)))
      = (ENNReal.ofReal (queryDensity P n (s^2) (ω, y)) *
          ENNReal.ofReal (gaussianPDFReal (dot (P.query n (ω, responsePrefix y n)) (aux_fbFilt P s n ω y).1)
            (Real.toNNReal (1 + dot (P.query n (ω, responsePrefix y n))
              ((aux_fbFilt P s n ω y).2 *ᵥ P.query n (ω, responsePrefix y n)))) t)) •
        gaussianVector (aux_fbFilt P s (n+1) ω (Fin.snoc y t)).1
          (aux_fbFilt P s (n+1) ω (Fin.snoc y t)).2 := by
  have e1 : (fun θ => ENNReal.ofReal (conditionalDensity P (n+1) θ (ω, Fin.snoc y t)))
      = (fun θ => ENNReal.ofReal (conditionalDensity P n θ (ω, y))) *
        (fun θ => ENNReal.ofReal (gaussianPDFReal (dot (P.query n (ω, responsePrefix y n)) θ) 1 t)) := by
    funext θ
    rw [aux_fb_cd_snoc, Pi.mul_apply, ENNReal.ofReal_mul (aux_fb_cd_nonneg P n θ (ω, y))]
  rw [e1, withDensity_mul _ (aux_fb_cd_meas P n (ω, y)).ennreal_ofReal
    (by unfold gaussianPDFReal dot; fun_prop), H, withDensity_smul_measure, aux_fbg_wd _ _ _ hC,
    smul_smul, aux_fb_filt_snoc]

lemma aux_fb_post (s : ℝ) : ∀ (n : ℕ) (ω : P.Seed) (y : Fin n → ℝ),
    (gaussianPrior D (s^2)).withDensity (fun θ => ENNReal.ofReal (conditionalDensity P n θ (ω, y)))
      = ENNReal.ofReal (queryDensity P n (s^2) (ω, y)) •
        gaussianVector (aux_fbFilt P s n ω y).1 (aux_fbFilt P s n ω y).2 ∧
    0 < queryDensity P n (s^2) (ω, y) ∧
    (aux_fbFilt P s n ω y).2.PosSemidef ∧
    ∀ x : Vec D, x ⬝ᵥ (aux_fbFilt P s n ω y).2 *ᵥ x ≤ s^2 * (x ⬝ᵥ x) := by
  intro n
  induction n with
  | zero =>
    intro ω y
    have hcd : ∀ θ, conditionalDensity P 0 θ (ω, y) = 1 := fun θ => by simp [conditionalDensity]
    have hqd : queryDensity P 0 (s^2) (ω, y) = 1 := by simp [queryDensity, hcd]
    simp only [hcd, hqd, ENNReal.ofReal_one, one_smul, aux_fbFilt]
    refine ⟨?_, one_pos, PosSemidef.one.smul (sq_nonneg s), fun x => ?_⟩
    · rw [show (fun _ : Vec D => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
        aux_fbg_prior _ (sq_nonneg s)]
    · simp [smul_mulVec, dotProduct_smul]
  | succ n ih =>
    intro ω y'
    obtain ⟨y, t, rfl⟩ : ∃ y t, y' = Fin.snoc y t := ⟨Fin.init y', y' (Fin.last n), (Fin.snoc_init_self y').symm⟩
    obtain ⟨H, hq, hC, hle⟩ := ih ω y
    have hstep := aux_fb_step P s n ω y t H hC
    set p := gaussianPDFReal (dot (P.query n (ω, responsePrefix y n)) (aux_fbFilt P s n ω y).1)
            (Real.toNNReal (1 + dot (P.query n (ω, responsePrefix y n))
              ((aux_fbFilt P s n ω y).2 *ᵥ P.query n (ω, responsePrefix y n)))) t with hp
    have hk := aux_fbg_k_nonneg (P.query n (ω, responsePrefix y n)) _ hC
    have hppos : 0 < p := gaussianPDFReal_pos _ _ _ (by
      simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; linarith)
    have hq' : queryDensity P (n+1) (s^2) (ω, Fin.snoc y t) = queryDensity P n (s^2) (ω, y) * p := by
      have := aux_fb_qd_ofReal P (n+1) (s^2) (ω, Fin.snoc y t)
      rw [hstep, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
        ← ENNReal.ofReal_mul hq.le] at this
      exact (ENNReal.ofReal_eq_ofReal_iff (by
        exact (integral_nonneg (fun θ => aux_fb_cd_nonneg P _ θ _))) (by positivity)).1 this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep, hq', ENNReal.ofReal_mul hq.le]
    · rw [hq']; positivity
    · rw [aux_fb_filt_snoc]; exact aux_fbg_updateCov_psd _ _ hC
    · intro x
      rw [aux_fb_filt_snoc]
      simp only
      rw [aux_fbg_updateCov_eq, sub_mulVec, dotProduct_sub, vecMulVec_mulVec, dotProduct_smul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      have := hle x
      rw [dotProduct_comm (updateB _ _) x]
      nlinarith [mul_self_nonneg (x ⬝ᵥ updateB (aux_fbFilt P s n ω y).2 (P.query n (ω, responsePrefix y n)))]

end

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω)

lemma aux_fb_rec (s : ℝ) (n : ℕ) (ω : P.Seed) (y : Fin n → ℝ) (t : ℝ) :
    queryDensity P (n+1) (s^2) (ω, Fin.snoc y t) = queryDensity P n (s^2) (ω, y) *
      gaussianPDFReal (dot (P.query n (ω, responsePrefix y n)) (aux_fbFilt P s n ω y).1)
            (Real.toNNReal (1 + dot (P.query n (ω, responsePrefix y n))
              ((aux_fbFilt P s n ω y).2 *ᵥ P.query n (ω, responsePrefix y n)))) t := by
  obtain ⟨H, hq, hC, -⟩ := aux_fb_post P s n ω y
  have hstep := aux_fb_step P s n ω y t H hC
  have := aux_fb_qd_ofReal P (n+1) (s^2) (ω, Fin.snoc y t)
  rw [hstep, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_mul hq.le] at this
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun θ => aux_fb_cd_nonneg P _ θ _))
    (mul_nonneg hq.le (gaussianPDFReal_nonneg _ _ _))).1 this

lemma aux_fb_int_cd (s : ℝ) (n : ℕ) (ω : P.Seed) (y : Fin n → ℝ) (f : Vec D → ℝ) :
    ∫ θ, f θ * conditionalDensity P n θ (ω, y) ∂gaussianPrior D (s^2) =
      queryDensity P n (s^2) (ω, y) * ∫ θ, f θ ∂gaussianVector (aux_fbFilt P s n ω y).1 (aux_fbFilt P s n ω y).2 := by
  obtain ⟨H, hq, -, -⟩ := aux_fb_post P s n ω y
  have := congrArg (fun μ => ∫ θ, f θ ∂μ) H
  change ∫ θ, f θ ∂(gaussianPrior D (s^2)).withDensity
    (fun θ => ((Real.toNNReal (conditionalDensity P n θ (ω, y)) : NNReal) : ℝ≥0∞)) = _ at this
  rw [integral_withDensity_eq_integral_smul (aux_fb_cd_meas P n (ω, y)).real_toNNReal,
    integral_smul_measure, ENNReal.toReal_ofReal hq.le, smul_eq_mul] at this
  rw [← this]
  congr 1; funext θ
  rw [NNReal.smul_def, Real.coe_toNNReal _ (aux_fb_cd_nonneg P n θ _), smul_eq_mul, mul_comm]

lemma aux_fb_pmean (s : ℝ) (n : ℕ) (ω : P.Seed) (y : Fin n → ℝ) :
    posteriorMean P n s (ω, y) = (aux_fbFilt P s n ω y).1 := by
  obtain ⟨-, hq, hC, -⟩ := aux_fb_post P s n ω y
  funext i
  unfold posteriorMean
  rw [aux_fb_int_cd P s n ω y (fun θ => θ i), aux_fbg_mean _ _ hC]
  field_simp

lemma aux_fb_pcov (s : ℝ) (n : ℕ) (ω : P.Seed) (y : Fin n → ℝ) :
    posteriorCov P n s (ω, y) = (aux_fbFilt P s n ω y).2 := by
  obtain ⟨-, hq, hC, -⟩ := aux_fb_post P s n ω y
  funext i j
  unfold posteriorCov
  rw [aux_fb_pmean, aux_fb_int_cd P s n ω y (fun θ => (θ i - (aux_fbFilt P s n ω y).1 i) *
    (θ j - (aux_fbFilt P s n ω y).1 j)), aux_fbg_cov _ _ hC]
  field_simp

end

/-! ## Measurability -/
section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω)

lemma aux_fb_rp_meas (n j : ℕ) : Measurable (fun y : Fin n → ℝ => responsePrefix y j) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  unfold responsePrefix
  by_cases h : i < n
  · by_cases h' : i < j
    · simp only [h, h', dite_true, if_true]; exact measurable_pi_apply _
    · simp only [h, h', dite_true, if_false]; exact measurable_const
  · simp only [h, dite_false]; exact measurable_const

lemma aux_fb_query_meas (n j : ℕ) (i : Fin D) :
    Measurable (fun h : P.Seed × (Fin n → ℝ) => P.query j (h.1, responsePrefix h.2 j) i) :=
  (P.measurable_query j i).comp (measurable_fst.prodMk ((aux_fb_rp_meas n j).comp measurable_snd))

lemma aux_fb_cd_joint (n : ℕ) :
    Measurable (fun p : (P.Seed × (Fin n → ℝ)) × Vec D => conditionalDensity P n p.2 p.1) := by
  unfold conditionalDensity
  refine Finset.measurable_prod _ (fun j _ => ?_)
  have hq : Measurable (fun p : (P.Seed × (Fin n → ℝ)) × Vec D =>
      dot (P.query j (p.1.1, responsePrefix p.1.2 j)) p.2) := by
    unfold dot
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact ((aux_fb_query_meas P n j i).comp measurable_fst).mul (measurable_pi_apply i |>.comp measurable_snd)
  have hy : Measurable (fun p : (P.Seed × (Fin n → ℝ)) × Vec D => p.1.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  unfold gaussianPDFReal
  fun_prop

lemma aux_fb_qd_meas (n : ℕ) (v : ℝ) :
    Measurable (fun h : P.Seed × (Fin n → ℝ) => queryDensity P n v h) := by
  unfold queryDensity
  exact ((aux_fb_cd_joint P n).stronglyMeasurable.integral_prod_right' (ν := gaussianPrior D v)).measurable

lemma aux_fb_pmean_meas (n : ℕ) (s : ℝ) (i : Fin D) :
    Measurable (fun h : P.Seed × (Fin n → ℝ) => posteriorMean P n s h i) := by
  unfold posteriorMean
  refine Measurable.div ?_ (aux_fb_qd_meas P n _)
  have : Measurable (fun p : (P.Seed × (Fin n → ℝ)) × Vec D => p.2 i * conditionalDensity P n p.2 p.1) :=
    ((measurable_pi_apply i).comp measurable_snd).mul (aux_fb_cd_joint P n)
  exact (this.stronglyMeasurable.integral_prod_right' (ν := gaussianPrior D (s^2))).measurable

lemma aux_fb_pcov_meas (n : ℕ) (s : ℝ) (i j : Fin D) :
    Measurable (fun h : P.Seed × (Fin n → ℝ) => posteriorCov P n s h i j) := by
  unfold posteriorCov
  refine Measurable.div ?_ (aux_fb_qd_meas P n _)
  have : Measurable (fun p : (P.Seed × (Fin n → ℝ)) × Vec D =>
      (p.2 i - posteriorMean P n s p.1 i) * (p.2 j - posteriorMean P n s p.1 j) *
        conditionalDensity P n p.2 p.1) :=
    ((((measurable_pi_apply i).comp measurable_snd).sub ((aux_fb_pmean_meas P n s i).comp measurable_fst)).mul
      (((measurable_pi_apply j).comp measurable_snd).sub ((aux_fb_pmean_meas P n s j).comp measurable_fst))).mul
      (aux_fb_cd_joint P n)
  exact (this.stronglyMeasurable.integral_prod_right' (ν := gaussianPrior D (s^2))).measurable

lemma aux_fb_snoc_meas (n : ℕ) :
    Measurable (fun p : (P.Seed × (Fin n → ℝ)) × ℝ =>
      ((p.1.1, Fin.snoc p.1.2 p.2) : P.Seed × (Fin (n+1) → ℝ))) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_lambda _ (fun i => ?_))
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)

end

/-! ## The tower identity -/

lemma aux_fb_vol_snoc (n : ℕ) (F : (Fin (n+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F y = ∫⁻ y' : Fin n → ℝ, ∫⁻ t : ℝ, F (Fin.snoc y' t) := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ))
    (Fin.last n)).symm
  have hsnoc : Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.snoc p.2 p.1 : Fin (n+1) → ℝ)) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Fin.snoc_last]; exact measurable_fst
    · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply k).comp measurable_snd
  have he : ∀ p : ℝ × (Fin n → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm p = Fin.snoc p.2 p.1 := by
    intro p
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; exact Fin.insertNth_last' p.1 p.2
  have h1 := mp.lintegral_comp hF
  simp only [he] at h1
  change ∫⁻ y, F y ∂(Measure.pi fun _ => volume) = _
  rw [← h1, lintegral_prod (fun a : ℝ × (Fin n → ℝ) => F (Fin.snoc a.2 a.1)) (hF.comp hsnoc).aemeasurable]
  exact lintegral_lintegral_swap (hF.comp hsnoc).aemeasurable

section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω)

lemma aux_fb_tower (s : ℝ) (n : ℕ) (g : P.Seed × (Fin (n+1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂queryLaw P (n+1) (s^2) =
      ∫⁻ h, ∫⁻ t, g (h.1, Fin.snoc h.2 t) ∂responseLaw (aux_fbFilt P s n h.1 h.2).1
        (aux_fbFilt P s n h.1 h.2).2 (P.query n (h.1, responsePrefix h.2 n)) ∂queryLaw P n (s^2) := by
  have := P.seed_probability
  have hq1 := aux_fb_qd_meas P (n+1) (s^2)
  set Φ : P.Seed × (Fin n → ℝ) → ℝ≥0∞ := fun x => ∫⁻ t, ENNReal.ofReal
      (queryDensity P (n+1) (s^2) (x.1, Fin.snoc x.2 t)) * g (x.1, Fin.snoc x.2 t) with hΦ
  have hΦm : Measurable Φ := by
    refine Measurable.lintegral_prod_right' (f := fun p : (P.Seed × (Fin n → ℝ)) × ℝ =>
      ENNReal.ofReal (queryDensity P (n+1) (s^2) (p.1.1, Fin.snoc p.1.2 p.2)) * g (p.1.1, Fin.snoc p.1.2 p.2)) ?_
    exact (hq1.ennreal_ofReal.comp (aux_fb_snoc_meas P n)).mul (hg.comp (aux_fb_snoc_meas P n))
  have hΦeq : ∀ x : P.Seed × (Fin n → ℝ), Φ x = ENNReal.ofReal (queryDensity P n (s^2) x) *
      ∫⁻ t, g (x.1, Fin.snoc x.2 t) ∂responseLaw (aux_fbFilt P s n x.1 x.2).1
        (aux_fbFilt P s n x.1 x.2).2 (P.query n (x.1, responsePrefix x.2 n)) := by
    rintro ⟨ω, y⟩
    obtain ⟨-, hq, hC, -⟩ := aux_fb_post P s n ω y
    have hk := aux_fbg_k_nonneg (P.query n (ω, responsePrefix y n)) _ hC
    have hv : Real.toNNReal (1 + dot (P.query n (ω, responsePrefix y n))
        ((aux_fbFilt P s n ω y).2 *ᵥ P.query n (ω, responsePrefix y n))) ≠ 0 := by
      simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; linarith
    simp only [hΦ]
    simp_rw [aux_fb_rec P s n ω y, ENNReal.ofReal_mul hq.le, mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, responseLaw, gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF _ _)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    rfl
  calc ∫⁻ x, g x ∂queryLaw P (n+1) (s^2)
      = ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (queryDensity P (n+1) (s^2) (ω, y)) * g (ω, y) ∂volume ∂P.seedLaw := by
        rw [queryLaw, lintegral_withDensity_eq_lintegral_mul _ hq1.ennreal_ofReal hg,
          lintegral_prod _ (hq1.ennreal_ofReal.mul hg).aemeasurable]
        rfl
    _ = ∫⁻ ω, ∫⁻ y, Φ (ω, y) ∂volume ∂P.seedLaw := by
        refine lintegral_congr (fun ω => ?_)
        rw [aux_fb_vol_snoc n (fun y => ENNReal.ofReal (queryDensity P (n+1) (s^2) (ω, y)) * g (ω, y))
          ((hq1.comp measurable_prodMk_left).ennreal_ofReal.mul (hg.comp measurable_prodMk_left))]
    _ = ∫⁻ x, Φ x ∂(P.seedLaw.prod volume) := (lintegral_prod _ hΦm.aemeasurable).symm
    _ = _ := by
        rw [queryLaw, lintegral_withDensity_eq_lintegral_mul_non_measurable _
          (aux_fb_qd_meas P n (s^2)).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
        exact lintegral_congr (fun x => hΦeq x)

end

/-! ## Gaussian moments -/

lemma aux_fb_hd (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * Real.exp (t^2/2)) = fun t => (p' t + t * p t) * Real.exp (t^2/2) := by
  funext t
  have h2 : HasDerivAt (fun t : ℝ => t^2/2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    have e : ((2:ℕ) * t^(2-1) / 2 : ℝ) = t := by norm_num
    rwa [e] at this
  exact ((hp t).mul h2.exp).deriv.trans (by ring)

lemma aux_fb_int_set : 0 ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
  have : integrableExpSet id (gaussianReal 0 1) = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    show Integrable (fun ω => Real.exp (t * id ω)) (gaussianReal 0 1)
    rw [← mgf_pos_iff, mgf_id_gaussianReal]
    exact Real.exp_pos _
  simp [this]

lemma aux_fb_moment (k : ℕ) : ∫ z, z ^ k ∂gaussianReal 0 1 =
    iteratedDeriv k (fun t : ℝ => Real.exp (t^2/2)) 0 := by
  have := iteratedDeriv_mgf_zero aux_fb_int_set k
  rw [mgf_id_gaussianReal] at this
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at this
  rw [this]; simp only [Pi.pow_apply, id]

lemma aux_fb_moments :
    ∫ z, z ^ 1 ∂gaussianReal 0 1 = 0 ∧ ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 ∧
    ∫ z, z ^ 3 ∂gaussianReal 0 1 = 0 ∧ ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
  have e1 : deriv (fun t : ℝ => Real.exp (t^2/2)) = fun t => t * Real.exp (t^2/2) := by
    have h : (fun t : ℝ => Real.exp (t^2/2)) = fun t => (fun _ => (1:ℝ)) t * Real.exp (t^2/2) := by
      funext t; ring
    rw [h, aux_fb_hd _ (fun _ => 0) (fun t => hasDerivAt_const t 1)]
    funext t; ring
  have e2 : deriv (fun t : ℝ => t * Real.exp (t^2/2)) = fun t => (1 + t^2) * Real.exp (t^2/2) := by
    rw [aux_fb_hd (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id' t)]
    funext t; ring
  have e3 : deriv (fun t : ℝ => (1 + t^2) * Real.exp (t^2/2)) =
      fun t => (3 * t + t^3) * Real.exp (t^2/2) := by
    rw [aux_fb_hd (fun t => 1 + t^2) (fun t => 2 * t) (fun t => by
      have := (hasDerivAt_pow 2 t).const_add 1
      have e : ((2:ℕ) * t^(2-1) : ℝ) = 2 * t := by norm_num
      rw [e] at this; exact this)]
    funext t; ring
  have e4 : deriv (fun t : ℝ => (3 * t + t^3) * Real.exp (t^2/2)) =
      fun t => (3 + 6 * t^2 + t^4) * Real.exp (t^2/2) := by
    rw [aux_fb_hd (fun t => 3 * t + t^3) (fun t => 3 + 3 * t^2) (fun t => by
      have := ((hasDerivAt_id' t).const_mul 3).add (hasDerivAt_pow 3 t)
      have e : (3 * 1 + (3:ℕ) * t^(3-1) : ℝ) = 3 + 3 * t^2 := by norm_num
      rw [e] at this; exact this)]
    funext t; ring
  simp only [aux_fb_moment, iteratedDeriv_succ, iteratedDeriv_zero, e1, e2, e3, e4]
  norm_num

lemma aux_fb_quartic (A0 A1 A2 A3 A4 : ℝ) :
    Integrable (fun z : ℝ => A0 + A1*z + A2*z^2 + A3*z^3 + A4*z^4) (gaussianReal 0 1) ∧
    ∫ z, (A0 + A1*z + A2*z^2 + A3*z^3 + A4*z^4) ∂gaussianReal 0 1 = A0 + A2 + 3*A4 := by
  have hi : ∀ k : ℕ, Integrable (fun z : ℝ => z^k) (gaussianReal 0 1) := fun k => by
    simpa using integrable_pow_of_mem_interior_integrableExpSet aux_fb_int_set k
  have h1 : Integrable (fun z : ℝ => A1 * z) (gaussianReal 0 1) := by
    simpa using (hi 1).const_mul A1
  have h2 := (hi 2).const_mul A2
  have h3 := (hi 3).const_mul A3
  have h4 := (hi 4).const_mul A4
  have s1 : Integrable (fun z : ℝ => A0 + A1*z) (gaussianReal 0 1) := (integrable_const _).add h1
  have s2 : Integrable (fun z : ℝ => A0 + A1*z + A2*z^2) (gaussianReal 0 1) := s1.add h2
  have s3 : Integrable (fun z : ℝ => A0 + A1*z + A2*z^2 + A3*z^3) (gaussianReal 0 1) := s2.add h3
  refine ⟨s3.add h4, ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := aux_fb_moments
  rw [integral_add s3 h4, integral_add s2 h3, integral_add s1 h2, integral_add (integrable_const _) h1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [pow_one] at m1
  rw [m1, m2, m3, m4]
  simp; ring

/-! ## One-step bound -/

lemma aux_fb_inner {D : ℕ} (m a : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef)
    (s L : ℝ) (hs : 0 < s) (hle : ∀ x : Vec D, x ⬝ᵥ C *ᵥ x ≤ s^2 * (x ⬝ᵥ x)) (ha : normSq a ≤ L^2) :
    ∫⁻ t, ENNReal.ofReal (((normSq (updateMean m C a t) + (updateCov C a).trace) / s^3 - D/s)^2 +
        4 / s^6 * dot (updateMean m C a t) (updateCov C a *ᵥ updateMean m C a t)) ∂responseLaw m C a
      ≤ ENNReal.ofReal (((normSq m + C.trace) / s^3 - D/s)^2 + 4 / s^6 * dot m (C *ᵥ m) + 4 * L^2) := by
  set b := updateB C a with hb
  set C' := updateCov C a with hC'
  have hC'psd : C'.PosSemidef := aux_fbg_updateCov_psd C a hC
  set G : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (((normSq (m + z • b) + C'.trace) / s^3 - D/s)^2 +
        4 / s^6 * dot (m + z • b) (C' *ᵥ (m + z • b))) with hG
  have hGm : Measurable G := by
    simp only [hG, normSq, dot]; fun_prop
  have hinn : Measurable (innovation m C a) := by unfold innovation; fun_prop
  change ∫⁻ t, G (innovation m C a t) ∂responseLaw m C a ≤ _
  rw [← lintegral_map hGm hinn, aux_fbg_part1 m a C hC]
  -- scalar quantities
  set N := m ⬝ᵥ m
  set α := m ⬝ᵥ b
  set β := b ⬝ᵥ b
  set k0 := m ⬝ᵥ C' *ᵥ m
  set k1 := m ⬝ᵥ C' *ᵥ b + b ⬝ᵥ C' *ᵥ m
  set k2 := b ⬝ᵥ C' *ᵥ b
  set T' := C'.trace
  set X := (N + T') / s^3 - D/s
  set u := 2 * α / s^3
  set w := β / s^3
  set c := 4 / s^6
  have hpoly : ∀ z : ℝ, ((normSq (m + z • b) + T') / s^3 - D/s)^2 +
      4 / s^6 * dot (m + z • b) (C' *ᵥ (m + z • b)) =
      (X^2 + c*k0) + (2*X*u + c*k1)*z + (u^2 + 2*X*w + c*k2)*z^2 + (2*u*w)*z^3 + w^2*z^4 := by
    intro z
    have hN : normSq (m + z • b) = N + 2*z*α + z^2*β := by
      simp only [normSq, dot]
      change (m + z • b) ⬝ᵥ (m + z • b) = _
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm b m]; ring
    have hK : dot (m + z • b) (C' *ᵥ (m + z • b)) = k0 + z*k1 + z^2*k2 := by
      change (m + z • b) ⬝ᵥ C' *ᵥ (m + z • b) = _
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      ring
    rw [hN, hK]
    ring
  have hnn : ∀ z : ℝ, 0 ≤ ((normSq (m + z • b) + T') / s^3 - D/s)^2 +
      4 / s^6 * dot (m + z • b) (C' *ᵥ (m + z • b)) := by
    intro z
    have := hC'psd.dotProduct_mulVec_nonneg (m + z • b)
    simp only [star_trivial] at this
    have : 0 ≤ 4 / s^6 * dot (m + z • b) (C' *ᵥ (m + z • b)) := mul_nonneg (by positivity) this
    positivity
  obtain ⟨hint, hval⟩ := aux_fb_quartic (X^2 + c*k0) (2*X*u + c*k1) (u^2 + 2*X*w + c*k2) (2*u*w) (w^2)
  have hGeq : G = fun z => ENNReal.ofReal ((X^2 + c*k0) + (2*X*u + c*k1)*z + (u^2 + 2*X*w + c*k2)*z^2 +
      (2*u*w)*z^3 + w^2*z^4) := by
    funext z; simp only [hG]; rw [hpoly z]
  rw [hGeq, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun z => by simp only [Pi.zero_apply]; rw [← hpoly z]; exact hnn z)), hval]
  apply ENNReal.ofReal_le_ofReal
  -- scalar facts
  have hk := aux_fbg_k_nonneg a C hC
  set k := dot a (C *ᵥ a) with hkdef
  have hs1 : 0 < 1 + k := by linarith
  have hT' : T' = C.trace - β := by
    simp only [T', hC', updateCov, trace_sub]
    congr 1
  have hk0 : k0 = m ⬝ᵥ C *ᵥ m - α^2 := by
    simp only [k0, hC', aux_fbg_updateCov_eq, sub_mulVec, dotProduct_sub, vecMulVec_mulVec,
      dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [← hb, dotProduct_comm b m]; ring
  have hk2 : k2 = b ⬝ᵥ C *ᵥ b - β^2 := by
    simp only [k2, hC', aux_fbg_updateCov_eq, sub_mulVec, dotProduct_sub, vecMulVec_mulVec,
      dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [← hb]; ring
  -- bound on b ⬝ C b
  set q := (C *ᵥ a) ⬝ᵥ (C *ᵥ a) with hq
  have hβ : β = q / (1 + k) := by
    simp only [β, hb, updateB, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hq]
    have : Real.sqrt (1 + k) ^ 2 = 1 + k := Real.sq_sqrt hs1.le
    field_simp
    rw [this]
    field_simp
  have hq_le : q ≤ s^2 * k := by
    have h0 := hC.dotProduct_mulVec_nonneg (s^2 • a - C *ᵥ a)
    simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h0
    have hsym : a ⬝ᵥ C *ᵥ (C *ᵥ a) = q := by
      rw [aux_fbg_symm C hC a (C *ᵥ a)]
    have hCa := hle (C *ᵥ a)
    rw [hsym] at h0
    rw [aux_fbg_symm C hC (C *ᵥ a) a, hsym] at h0
    have hk' : a ⬝ᵥ C *ᵥ a = k := rfl
    rw [hk'] at h0
    have hs2 : 0 < s^2 := by positivity
    nlinarith
  have hk_le : k ≤ s^2 * L^2 := by
    have := hle a
    have ha' : a ⬝ᵥ a ≤ L^2 := ha
    have hk' : a ⬝ᵥ C *ᵥ a = k := rfl
    rw [hk'] at this
    nlinarith [sq_nonneg s]
  have hβ_le : β ≤ s^4 * L^2 := by
    rw [hβ, div_le_iff₀ hs1]
    have hq0 : 0 ≤ q := by rw [hq]; exact dotProduct_self_star_nonneg _ |>.trans_eq' (by simp)
    nlinarith [sq_nonneg s]
  have hbCb : b ⬝ᵥ C *ᵥ b ≤ s^6 * L^2 := by
    have := hle b
    have : b ⬝ᵥ b = β := rfl
    nlinarith [sq_nonneg s, pow_pos hs 2]
  have hS : X + w = (normSq m + C.trace) / s^3 - D/s := by
    simp only [X, w, hT', normSq, N]; change _ = (m ⬝ᵥ m + C.trace) / s^3 - D/s
    field_simp; ring
  have key : (X^2 + c*k0) + (u^2 + 2*X*w + c*k2) + 3 * w^2 =
      (X + w)^2 + 4 / s^6 * (m ⬝ᵥ C *ᵥ m) + (4 * (b ⬝ᵥ C *ᵥ b) - 2 * β^2) / s^6 := by
    simp only [c, u, w, hk0, hk2]
    field_simp
    ring
  rw [key, hS]
  have h6 : 0 < s^6 := by positivity
  have : (4 * (b ⬝ᵥ C *ᵥ b) - 2 * β^2) / s^6 ≤ 4 * L^2 := by
    rw [div_le_iff₀ h6]; nlinarith [sq_nonneg β]
  change _ ≤ ((normSq m + C.trace) / s^3 - D/s)^2 + 4 / s^6 * (m ⬝ᵥ C *ᵥ m) + 4 * L^2
  linarith

/-! ## The Lyapunov functional and the main induction -/
section
variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω)

/-- Lyapunov functional `S² + (4/s⁶) mᵀ C m` of the filter state. -/
def aux_fbV (s : ℝ) (m : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  ((normSq m + C.trace) / s^3 - D/s)^2 + 4 / s^6 * dot m (C *ᵥ m)

lemma aux_fbV_meas (s : ℝ) (n : ℕ) :
    Measurable (fun x : P.Seed × (Fin n → ℝ) =>
      ENNReal.ofReal (aux_fbV s (aux_fbFilt P s n x.1 x.2).1 (aux_fbFilt P s n x.1 x.2).2)) := by
  have h1 : (fun x : P.Seed × (Fin n → ℝ) => aux_fbV s (aux_fbFilt P s n x.1 x.2).1 (aux_fbFilt P s n x.1 x.2).2)
      = (fun p : Vec D × (Fin D → Fin D → ℝ) =>
          ((∑ i, p.1 i * p.1 i + ∑ i, p.2 i i) / s^3 - D/s)^2 +
            4 / s^6 * ∑ i, p.1 i * ∑ j, p.2 i j * p.1 j) ∘
        (fun x : P.Seed × (Fin n → ℝ) => (posteriorMean P n s x, (posteriorCov P n s x : Fin D → Fin D → ℝ))) := by
    funext x
    simp only [Function.comp, aux_fb_pmean P s n x.1 x.2, aux_fb_pcov P s n x.1 x.2]
    rfl
  refine Measurable.ennreal_ofReal ?_
  rw [h1]
  refine Measurable.comp (Continuous.measurable (by fun_prop)) ?_
  refine Measurable.prodMk (measurable_pi_lambda _ (fun i => aux_fb_pmean_meas P n s i))
    (measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => aux_fb_pcov_meas P n s i j)))

lemma aux_fbV_nonneg (s : ℝ) (m : Vec D) (C : Matrix (Fin D) (Fin D) ℝ) (hC : C.PosSemidef) (hs : 0 < s) :
    0 ≤ aux_fbV s m C := by
  have := hC.dotProduct_mulVec_nonneg m
  simp only [star_trivial] at this
  have : 0 ≤ 4 / s^6 * dot m (C *ᵥ m) := mul_nonneg (by positivity) this
  unfold aux_fbV; positivity

lemma aux_fb_main (s L : ℝ) (hs : 0 < s) (hL : IsBoundedQuery P L) : ∀ n : ℕ,
    IsProbabilityMeasure (queryLaw P n (s^2)) ∧
    ∫⁻ x, ENNReal.ofReal (aux_fbV s (aux_fbFilt P s n x.1 x.2).1 (aux_fbFilt P s n x.1 x.2).2)
      ∂queryLaw P n (s^2) ≤ ENNReal.ofReal (4 * (n : ℝ) * L^2) := by
  have := P.seed_probability
  intro n
  induction n with
  | zero =>
    have hqd : ∀ h : P.Seed × (Fin 0 → ℝ), queryDensity P 0 (s^2) h = 1 := fun h => by
      simp [queryDensity, conditionalDensity]
    have hQ : queryLaw P 0 (s^2) = P.seedLaw.prod volume := by
      rw [queryLaw]; simp only [hqd, ENNReal.ofReal_one]
      exact withDensity_one
    have hV : ∀ x : P.Seed × (Fin 0 → ℝ),
        aux_fbV s (aux_fbFilt P s 0 x.1 x.2).1 (aux_fbFilt P s 0 x.1 x.2).2 = 0 := by
      intro x
      simp only [aux_fbFilt, aux_fbV, normSq, dot, trace_smul, trace_one]
      simp
      field_simp
      ring
    refine ⟨?_, ?_⟩
    · rw [hQ, volume_pi, Measure.pi_of_empty]; infer_instance
    · simp [hV]
  | succ n ih =>
    obtain ⟨hprob, hbound⟩ := ih
    have hR : ∀ h : P.Seed × (Fin n → ℝ), IsProbabilityMeasure (responseLaw (aux_fbFilt P s n h.1 h.2).1
        (aux_fbFilt P s n h.1 h.2).2 (P.query n (h.1, responsePrefix h.2 n))) := fun h => by
      unfold responseLaw; infer_instance
    refine ⟨⟨?_⟩, ?_⟩
    · have := aux_fb_tower P s n (fun _ => 1) measurable_const
      simp only [lintegral_const, one_mul] at this
      rw [this]
      simp [measure_univ]
    · rw [aux_fb_tower P s n _ (aux_fbV_meas P s (n+1))]
      calc ∫⁻ h, ∫⁻ t, ENNReal.ofReal (aux_fbV s (aux_fbFilt P s (n+1) h.1 (Fin.snoc h.2 t)).1
              (aux_fbFilt P s (n+1) h.1 (Fin.snoc h.2 t)).2) ∂responseLaw (aux_fbFilt P s n h.1 h.2).1
              (aux_fbFilt P s n h.1 h.2).2 (P.query n (h.1, responsePrefix h.2 n)) ∂queryLaw P n (s^2)
          ≤ ∫⁻ h, ENNReal.ofReal (aux_fbV s (aux_fbFilt P s n h.1 h.2).1 (aux_fbFilt P s n h.1 h.2).2)
              + ENNReal.ofReal (4 * L^2) ∂queryLaw P n (s^2) := by
            refine lintegral_mono (fun h => ?_)
            obtain ⟨-, -, hC, hle⟩ := aux_fb_post P s n h.1 h.2
            have hV := aux_fbV_nonneg s (aux_fbFilt P s n h.1 h.2).1 _ hC hs
            rw [← ENNReal.ofReal_add hV (by positivity)]
            simp only [aux_fb_filt_snoc]
            exact aux_fb_inner _ _ _ hC s L hs hle (hL.2 _ _)
        _ = ∫⁻ h, ENNReal.ofReal (aux_fbV s (aux_fbFilt P s n h.1 h.2).1 (aux_fbFilt P s n h.1 h.2).2)
              ∂queryLaw P n (s^2) + ENNReal.ofReal (4 * L^2) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (4 * (n : ℝ) * L^2) + ENNReal.ofReal (4 * L^2) := by gcongr
        _ = ENNReal.ofReal (4 * ((n + 1 : ℕ) : ℝ) * L^2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; push_cast; ring

end

theorem solution {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : QueryPolicy D Ω)
    (n : ℕ) (L s : ℝ) (hL : IsBoundedQuery P L) (hs : 0 < s) :
  IsProbabilityMeasure (queryLaw P n (s^2)) ∧
  queryFisher P n s ≤ ENNReal.ofReal (4*(n : ℝ)*L^2) := by
  obtain ⟨hprob, hbound⟩ := aux_fb_main P s L hs hL n
  refine ⟨hprob, le_trans ?_ hbound⟩
  unfold queryFisher
  refine lintegral_mono_ae ?_
  filter_upwards [transcript_score P n n le_rfl s hs] with h hh
  obtain ⟨-, hscore⟩ := hh
  obtain ⟨-, -, hC, -⟩ := aux_fb_post P s n h.1 h.2
  apply ENNReal.ofReal_le_ofReal
  rw [hscore, aux_fb_pmean P s n h.1 h.2, aux_fb_pcov P s n h.1 h.2]
  have := hC.dotProduct_mulVec_nonneg (aux_fbFilt P s n h.1 h.2).1
  simp only [star_trivial] at this
  have : 0 ≤ 4 / s^6 * dot (aux_fbFilt P s n h.1 h.2).1 ((aux_fbFilt P s n h.1 h.2).2 *ᵥ (aux_fbFilt P s n h.1 h.2).1) :=
    mul_nonneg (by positivity) this
  unfold aux_fbV
  linarith
