-- Prove2me | solution 1 for WirtingerFlow.covariance_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:24:30.994816+00:00
-- url     : https://prove2.me/submissions/69cf153d-fdc6-43f8-be3c-59a24d2180bb

import Mathlib
import Definitions.hex_b4.hex_cd.Def_WirtingerFlow_Basic

open MeasureTheory ProbabilityTheory Complex Matrix

namespace WirtingerFlow

theorem _root_.solution :
    (∀ δ : ℝ, 0 < δ → ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → c * n * Real.log n ≤ m →
        gaussModel m n {A | ¬ (opNorm (1 - covMat (rows A)) ≤ δ ∧
          ∀ h : Sig n, (1 - δ) * ‖h‖ ^ 2 ≤ 1 / (m : ℝ) * ∑ r, ‖inner ℂ (rows A r) h‖ ^ 2 ∧
            1 / (m : ℝ) * ∑ r, ‖inner ℂ (rows A r) h‖ ^ 2 ≤ (1 + δ) * ‖h‖ ^ 2)} ≤
          ENNReal.ofReal (2 * Real.exp (-γ * m))) ∧
    (∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ c : ℝ, 0 < c ∧
      ∀ ν : Measure ℂ, IsAdmissible ν M → ∫ d, ‖d‖ ^ 2 ∂ν = 1 →
      ∀ n L : ℕ, 1 ≤ n → 1 ≤ L → c * Real.log n ^ 3 ≤ L →
        cdpModel ν L n {d | ¬ (opNorm (1 - covMat (cdpVecs d)) ≤ δ ∧
          ∀ h : Sig n, (1 - δ) * ‖h‖ ^ 2 ≤
              1 / ((L * n : ℕ) : ℝ) * ∑ r, ‖inner ℂ (cdpVecs d r) h‖ ^ 2 ∧
            1 / ((L * n : ℕ) : ℝ) * ∑ r, ‖inner ℂ (cdpVecs d r) h‖ ^ 2 ≤ (1 + δ) * ‖h‖ ^ 2)} ≤
          ENNReal.ofReal (1 / (n : ℝ) ^ 2)) := by
  have quadratic {n : ℕ} {R : Type} [Fintype R] (a : R → Sig n) (h : Sig n) :
      covMat a *ᵥ WithLp.ofLp h =
        ((1 / (Fintype.card R : ℝ) : ℝ) : ℂ) •
        ∑ r, MulOpposite.op (inner ℂ (a r) h) • WithLp.ofLp (a r) := by
    simp only [covMat, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [dotProduct_comm]
  have diag {L n : ℕ} (d : Fin L → Fin n → ℂ) (j : Fin n) :
      covMat (cdpVecs d) j j =
        ((1 / (Fintype.card (Fin L × Fin n) : ℝ) : ℝ) : ℂ) *
          ∑ r : Fin L × Fin n, ((‖d r.1 j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [covMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj']
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp [cdpVecs, toSig, norm_mul, Complex.norm_exp, Complex.div_re, Complex.mul_re,
      Complex.mul_im]
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  letI : IsProbabilityMeasure stdCGauss := Measure.isProbabilityMeasure_map hm.aemeasurable
  let q : NNReal := 1/2
  have pdf (x : ℝ) : gaussianPDFReal 0 q x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x^2) := by
    norm_num [q, gaussianPDFReal, mul_assoc]
    field_simp
  have scalarMGF (t : ℝ) (ht : t < 1) :
      (∫ z : ℂ, Real.exp (t * ‖z‖^2) ∂stdCGauss) = (1-t)⁻¹ := by
    let f := fun z : ℂ => Real.pi⁻¹ * Real.exp (-(1-t) * ‖z‖^2)
    have hf : (∫ z, f z) = (1-t)⁻¹ := by
      dsimp [f]
      rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (sub_pos.mpr ht)]
      norm_num [Complex.finrank_real_complex]
      field_simp [Real.pi_ne_zero]
    rw [← hf, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    unfold stdCGauss
    rw [integral_map hm.aemeasurable (by fun_prop),
      gaussianReal_of_var_ne_zero 0 (show q ≠ 0 by norm_num [q]),
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top),
      ← Measure.volume_eq_prod]
    apply integral_congr_ae
    filter_upwards with p
    have ez : (p.1 : ℂ) + (p.2 : ℂ) * I = Complex.measurableEquivRealProd.symm p := by
      apply Complex.ext <;> simp
    have en : ‖Complex.measurableEquivRealProd.symm p‖^2 = p.1^2+p.2^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
    simp only [ENNReal.toReal_mul, toReal_gaussianPDF, pdf, smul_eq_mul, ez, f, en]
    rw [show -(1-t)*(p.1^2+p.2^2) = (-p.1^2 + -p.2^2) + t*(p.1^2+p.2^2) by ring,
      Real.exp_add, Real.exp_add]
    have hs := Real.sq_sqrt Real.pi_pos.le
    field_simp [Real.pi_ne_zero, ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)] <;> rw [hs] <;> ring
  have rowMGF {n : ℕ} (w : Sig n) (hw : ‖w‖ = 1) (t : ℝ) (ht : t < 1) :
      (∫ a, Real.exp (t * ‖inner ℂ (toSig a) w‖^2) ∂cnGauss n) = (1-t)⁻¹ := by
    letI : IsProbabilityMeasure (cnGauss n) := by unfold cnGauss; infer_instance
    let psi := fun (b z : ℂ) => Complex.exp (((b * (starRingEnd ℂ) z).re : ℂ) * I)
    have fourier (b : ℂ) : (∫ z, psi b z ∂stdCGauss) = Complex.exp (-((‖b‖^2 : ℝ) : ℂ)/4) := by
      unfold stdCGauss
      rw [integral_map hm.aemeasurable (by dsimp [psi]; fun_prop)]
      have split (p : ℝ × ℝ) : psi b ((p.1 : ℂ) + (p.2 : ℂ)*I) =
          Complex.exp ((b.re : ℂ) * p.1 * I) * Complex.exp ((b.im : ℂ) * p.2 * I) := by
        rw [← Complex.exp_add]
        congr 1
        simp [psi, Complex.mul_re, Complex.mul_im, add_mul]
      simp_rw [split]
      rw [integral_prod_mul (fun x : ℝ => Complex.exp ((b.re : ℂ)*x*I)) (fun x : ℝ => Complex.exp ((b.im : ℂ)*x*I)), ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal,
        charFun_gaussianReal, ← Complex.exp_add, Complex.sq_norm, Complex.normSq_apply]
      congr 1
      push_cast
      ring
    have projMeas (w : Sig n) : Measurable (fun a : Fin n → ℂ => inner ℂ (toSig a) w) := by
      change Measurable (fun a : Fin n → ℂ => ∑ i, w i * (starRingEnd ℂ) (a i))
      fun_prop
    have projLaw (w : Sig n) (hw : ‖w‖ = 1) :
        (cnGauss n).map (fun a => inner ℂ (toSig a) w) = stdCGauss := by
      apply Measure.ext_of_charFun
      funext t
      rw [charFun_apply, integral_map (projMeas w).aemeasurable (by fun_prop), charFun_apply]
      have phase (z : ℂ) : Complex.exp ((inner ℝ z t : ℝ) * I) = psi t z := rfl
      simp_rw [phase]
      have factor (a : Fin n → ℂ) : psi t (inner ℂ (toSig a) w) =
          ∏ i, psi (w i * (starRingEnd ℂ) t) (a i) := by
        change Complex.exp (((t * (starRingEnd ℂ) (∑ i, w i * (starRingEnd ℂ) (a i))).re : ℂ)*I) = _
        rw [← Complex.conj_re (t * _)]
        simp only [map_mul, Complex.conj_conj, Finset.mul_sum, Complex.re_sum,
          Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
        apply Finset.prod_congr rfl
        intro i _
        simp [psi, mul_left_comm, mul_assoc, mul_comm]
        congr 1 <;> ring
      simp_rw [factor]
      unfold cnGauss
      rw [integral_fintype_prod_eq_prod]
      simp_rw [fourier, ← Complex.exp_sum, norm_mul, Complex.norm_conj, mul_pow, Complex.ofReal_mul]
      congr 1
      simp_rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
        ← EuclideanSpace.norm_sq_eq, hw]
      norm_num
    rw [← scalarMGF t ht, ← projLaw w hw, integral_map (projMeas w).aemeasurable (by fun_prop)]
  have sumMGF {n m : ℕ} (w : Sig n) (hw : ‖w‖ = 1) (t : ℝ) (ht : t < 1) :
      (∫ A, Real.exp (t * ∑ r, ‖inner ℂ (rows A r) w‖^2) ∂gaussModel m n) = ((1-t)⁻¹)^m := by
    letI : IsProbabilityMeasure (cnGauss n) := by unfold cnGauss; infer_instance
    simp only [Finset.mul_sum, Real.exp_sum, rows, gaussModel]
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin m) (a : Fin n → ℂ) => Real.exp (t * ‖inner ℂ (toSig a) w‖^2))]
    simp [rowMGF w hw t ht]
  have directional {n m : ℕ} (w : Sig n) (hw : ‖w‖ = 1) (t b : ℝ) (ht : t < 1) :
      let X := fun A : Fin m → Fin n → ℂ => ∑ r, ‖inner ℂ (rows A r) w‖^2
      (0 ≤ t → (gaussModel m n).real {A | b ≤ X A} ≤ Real.exp (-t*b) * ((1-t)⁻¹)^m) ∧
      (t ≤ 0 → (gaussModel m n).real {A | X A ≤ b} ≤ Real.exp (-t*b) * ((1-t)⁻¹)^m) := by
    intro X
    letI : IsProbabilityMeasure (cnGauss n) := by unfold cnGauss; infer_instance
    letI : IsProbabilityMeasure (gaussModel m n) := by unfold gaussModel; infer_instance
    have hmg : mgf X (gaussModel m n) t = ((1-t)⁻¹)^m := sumMGF w hw t ht
    have hi : Integrable (fun A => Real.exp (t * X A)) (gaussModel m n) := by
      by_contra hn
      change (∫ A, Real.exp (t * X A) ∂gaussModel m n) = _ at hmg
      rw [integral_undef hn] at hmg
      exact (pow_ne_zero m (inv_ne_zero (sub_ne_zero.mpr ht.ne'))) hmg.symm
    rw [← hmg]
    exact ⟨fun h => measure_ge_le_exp_mul_mgf b h hi, fun h => measure_le_le_exp_mul_mgf b h hi⟩
  have fixedTail {n m : ℕ} (w : Sig n) (hw : ‖w‖ = 1) (u : ℝ) (hu : 0 < u) (h1 : u ≠ 1) :
      let X := fun A : Fin m → Fin n → ℂ => ∑ r, ‖inner ℂ (rows A r) w‖^2
      ∃ γ : ℝ, 0 < γ ∧ γ = u-1-Real.log u ∧
        (1 ≤ u → (gaussModel m n).real {A | m*u ≤ X A} ≤ Real.exp (-γ*m)) ∧
        (u ≤ 1 → (gaussModel m n).real {A | X A ≤ m*u} ≤ Real.exp (-γ*m)) := by
    intro X
    refine ⟨_, sub_pos.mpr (Real.log_lt_sub_one_of_pos hu h1), rfl, ?_⟩
    have h := directional (m := m) w hw (1-u⁻¹) (m*u) (by linarith only [inv_pos.mpr hu])
    have he : Real.exp (-(1-u⁻¹)*(m*u)) * ((1-(1-u⁻¹))⁻¹)^m =
        Real.exp (-(u-1-Real.log u)*m) := by
      have hp : u^m = Real.exp (m * Real.log u) := by
        rw [Real.exp_nat_mul, Real.exp_log hu]
      rw [show 1-(1-u⁻¹) = u⁻¹ by ring, inv_inv, hp, ← Real.exp_add]
      congr 1
      field_simp [hu.ne'] <;> ring
    rw [he] at h
    constructor
    · intro hu1
      exact h.1 (sub_nonneg.mpr ((inv_le_one₀ hu).mpr hu1))
    · intro hu1
      exact h.2 (sub_nonpos.mpr ((one_le_inv₀ hu).mpr hu1))
  let rootOf (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / n)
  have g_prim (n : ℕ) : IsPrimitiveRoot (rootOf (n+1)) (n+1) := by
    dsimp [rootOf]; exact_mod_cast Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero n)

  have g_normω (n : ℕ) (a : ℕ) : ‖rootOf (n+1) ^ a‖ = 1 := by
    rw [norm_pow, (g_prim n).norm'_eq_one (Nat.succ_ne_zero n), one_pow]

  have g_geo (n : ℕ) (p q : Fin (n+1)) :
      ∑ a : Fin (n+1), (rootOf (n+1) ^ (p : ℕ)) ^ (a : ℕ) * star ((rootOf (n+1) ^ (q : ℕ)) ^ (a : ℕ)) =
        if p = q then ((n+1 : ℕ) : ℂ) else 0 := by
    set ω := rootOf (n+1) with hω
    have hω0 : ω ≠ 0 := by
      intro h; have := g_normω n 1; rw [pow_one, ← hω, h, norm_zero] at this; exact zero_ne_one this
    set ζ := ω ^ (p : ℕ) * (ω ^ (q : ℕ))⁻¹ with hζ
    have hterm : ∀ a : ℕ, (ω ^ (p : ℕ)) ^ a * star ((ω ^ (q : ℕ)) ^ a) = ζ ^ a := by
      intro a
      have h1 : star ((ω ^ (q : ℕ)) ^ a) = ((ω ^ (q : ℕ)) ^ a)⁻¹ := by
        rw [Complex.inv_eq_conj]
        · rfl
        · rw [← pow_mul]; exact g_normω n _
      rw [h1, hζ, mul_pow, inv_pow]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun a => ζ ^ a) (n+1)]
    split_ifs with hpq
    · subst hpq
      have : ζ = 1 := by rw [hζ, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
      simp [this]
    · have hne : ζ ≠ 1 := by
        intro h
        rw [hζ, mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at h
        exact hpq (Fin.ext ((g_prim n).pow_inj p.isLt q.isLt h))
      have hpow : ζ ^ (n+1) = 1 := by
        rw [hζ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (p : ℕ), mul_comm (q : ℕ),
          pow_mul, pow_mul, (g_prim n).pow_eq_one, one_pow, one_pow, inv_one, mul_one]
      rw [geom_sum_eq hne, hpow, sub_self, zero_div]

  have cdpEntry {L n : ℕ} (d : Fin L → Fin n → ℂ) (l : Fin L) (k i : Fin n) :
      (cdpVecs d (l,k)) i = d l i * (rootOf n ^ i.val) ^ k.val := by
    change d l i * Complex.exp _ = _
    congr 1
    dsimp [rootOf]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  have offDiag {L n : ℕ} (d : Fin L → Fin n → ℂ) (i j : Fin n) (hij : i ≠ j) :
      covMat (cdpVecs d) i j = 0 := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      simp only [covMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro l _
      change ∑ k, (cdpVecs d (l,k)) i * star ((cdpVecs d (l,k)) j) = 0
      simp_rw [cdpEntry, star_mul']
      have factor (a b x y : ℂ) : a*x*(b*y) = (a*b)*(x*y) := by ring
      simp_rw [factor (d l i) (star (d l j)), ← Finset.mul_sum, g_geo, if_neg hij, mul_zero]
  have maskSum {ν : Measure ℂ} {M : ℝ} (ha : IsAdmissible ν M)
      (hmean : ∫ z, ‖z‖^2 ∂ν = 1) (L n : ℕ) (j : Fin n) :
      HasSubgaussianMGF (fun d : Fin L → Fin n → ℂ => ∑ l, (‖d l j‖^2-1))
        (L • ((‖M^2‖₊ / 2)^2)) (cdpModel ν L n) := by
    letI : IsProbabilityMeasure ν := ha.1
    have bound : ∀ᵐ z ∂ν, ‖z‖^2 ∈ Set.Icc (0 : ℝ) (M^2) := by
      filter_upwards [ha.2.2.1] with z hz
      exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hz 2⟩
    have scalar := hasSubgaussianMGF_of_mem_Icc (by fun_prop : AEMeasurable (fun z : ℂ => ‖z‖^2) ν) bound
    simp only [hmean, sub_zero] at scalar
    let μ := Measure.pi (fun _ : Fin n => ν)
    letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
    let X := fun (l : Fin L) (d : Fin L → Fin n → ℂ) => ‖d l j‖^2-1
    have ind : iIndepFun X (cdpModel ν L n) :=
      iIndepFun_pi (μ := fun _ : Fin L => μ) (X := fun _ a => ‖a j‖^2-1) (fun _ => (((measurable_pi_apply j).norm.pow_const 2).sub_const 1).aemeasurable)
    have subG (l : Fin L) : HasSubgaussianMGF (X l) ((‖M^2‖₊ / 2)^2) (cdpModel ν L n) := by
      have mp := (measurePreserving_eval (fun _ : Fin n => ν) j).comp
        (measurePreserving_eval (fun _ : Fin L => μ) l)
      exact HasSubgaussianMGF.of_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ scalar)
    simpa [X] using HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) ind (fun i _ => subG i)
  have energy {n : ℕ} {R : Type} [Fintype R] (a : R → Sig n) (h : Sig n) :
      inner ℂ h ((Matrix.toEuclideanCLM (𝕜 := ℂ) (covMat a)) h) =
      (((1 / (Fintype.card R : ℝ)) * ∑ r, ‖inner ℂ (a r) h‖^2 : ℝ) : ℂ) := by
    change inner ℂ h (WithLp.toLp 2 (covMat a *ᵥ WithLp.ofLp h)) = _
    rw [quadratic, WithLp.toLp_smul, inner_smul_right, WithLp.toLp_sum, inner_sum, Complex.ofReal_mul]
    congr 1
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [op_smul_eq_smul]
    change inner ℂ h (inner ℂ (a r) h • a r) = _
    rw [inner_smul_right, ← inner_conj_symm h (a r), Complex.mul_conj', Complex.ofReal_pow]
  have energyBounds {n : ℕ} {R : Type} [Fintype R] (a : R → Sig n) (δ : ℝ)
      (hd : opNorm (1 - covMat a) ≤ δ) (h : Sig n) :
      (1-δ)*‖h‖^2 ≤ (1 / (Fintype.card R : ℝ)) * ∑ r, ‖inner ℂ (a r) h‖^2 ∧
      (1 / (Fintype.card R : ℝ)) * ∑ r, ‖inner ℂ (a r) h‖^2 ≤ (1+δ)*‖h‖^2 := by
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - covMat a)
    have hb := (norm_inner_le_norm h (T h) (𝕜 := ℂ)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm h) (norm_nonneg _))
    have hh : ‖inner ℂ h (T h)‖ ≤ δ * ‖h‖^2 :=
      hb.trans (by change ‖h‖ * (opNorm (1 - covMat a) * ‖h‖) ≤ _; linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg ‖h‖)])
    have he : T h = h - Matrix.toEuclideanCLM (𝕜 := ℂ) (covMat a) h := by simp [T]
    rw [he, inner_sub_right, inner_self_eq_norm_sq_to_K, energy] at hh
    change ‖(‖h‖ : ℂ)^2 - ((1 / (Fintype.card R : ℝ) * ∑ r, ‖inner ℂ (a r) h‖^2 : ℝ) : ℂ)‖ ≤ _ at hh
    rw [← Complex.ofReal_pow,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hh
    constructor <;> linarith only [hh.1, hh.2]
  have pack {n : ℕ} (s : Finset (Sig n)) (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
      (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 1/4 ≤ ‖c-d‖) : s.card ≤ 9 ^ Module.finrank ℝ (Sig n) := open Metric Set in by
    let μ : Measure (Sig n) := volume
    let δ : ℝ := (1 : ℝ) / 8
    let ρ : ℝ := (9 : ℝ) / 8
    have ρpos : 0 < ρ := by norm_num
    set A := ⋃ c ∈ s, ball (c : (Sig n)) δ with hA
    have D : Set.Pairwise (s : Set (Sig n)) (fun c d => Disjoint (ball (c : (Sig n)) δ) (ball d δ)) := by
      rintro c hc d hd hcd
      apply ball_disjoint_ball
      rw [dist_eq_norm]
      simpa only [show δ+δ = (1:ℝ)/4 by dsimp [δ]; ring] using h c hc d hd hcd
    have A_subset : A ⊆ ball (0 : (Sig n)) ρ := by
      refine iUnion₂_subset fun x hx => ?_
      apply ball_subset_ball'
      calc
        δ + dist x 0 ≤ δ + 1 := by rw [dist_zero_right]; exact add_le_add le_rfl (hs x hx)
        _ = 9 / 8 := by norm_num
    have I :
      (s.card : ENNReal) * ENNReal.ofReal (δ ^ Module.finrank ℝ (Sig n)) * μ (ball 0 1) ≤
        ENNReal.ofReal (ρ ^ Module.finrank ℝ (Sig n)) * μ (ball 0 1) :=
      calc
        (s.card : ENNReal) * ENNReal.ofReal (δ ^ Module.finrank ℝ (Sig n)) * μ (ball 0 1) = μ A := by
          rw [hA, measure_biUnion_finset D fun c _ => measurableSet_ball]
          have I : 0 < δ := by norm_num
          simp only [μ.addHaar_ball_of_pos _ I]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ μ (ball (0 : (Sig n)) ρ) := measure_mono A_subset
        _ = ENNReal.ofReal (ρ ^ Module.finrank ℝ (Sig n)) * μ (ball 0 1) := by
          simp only [μ.addHaar_ball_of_pos _ ρpos]
    have J : (s.card : ENNReal) * ENNReal.ofReal (δ ^ Module.finrank ℝ (Sig n)) ≤ ENNReal.ofReal (ρ ^ Module.finrank ℝ (Sig n)) :=
      (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 I
    have K : (s.card : ℝ) ≤ (9 : ℝ) ^ Module.finrank ℝ (Sig n) := by
      have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg ρpos.le _) J
      simpa [ρ, δ, div_eq_mul_inv, mul_pow] using this
    exact mod_cast K
  have unitNet (n : ℕ) : ∃ s : Finset (Sig n), s.card ≤ 9 ^ Module.finrank ℝ (Sig n) ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ y : Sig n, ‖y‖ = 1 → ∃ x ∈ s, ‖y-x‖ < 1/4 := by
    classical
    let P := fun k : ℕ => ∃ s : Finset (Sig n), s.card = k ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 1/4 ≤ ‖c-d‖
    have h0 : P 0 := ⟨∅, by simp⟩
    let N := 9 ^ Module.finrank ℝ (Sig n)
    obtain ⟨s, hs, hunit, hsep⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
    refine ⟨s, pack s (fun x hx => (hunit x hx).le) hsep, hunit, ?_⟩
    intro y hy
    by_contra! h
    have hn : y ∉ s := by
      intro hy'
      have := h y hy'
      simp at this
      linarith
    have hi : ∀ x ∈ insert y s, ‖x‖ = 1 := by simpa [hy] using hunit
    have hiSep : ∀ c ∈ insert y s, ∀ d ∈ insert y s, c ≠ d → 1/4 ≤ ‖c-d‖ := by
      intro c hc d hd hcd
      by_cases hcy : c = y
      · subst c
        exact h d ((Finset.mem_insert.mp hd).resolve_left hcd.symm)
      have hcs := (Finset.mem_insert.mp hc).resolve_left hcy
      rcases Finset.mem_insert.mp hd with hdy | hds
      · subst d
        rw [norm_sub_rev]
        exact h c hcs
      · exact hsep c hcs d hds hcd
    have hP : P (insert y s).card := ⟨_, rfl, hi, hiSep⟩
    have hle := Nat.le_findGreatest (pack _ (fun x hx => (hi x hx).le) hiSep) hP
    rw [Finset.card_insert_of_notMem hn, hs] at hle
    exact (Nat.not_succ_le_self _) hle
  have netNorm {n : ℕ} (T : Sig n →L[ℂ] Sig n) (hT : T.IsSymmetric)
      (s : Finset (Sig n)) (hu : ∀ x ∈ s, ‖x‖ = 1)
      (hc : ∀ y : Sig n, ‖y‖ = 1 → ∃ x ∈ s, ‖y-x‖ < 1/4)
      {b : ℝ} (hb : 0 ≤ b) (good : ∀ x ∈ s, ‖inner ℂ x (T x)‖ ≤ b) : ‖T‖ ≤ 2*b := by
    suffices hh : ‖T‖ ≤ b + ‖T‖/2 by linarith only [hh]
    conv_lhs => rw [T.norm_eq_iSup_rayleighQuotient hT]
    -- Keep the norm on the right in the estimates below.
    apply ciSup_le
    intro v
    by_cases hv : v = 0
    · simp only [hv, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]; positivity
    let y := (‖v‖ : ℂ)⁻¹ • v
    have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hv
    obtain ⟨x, hx, hd⟩ := hc y hy
    have hxy : ‖x‖ = 1 := hu x hx
    have hdiff : inner ℂ y (T y) = inner ℂ x (T x) +
        inner ℂ (y-x) (T y) + inner ℂ x (T (y-x)) := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      abel
    have hD := (norm_inner_le_norm (y-x) (T y) (𝕜 := ℂ)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _))
    have hE := (norm_inner_le_norm x (T (y-x)) (𝕜 := ℂ)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm (y-x)) (norm_nonneg _))
    rw [hy, mul_one] at hD
    rw [hxy, one_mul] at hE
    have hyb : ‖inner ℂ y (T y)‖ ≤ b + ‖T‖/2 := by
      rw [hdiff]
      have htri := norm_add_le (inner ℂ x (T x) + inner ℂ (y-x) (T y)) (inner ℂ x (T (y-x)))
      have htri' := norm_add_le (inner ℂ x (T x)) (inner ℂ (y-x) (T y))
      linarith only [htri, htri', hD, hE, good x hx, mul_le_mul_of_nonneg_right hd.le (norm_nonneg T)]
    have hr : T.rayleighQuotient y = T.rayleighQuotient v :=
      T.rayleigh_smul v (inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hv)))
    rw [← hr, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hy]
    simpa using
      (Complex.abs_re_le_norm (inner ℂ (T y) y)).trans ((norm_inner_symm (𝕜 := ℂ) (T y) y).le.trans hyb)
  have maskNorm {L n : ℕ} (d : Fin L → Fin n → ℂ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
      opNorm (1-covMat (cdpVecs d)) =
      ‖fun i : Fin n => ((1 - (∑ l, ‖d l i‖^2) / L : ℝ) : ℂ)‖ := by
    let v := fun i : Fin n => ((1 - (∑ l, ‖d l i‖^2) / L : ℝ) : ℂ)
    have H : 1 - covMat (cdpVecs d) = Matrix.diagonal v := by
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, diag]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        dsimp [v]
        push_cast
        field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0),
          show (L : ℂ) ≠ 0 by exact_mod_cast (by omega : L ≠ 0)] <;> ring
      · simp [Matrix.sub_apply, Matrix.one_apply_ne hij, offDiag d i j hij,
          Matrix.diagonal_apply_ne _ hij]
    rw [H]
    exact Matrix.l2_opNorm_diagonal v
  have maskBad (δ : ℝ) (hδ : 0 < δ) {M : ℝ} {ν : Measure ℂ} (ha : IsAdmissible ν M)
      (hm2 : ∫ z, ‖z‖^2 ∂ν = 1) {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) :
      (cdpModel ν L n).real {d | δ < opNorm (1-covMat (cdpVecs d))} ≤
      n * (2 * Real.exp (-(L*δ)^2 / (2 * (L • ((‖M^2‖₊ / 2)^2) : NNReal)) )) := by
    letI : IsProbabilityMeasure ν := ha.1
    letI : IsProbabilityMeasure (cdpModel ν L n) := by unfold cdpModel; infer_instance
    let X := fun (j : Fin n) (d : Fin L → Fin n → ℂ) => ∑ l, (‖d l j‖^2-1)
    let B := fun j : Fin n => {d | (L:ℝ)*δ ≤ X j d} ∪ {d | (L:ℝ)*δ ≤ -X j d}
    have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
    have inc : {d | δ < opNorm (1-covMat (cdpVecs d))} ⊆ ⋃ j, B j := by
      intro d hd
      by_contra h
      change δ < opNorm (1-covMat (cdpVecs d)) at hd
      apply hd.not_ge
      rw [maskNorm d hn hL, pi_norm_le_iff_of_nonneg hδ.le]
      intro j
      have hj := fun hj => h (Set.mem_iUnion.mpr ⟨j,hj⟩)
      change ¬ ((L:ℝ)*δ ≤ X j d ∨ (L:ℝ)*δ ≤ -X j d) at hj
      simp only [not_or, not_le, X, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hj
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · have := (div_le_iff₀ hL').2 (show ∑ l, ‖d l j‖^2 ≤ (1+δ)*L by linarith only [hj.1])
        linarith only [this]
      · have := (le_div_iff₀ hL').2 (show (1-δ)*L ≤ ∑ l, ‖d l j‖^2 by linarith only [hj.2])
        linarith only [this]
    apply (measureReal_mono inc).trans
    apply (measureReal_iUnion_fintype_le B).trans
    let t := Real.exp (-(L*δ)^2 / (2 * (L • ((‖M^2‖₊ / 2)^2) : NNReal)))
    calc
      _ ≤ ∑ j : Fin n, (2*t) := by
        apply Finset.sum_le_sum
        intro j _
        apply (measureReal_union_le _ _).trans
        have hsub := maskSum ha hm2 L n j
        have hp : 0 ≤ (L:ℝ)*δ := by positivity
        have h1 : (cdpModel ν L n).real {d | (L:ℝ)*δ ≤ X j d} ≤ t := hsub.measure_ge_le hp
        have h2 : (cdpModel ν L n).real {d | (L:ℝ)*δ ≤ -X j d} ≤ t := hsub.neg.measure_ge_le hp
        linarith only [h1,h2]
      _ = _ := by simp [t, nsmul_eq_mul]
  have gaussBad (b : ℝ) (hb : 0 < b) (hb1 : b < 1) {n m : ℕ} (hm' : 1 ≤ m) :
      (gaussModel m n).real {A | 2*b < opNorm (1 - covMat (rows A))} ≤
        (9 ^ Module.finrank ℝ (Sig n) : ℝ) *
        (2*Real.exp (-(min ((1+b)-1-Real.log (1+b)) ((1-b)-1-Real.log (1-b)))*m)) := by
    classical
    letI : IsProbabilityMeasure (cnGauss n) := by unfold cnGauss; infer_instance
    letI : IsProbabilityMeasure (gaussModel m n) := by unfold gaussModel; infer_instance
    obtain ⟨s, hcard, hu, hc⟩ := unitNet n
    let X := fun (x : Sig n) (A : Fin m → Fin n → ℂ) => ∑ r, ‖inner ℂ (rows A r) x‖^2
    let B := fun x : s => {A | m*(1+b) ≤ X x A} ∪ {A | X x A ≤ m*(1-b)}
    have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm'
    have inc : {A | 2*b < opNorm (1-covMat (rows A))} ⊆ ⋃ x, B x := by
      intro A hA
      by_contra h
      change 2*b < opNorm (1-covMat (rows A)) at hA
      apply hA.not_ge
      let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - covMat (rows A))
      have hT : T.IsSymmetric := by
        apply Matrix.isHermitian_iff_isSymmetric.mp
        apply Matrix.isHermitian_one.sub
        simp [Matrix.IsHermitian, covMat, Matrix.conjTranspose_sum, Matrix.conjTranspose_vecMulVec]
      apply netNorm T hT s hu hc hb.le
      · intro x hx
        have hB : ¬ (m*(1+b) ≤ X x A ∨ X x A ≤ m*(1-b)) :=
          fun hf => h (Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hf⟩)
        simp only [not_or, not_le] at hB
        have act : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - covMat (rows A)) x =
            x - Matrix.toEuclideanCLM (𝕜 := ℂ) (covMat (rows A)) x := by simp
        dsimp only [T]
        rw [act, inner_sub_right, inner_self_eq_norm_sq_to_K, hu x hx, energy]
        simp only [Fintype.card_fin, map_one, one_pow]
        change ‖(1:ℂ) - ((1 / (m:ℝ) * X x A : ℝ):ℂ)‖ ≤ b
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have h1 := (div_lt_iff₀ hmpos).mpr (show X x A < (1+b)*m by linarith only [hB.1])
        have h2 := (lt_div_iff₀ hmpos).mpr (show (1-b)*m < X x A by linarith only [hB.2])
        constructor <;> linarith only [h1,h2,show 1 / (m:ℝ) * X x A = X x A / m by ring]
    let g := min ((1+b)-1-Real.log (1+b)) ((1-b)-1-Real.log (1-b))
    apply (measureReal_mono inc).trans
    apply (measureReal_iUnion_fintype_le B).trans
    calc
      _ ≤ ∑ _x : s, 2*Real.exp (-g*m) := by
        apply Finset.sum_le_sum
        intro x _
        apply (measureReal_union_le _ _).trans
        obtain ⟨_,_,rfl,hup,_⟩ := fixedTail (m := m) x.val (hu _ x.property) (1+b) (by linarith only [hb,hb1]) (by linarith only [hb])
        obtain ⟨_,_,rfl,_,hlo⟩ := fixedTail (m := m) x.val (hu _ x.property) (1-b) (by linarith only [hb,hb1]) (by linarith only [hb])
        have h1 := hup (by linarith only [hb])
        have h2 := hlo (by linarith only [hb])
        have u : Real.exp (-((1+b)-1-Real.log (1+b))*m) ≤ Real.exp (-g*m) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hmpos.le
        have v : Real.exp (-((1-b)-1-Real.log (1-b))*m) ≤ Real.exp (-g*m) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hmpos.le
        exact (add_le_add (h1.trans u) (h2.trans v)).trans (by ring_nf; rfl)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  constructor
  case right =>
    intro δ hδ M
    let K := |M|+1
    have hK : 0 < K := by dsimp [K]; positivity
    let V : ℝ := (((‖K^2‖₊ / 2)^2 : NNReal) : ℝ)
    have hV : 0 < V := by
      simp [V, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg K)]
      positivity
    let c := 8*V / (δ^2 * (Real.log 2)^2)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨c, by dsimp [c]; positivity, ?_⟩
    intro ν ha hmean n L hn hL hsize
    letI : IsProbabilityMeasure ν := ha.1
    letI : IsProbabilityMeasure (cdpModel ν L n) := by unfold cdpModel; infer_instance
    rcases eq_or_lt_of_le hn with hn1 | hn2
    · subst n
      simpa using (prob_le_one (μ := cdpModel ν L 1) (s := _))
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
    have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
    have hn0 : 0 < (n:ℝ) := by linarith
    have hlog' : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
    have hcmp : 8*V*Real.log n ≤ L*δ^2 := by
      have hsize' : 8*V*(Real.log n)^3 ≤ L*(δ^2*(Real.log 2)^2) := by
        apply (div_le_iff₀ (by positivity : 0 < δ^2*(Real.log 2)^2)).mp
        calc
          _ = c * (Real.log n)^3 := by dsimp [c]; ring
          _ ≤ _ := hsize
      have hl := pow_le_pow_left₀ hlog.le hlog' 2
      apply le_of_mul_le_mul_right (a := (Real.log 2)^2) _ (by positivity)
      linarith only [hsize', mul_nonneg (show 0 ≤ 8*V*Real.log n by positivity) (sub_nonneg.mpr hl)]
    have haK : IsAdmissible ν K := ⟨ha.1,ha.2.1,ha.2.2.1.mono (fun z hz => hz.trans
      (by dsimp [K]; linarith [le_abs_self M])),ha.2.2.2⟩
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
    apply (measureReal_mono (s₂ := {d | δ < opNorm (1-covMat (cdpVecs d))}) ?_).trans
    · apply (maskBad δ hδ haK hmean hn hL).trans
      have he : -(L*δ)^2 / (2 * (L • ((‖K^2‖₊ / 2)^2) : NNReal)) ≤ -4 * Real.log n := by
        change _ / (2 * ((L • ((‖K^2‖₊ / 2)^2) : NNReal) : ℝ)) ≤ _
        rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
        change _ / (2 * (L*V)) ≤ _
        apply (div_le_iff₀ (by positivity)).2
        linarith only [mul_le_mul_of_nonneg_left hcmp hL'.le]
      calc
        _ ≤ n*(2*Real.exp (-4*Real.log n)) := by gcongr
        _ = n*(2*((n:ℝ)^4)⁻¹) := by
          rw [show -4*Real.log n = -(4*Real.log n) by ring, Real.exp_neg,
            show Real.exp (4*Real.log n) = (n:ℝ)^4 by
              simpa [Real.exp_log hn0] using Real.exp_nat_mul (Real.log n) 4]
        _ ≤ _ := by
          field_simp [show (n:ℝ) ≠ 0 by linarith]
          nlinarith [sq_nonneg ((n:ℝ)-2)]
    · intro d hd
      change δ < opNorm (1-covMat (cdpVecs d))
      by_contra! hgood
      exact hd ⟨hgood, fun h => by simpa using energyBounds (cdpVecs d) δ hgood h⟩
  case left =>
    intro δ hδ
    let b := min (δ/2) (1/2)
    have hb : 0 < b := lt_min (by positivity) (by norm_num)
    have hb1 : b < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hbd : 2*b ≤ δ := by dsimp [b]; linarith only [min_le_left (δ/2) (1/2 : ℝ)]
    let g := min ((1+b)-1-Real.log (1+b)) ((1-b)-1-Real.log (1-b))
    have hg : 0 < g := by
      apply lt_min <;> apply sub_pos.mpr <;> apply Real.log_lt_sub_one_of_pos <;> linarith only [hb,hb1]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
    let D := 4 * Real.log 9 / g
    have hD : 0 < D := by dsimp [D]; positivity
    let γ := min (g/2) (Real.log 2 / D)
    have hγ : 0 < γ := lt_min (by positivity) (by positivity)
    refine ⟨D / Real.log 2, γ, by positivity, hγ, ?_⟩
    intro n m hn hm hsize
    letI : IsProbabilityMeasure (cnGauss n) := by unfold cnGauss; infer_instance
    letI : IsProbabilityMeasure (gaussModel m n) := by unfold gaussModel; infer_instance
    by_cases hlarge : D*n ≤ m
    · apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
      apply (measureReal_mono (s₂ := {A | 2*b < opNorm (1-covMat (rows A))}) ?_).trans
      · apply (gaussBad b hb hb1 hm).trans
        have dim : Module.finrank ℝ (Sig n) = 2*n := by
          rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
          simp [Sig]
        have hmg : 4 * Real.log 9 * n ≤ m*g := by
          apply (div_le_iff₀ hg).mp
          calc
            _ = D*n := by dsimp [D]; ring
            _ ≤ _ := hlarge
        have hg2 := mul_le_mul_of_nonneg_right (min_le_left (g/2) (Real.log 2 / D)) (Nat.cast_nonneg (α := ℝ) m)
        have hh : (↑(2*n) : ℝ)*Real.log 9 - g*m ≤ -γ*m := by
          dsimp [γ]
          push_cast
          linarith only [hmg,hg2]
        have hp : (9:ℝ)^(2*n) = Real.exp ((↑(2*n) : ℝ)*Real.log 9) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [dim, hp]
        change _ * (2 * Real.exp (-g*m)) ≤ _
        calc
          _ = 2*Real.exp ((↑(2*n):ℝ)*Real.log 9 - g*m) := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf
          _ ≤ _ := by gcongr
      · intro A hA
        change 2*b < opNorm (1-covMat (rows A))
        by_contra! hno
        have hd := hno.trans hbd
        exact hA ⟨hd, fun h => by simpa using energyBounds (rows A) δ hd h⟩
    · have hn1 : n = 1 := by
        by_contra hne
        have hn2 : 2 ≤ n := by omega
        have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
        have hDn : D / Real.log 2 * n * Real.log 2 = D*n := by rw [mul_right_comm, div_mul_cancel₀ _ h2.ne']
        apply hlarge
        rw [← hDn]
        exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hsize
      subst n
      have hmD : (m:ℝ) ≤ D := by simpa using (le_of_not_ge hlarge)
      have hγD : γ*D ≤ Real.log 2 := (le_div_iff₀ hD).mp (min_le_right _ _)
      have hh : γ*m ≤ Real.log 2 := (mul_le_mul_of_nonneg_left hmD hγ.le).trans hγD
      apply prob_le_one.trans
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (γ*m) ≤ 2 := (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (by norm_num))
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, one_le_div₀ (Real.exp_pos _)]
      exact he

end WirtingerFlow
