-- Prove2me | solution 1 for IncoherentPurity.Adaptive.squared_likelihood_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:12:27.180833+00:00
-- url     : https://prove2.me/submissions/ad52e84e-642b-4bb5-a66f-21d88f2dce16

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_64.hex_db.Thm_IncoherentPurity_Adaptive_povm_second_moment

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-! ## Matrix facts -/

lemma aux_sl_herm_comb {d n : ℕ} (B : Fin n → Op d) (hB : ∀ i, (B i).IsHermitian) (c : Fin n → ℝ) :
    (∑ i, c i • B i).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [conjTranspose_smul, (hB i).eq, star_trivial]

lemma aux_sl_herm {d : ℕ} (E : Encoding d) (u : Vec (gaussDim d)) : (perturbation E u).IsHermitian :=
  aux_sl_herm_comb _ E.hermitian u

lemma aux_sl_tr_pert {d : ℕ} (E : Encoding d) (u : Vec (gaussDim d)) : (perturbation E u).trace = 0 := by
  simp [perturbation, trace_sum, trace_smul, E.traceless]

/-- `re tr((∑ cᵢBᵢ) M) = ∑ cᵢ re tr(Bᵢ M)`. -/
lemma aux_sl_re_tr_comb_mul {d n : ℕ} (B : Fin n → Op d) (c : Fin n → ℝ) (M : Op d) :
    ((∑ i, c i • B i) * M).trace.re = ∑ i, c i * (B i * M).trace.re := by
  rw [Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul]

lemma aux_sl_re_tr_mul_comb {d n : ℕ} (B : Fin n → Op d) (c : Fin n → ℝ) (M : Op d) :
    (M * ∑ i, c i • B i).trace.re = ∑ i, c i * (B i * M).trace.re := by
  rw [trace_mul_comm, aux_sl_re_tr_comb_mul]

lemma aux_sl_tr_sq {d : ℕ} (E : Encoding d) (u : Vec (gaussDim d)) :
    (perturbation E u * perturbation E u).trace.re = normSq u := by
  unfold perturbation
  rw [aux_sl_re_tr_comb_mul]
  unfold normSq dot
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [aux_sl_re_tr_mul_comb]
  simp_rw [E.orthonormal]
  simp

lemma aux_sl_trsq_le {d : ℕ} (M : Op d) (hM : M.PosSemidef) :
    (M * M).trace.re ≤ (M.trace.re) ^ 2 := by
  have hH := hM.isHermitian
  have hdiag : ∀ i, (M i i).im = 0 := fun i => by
    have := hH.apply i i
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have hent : ∀ i j, Complex.normSq (M i j) ≤ (M i i).re * (M j j).re := by
    intro i j
    have h2 := (hM.submatrix ![i, j]).det_nonneg
    rw [det_fin_two] at h2
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [Complex.nonneg_iff] at h2
    have hji : M j i = star (M i j) := (hH.apply j i).symm
    rw [hji] at h2
    have := h2.1
    simp only [Complex.sub_re, Complex.mul_re, hdiag, mul_zero, sub_zero, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at this
    rw [Complex.normSq_apply]
    linarith
  have htr : (M * M).trace.re = ∑ i, ∑ j, Complex.normSq (M i j) := by
    simp only [trace, diag, mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [← hH.apply i j]
    simp [Complex.normSq_apply, Complex.mul_re]
  rw [htr, sq, trace, Complex.re_sum, Finset.sum_mul_sum]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by simpa [diag] using hent i j))

lemma aux_sl_bessel {d : ℕ} (E : Encoding d) (M : Op d) (hM : M.IsHermitian) :
    ∑ i, ((E.basis i * M).trace.re) ^ 2 ≤ (M * M).trace.re := by
  set c : Fin (gaussDim d) → ℝ := fun i => (E.basis i * M).trace.re
  set S := ∑ i, c i • E.basis i
  have hS : S.IsHermitian := aux_sl_herm_comb _ E.hermitian c
  have hR : (M - S).IsHermitian := hM.sub hS
  have h0 : 0 ≤ ((M - S) * (M - S)).trace.re := by
    have := (posSemidef_conjTranspose_mul_self (M - S)).trace_nonneg
    rw [hR.eq] at this
    exact (Complex.nonneg_iff.1 this).1
  have hSM : (S * M).trace.re = ∑ i, c i ^ 2 := by
    rw [aux_sl_re_tr_comb_mul]; simp [c, sq]
  have hMS : (M * S).trace.re = ∑ i, c i ^ 2 := by
    rw [aux_sl_re_tr_mul_comb]; simp [c, sq]
  have hSS : (S * S).trace.re = ∑ i, c i ^ 2 := by
    rw [aux_sl_re_tr_comb_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [aux_sl_re_tr_mul_comb]
    simp_rw [E.orthonormal]
    simp [sq]
  have : ((M - S) * (M - S)).trace.re = (M * M).trace.re - (M * S).trace.re - (S * M).trace.re +
      (S * S).trace.re := by
    rw [sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub]
    simp only [Complex.sub_re]; ring
  rw [this, hSM, hMS, hSS] at h0
  linarith

lemma aux_sl_w_le {d : ℕ} (E : Encoding d) (u : Vec (gaussDim d)) :
    normSq (fun i => (E.basis i * (perturbation E u * perturbation E u)).trace.re) ≤ (normSq u) ^ 2 := by
  set H := perturbation E u
  have hH : H.IsHermitian := aux_sl_herm E u
  have hHH : (H * H).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self H
    rwa [hH.eq] at this
  calc normSq (fun i => (E.basis i * (H * H)).trace.re)
      = ∑ i, ((E.basis i * (H * H)).trace.re) ^ 2 := by simp [normSq, dot, sq]
    _ ≤ ((H * H) * (H * H)).trace.re := aux_sl_bessel E _ hHH.isHermitian
    _ ≤ ((H * H).trace.re) ^ 2 := aux_sl_trsq_le _ hHH
    _ = (normSq u) ^ 2 := by rw [aux_sl_tr_sq]

lemma aux_sl_z_le {d : ℕ} (E : Encoding d) (z : Vec (gaussDim d))
    (hz : ((1 : Op d) + perturbation E z).PosSemidef) : normSq z ≤ (d : ℝ) ^ 2 := by
  have h := aux_sl_trsq_le _ hz
  have e1 : ((1 : Op d) + perturbation E z).trace.re = d := by
    rw [trace_add, aux_sl_tr_pert]; simp
  have e2 : (((1 : Op d) + perturbation E z) * ((1 : Op d) + perturbation E z)).trace.re = d + normSq z := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, trace_add, trace_add, trace_add,
      aux_sl_tr_pert]
    simp only [Complex.add_re, aux_sl_tr_sq]
    simp
  rw [e1, e2] at h
  have : (0 : ℝ) ≤ d := by positivity
  nlinarith

/-! ## Gaussian integrals -/

lemma aux_sl_N01_int_iff (f : ℝ → ℝ) :
    Integrable f (gaussianReal 0 1) ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ (fun _ => by simp [gaussianPDF]))]
  refine integrable_congr (ae_of_all _ (fun x => ?_))
  simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]

lemma aux_sl_quadexp (a : ℝ) (ha : a < 1/2) :
    Integrable (fun t : ℝ => Real.exp (a * t^2)) (gaussianReal 0 1) ∧
    ∫ t, Real.exp (a * t^2) ∂gaussianReal 0 1 = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1/2 - a)) := by
  have hb : 0 < 1/2 - a := by linarith
  have e : ∀ t : ℝ, gaussianPDFReal 0 1 t * Real.exp (a * t^2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2 - a) * t^2) := by
    intro t
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  refine ⟨?_, ?_⟩
  · rw [aux_sl_N01_int_iff]
    simp_rw [e]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian]

lemma aux_sl_quadexp_le (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1/4) :
    ∫ t, Real.exp (a * t^2) ∂gaussianReal 0 1 ≤ Real.exp (2 * a) := by
  rw [(aux_sl_quadexp a (by linarith)).2]
  have hb : 0 < 1/2 - a := by linarith
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1/2 - a)) = Real.sqrt (1 / (1 - 2*a)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [h2, Real.sqrt_le_left (by positivity)]
  rw [← Real.exp_nat_mul, div_le_iff₀ (by linarith)]
  have := Real.add_one_le_exp (4 * a)
  push_cast
  rw [show (2:ℝ) * (2 * a) = 4 * a by ring]
  have h3 : 0 ≤ 1 - 2 * a := by linarith
  nlinarith [mul_le_mul_of_nonneg_right this h3]

lemma aux_sl_prior_map {n : ℕ} (v : ℝ) (hv : 0 ≤ v) :
    gaussianPrior n v = (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x => fun i => Real.sqrt v * x i) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have : ((fun x : EuclideanSpace ℝ (Fin n) => fun i => Real.sqrt v * x i) ∘ WithLp.toLp 2) =
      fun (ξ : Fin n → ℝ) i => Real.sqrt v * ξ i := rfl
  rw [this, Measure.pi_map_pi (fun _ => by fun_prop)]
  unfold gaussianPrior
  congr 1; funext i
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext; simp [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]

lemma aux_sl_linexp {n : ℕ} (v : ℝ) (hv : 0 ≤ v) (K : Vec n) (c : ℝ) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (c * dot K θ)) ∂gaussianPrior n v =
      ENNReal.ofReal (Real.exp (v * c^2 * normSq K / 2)) := by
  have hf : ∀ k, Integrable (fun t : ℝ => Real.exp (c * K k * t)) (gaussianReal 0 (Real.toNNReal v)) := by
    intro k
    have h := (mgf_pos_iff (X := id) (μ := gaussianReal 0 (Real.toNNReal v)) (t := c * K k)).1 (by
      rw [mgf_id_gaussianReal]; exact Real.exp_pos _)
    simpa using h
  have e : ∀ θ : Vec n, Real.exp (c * dot K θ) = ∏ k, Real.exp (c * K k * θ k) := by
    intro θ; rw [← Real.exp_sum]; congr 1; simp [dot, Finset.mul_sum, mul_assoc]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · unfold gaussianPrior
    rw [integral_fintype_prod_eq_prod (f := fun k t => Real.exp (c * K k * t))]
    congr 1
    have : ∀ k, ∫ t, Real.exp (c * K k * t) ∂gaussianReal 0 (Real.toNNReal v) =
        Real.exp (v * (c * K k)^2 / 2) := by
      intro k
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := Real.toNNReal v)) (c * K k)
      simp only [mgf, id] at this
      rw [this, Real.coe_toNNReal _ hv]; congr 1; ring
    simp_rw [this, ← Real.exp_sum]
    congr 1
    simp [normSq, dot, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  · unfold gaussianPrior; exact Integrable.fintype_prod hf
  · exact ae_of_all _ (fun θ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))

open scoped RealInnerProductSpace in
lemma aux_sl_quad {n : ℕ} (v : ℝ) (hv : 0 ≤ v) (z : ℕ → Vec n) (T : Finset ℕ) (Λ : ℝ)
    (hΛ : ∀ u : Vec n, ∑ i ∈ T, (dot (z i) u)^2 ≤ Λ * normSq u) (hsm : 4 * v * Λ ≤ 1/2) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (2 * ∑ i ∈ T, (dot (z i) θ)^2)) ∂gaussianPrior n v ≤
      ENNReal.ofReal (Real.exp (4 * v * ∑ i ∈ T, normSq (z i))) := by
  let z' : ℕ → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (z i)
  have hin : ∀ (a : Vec n) (x : EuclideanSpace ℝ (Fin n)), dot a x.ofLp = ⟪WithLp.toLp 2 a, x⟫ := by
    intro a x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dot, dotProduct, mul_comm]
  let Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i ∈ T, (innerₛₗ ℝ (z' i)).smulRight (z' i)
  have hQapp : ∀ x, Q x = ∑ i ∈ T, ⟪z' i, x⟫ • z' i := by
    intro x; simp [Q, LinearMap.sum_apply]
  have hQx : ∀ x y, ⟪x, Q y⟫ = ∑ i ∈ T, ⟪z' i, x⟫ * ⟪z' i, y⟫ := by
    intro x y
    rw [hQapp, inner_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_right, real_inner_comm x (z' i)]; ring
  have hQsym : Q.IsSymmetric := by
    intro x y
    rw [real_inner_comm y (Q x), hQx, hQx]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set b := hQsym.eigenvectorBasis hn
  set lam := hQsym.eigenvalues hn
  have hb : ∀ k, Q (b k) = lam k • b k := fun k => by
    exact hQsym.apply_eigenvectorBasis hn k
  have hlam : ∀ k, lam k = ∑ i ∈ T, ⟪z' i, b k⟫ ^ 2 := by
    intro k
    have h1 := hQx (b k) (b k)
    rw [hb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k] at h1
    simp only [one_pow, mul_one] at h1
    rw [h1]; simp [sq]
  have hexp : ∀ x, ∑ i ∈ T, ⟪z' i, x⟫ ^ 2 = ∑ k, lam k * ⟪b k, x⟫ ^ 2 := by
    intro x
    have h1 := hQx x x
    have h2 : Q x = ∑ k, (⟪b k, x⟫ * lam k) • b k := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smul, hb, smul_smul]
    rw [h2, inner_sum] at h1
    simp_rw [real_inner_smul_right] at h1
    rw [show ∑ i ∈ T, ⟪z' i, x⟫ ^ 2 = ∑ i ∈ T, ⟪z' i, x⟫ * ⟪z' i, x⟫ by simp [sq], ← h1]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [real_inner_comm]; ring
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => by rw [hlam]; positivity
  have hlamΛ : ∀ k, lam k ≤ Λ := by
    intro k
    have h := hΛ (b k).ofLp
    have hnorm : normSq (b k).ofLp = 1 := by
      rw [normSq, hin, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
    simp only [hin, hnorm, mul_one] at h
    rw [hlam]; simpa [z'] using h
  have hsum : ∑ k, lam k = ∑ i ∈ T, normSq (z i) := by
    simp_rw [hlam]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [b.sum_sq_inner_left, ← real_inner_self_eq_norm_sq, ← hin]
    rfl
  -- the integral
  rw [aux_sl_prior_map v hv, lintegral_map (by unfold dot; fun_prop) (by fun_prop)]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (Real.exp (2 * ∑ i ∈ T, (dot (z i) (fun j => Real.sqrt v * x j))^2)) =
      (fun w : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (∏ k, Real.exp (2 * v * lam k * (w k)^2)))
        (b.repr x) := by
    intro x
    simp only
    congr 1
    rw [← Real.exp_sum]
    congr 1
    have : ∀ i, dot (z i) (fun j => Real.sqrt v * x j) = Real.sqrt v * ⟪z' i, x⟫ := by
      intro i; rw [← hin]; simp only [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [this, mul_pow, Real.sq_sqrt hv, ← Finset.mul_sum, hexp, OrthonormalBasis.repr_apply_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  simp_rw [hpt]
  rw [← lintegral_map (f := fun w : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (∏ k, Real.exp (2 * v * lam k * (w k)^2))) (by fun_prop) b.repr.continuous.measurable,
    stdGaussian_map b.repr, ← map_pi_eq_stdGaussian,
    lintegral_map (by fun_prop) (by fun_prop)]
  have hint : ∀ k, Integrable (fun t : ℝ => Real.exp (2 * v * lam k * t^2)) (gaussianReal 0 1) :=
    fun k => (aux_sl_quadexp _ (by nlinarith [hlamΛ k, hlam0 k])).1
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ (fun _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)))]
  rw [integral_fintype_prod_eq_prod (f := fun k t => Real.exp (2 * v * lam k * t^2))]
  apply ENNReal.ofReal_le_ofReal
  calc ∏ k, ∫ t, Real.exp (2 * v * lam k * t^2) ∂gaussianReal 0 1
      ≤ ∏ k, Real.exp (2 * (2 * v * lam k)) :=
        Finset.prod_le_prod (fun k _ => integral_nonneg (fun _ => (Real.exp_pos _).le))
          (fun k _ => aux_sl_quadexp_le _ (by have := hlam0 k; positivity)
            (by nlinarith [hlamΛ k, hlam0 k]))
    _ = Real.exp (4 * v * ∑ i ∈ T, normSq (z i)) := by
        rw [← Real.exp_sum, ← hsum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun _ _ => by ring)

/-! ## Main bound -/

lemma aux_sl_one_add_sq_le (y : ℝ) : (1 + y) ^ 2 ≤ Real.exp (2 * y + y ^ 2) := by
  have := Real.add_one_le_exp ((1 + y) ^ 2 - 1)
  have e : (1 + y) ^ 2 - 1 = 2 * y + y ^ 2 := by ring
  rw [e] at this; linarith

lemma aux_sl_amgm (A B l : ℝ) (hl : 0 < l) : A * B ≤ (l * A ^ 2 + B ^ 2 / l) / 2 := by
  have h := sq_nonneg (l * A - B)
  have : l * A ^ 2 + B ^ 2 / l = (l ^ 2 * A ^ 2 + B ^ 2) / l := by field_simp
  rw [this, div_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma aux_sl_opbound {d : ℕ} (E : Encoding d) (κ : ℝ) (hκ : 0 ≤ κ) (T : Finset ℕ)
    (z : ℕ → Vec (gaussDim d)) (hz : ∀ i ∈ T, ((1 : Op d) + perturbation E (z i)).PosSemidef)
    (hK : normSq (∑ i ∈ T, z i) ≤ κ ^ 2) (u : Vec (gaussDim d)) :
    ∑ i ∈ T, (dot (z i) u) ^ 2 ≤ (d * (T.card + κ)) * normSq u := by
  set w : Vec (gaussDim d) := fun l => (E.basis l * (perturbation E u * perturbation E u)).trace.re
  have hu0 : 0 ≤ normSq u := by unfold normSq dot; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have h1 : ∀ i ∈ T, (dot (z i) u) ^ 2 ≤ d * (normSq u + dot w (z i)) := by
    intro i hi
    have := povm_second_moment E u (z i) (hz i hi)
    have hc : dot (z i) u = dot u (z i) := by unfold dot; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hc]; exact this
  have h2 : ∑ i ∈ T, dot w (z i) = dot w (∑ i ∈ T, z i) := by
    unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_apply, Finset.mul_sum]
  have hwK : dot w (∑ i ∈ T, z i) ≤ normSq u * κ := by
    have hcs : (dot w (∑ i ∈ T, z i)) ^ 2 ≤ normSq w * normSq (∑ i ∈ T, z i) := by
      unfold dot normSq dot
      simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (∑ i ∈ T, z i)
    have hw := aux_sl_w_le E u
    have hK0 : 0 ≤ normSq (∑ i ∈ T, z i) := by
      unfold normSq dot; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hw0 : 0 ≤ normSq w := by unfold normSq dot; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have h3 : (dot w (∑ i ∈ T, z i)) ^ 2 ≤ (normSq u * κ) ^ 2 := by
      calc _ ≤ normSq w * normSq (∑ i ∈ T, z i) := hcs
        _ ≤ (normSq u) ^ 2 * κ ^ 2 := mul_le_mul hw hK hK0 (by positivity)
        _ = (normSq u * κ) ^ 2 := by ring
    have h4 : 0 ≤ normSq u * κ := mul_nonneg hu0 hκ
    nlinarith [sq_nonneg (dot w (∑ i ∈ T, z i) + normSq u * κ)]
  calc ∑ i ∈ T, (dot (z i) u) ^ 2 ≤ ∑ i ∈ T, d * (normSq u + dot w (z i)) := Finset.sum_le_sum h1
    _ = d * (T.card * normSq u + dot w (∑ i ∈ T, z i)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, h2]; simp
    _ ≤ d * (T.card * normSq u + normSq u * κ) := by gcongr
    _ = (d * (T.card + κ)) * normSq u := by ring

theorem solution {d : ℕ} (hd : 0 < d) (E : Encoding d) (v κ : ℝ) (hv : 0 < v)
    (hκ : 0 ≤ κ) (T : Finset ℕ) (z : ℕ → Vec (gaussDim d))
    (hz : ∀ i ∈ T, ((1 : Op d) + perturbation E (z i)).PosSemidef)
    (hK : normSq (∑ i ∈ T, z i) ≤ κ ^ 2) (hsmall : 8 * v * d * (T.card + κ) ≤ 1) :
  ∫ θ, (∏ i ∈ T, (1 + dot (z i) θ)) ^ 2 ∂gaussianPrior (gaussDim d) v ≤
    Real.exp (4 * v * κ ^ 2 + 2 * v * (d : ℝ) ^ 2 * T.card) := by
  clear hd
  set K := ∑ i ∈ T, z i
  set l := Real.exp (2 * v * (d : ℝ) ^ 2 * T.card - 4 * v * κ ^ 2) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hsm : 4 * v * (d * (T.card + κ)) ≤ 1/2 := by nlinarith
  have hQ := aux_sl_quad v hv.le z T _ (aux_sl_opbound E κ hκ T z hz hK) hsm
  have hL := aux_sl_linexp (n := gaussDim d) v hv.le K 4
  have hdotK : ∀ θ, ∑ i ∈ T, dot (z i) θ = dot K θ := by
    intro θ; unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Finset.sum_mul]; congr 1; simp [K, Finset.sum_apply]
  have hpt : ∀ θ : Vec (gaussDim d), (∏ i ∈ T, (1 + dot (z i) θ)) ^ 2 ≤
      l / 2 * Real.exp (4 * dot K θ) + 1 / (2 * l) * Real.exp (2 * ∑ i ∈ T, (dot (z i) θ) ^ 2) := by
    intro θ
    calc (∏ i ∈ T, (1 + dot (z i) θ)) ^ 2 = ∏ i ∈ T, (1 + dot (z i) θ) ^ 2 := by rw [Finset.prod_pow]
      _ ≤ ∏ i ∈ T, Real.exp (2 * dot (z i) θ + (dot (z i) θ) ^ 2) :=
          Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => aux_sl_one_add_sq_le _)
      _ = Real.exp (2 * dot K θ) * Real.exp (∑ i ∈ T, (dot (z i) θ) ^ 2) := by
          rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_add_distrib, ← Finset.mul_sum, hdotK]
      _ ≤ (l * (Real.exp (2 * dot K θ)) ^ 2 + (Real.exp (∑ i ∈ T, (dot (z i) θ) ^ 2)) ^ 2 / l) / 2 :=
          aux_sl_amgm _ _ _ hl0
      _ = _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast
          rw [show (2:ℝ) * (2 * dot K θ) = 4 * dot K θ by ring]
          field_simp
  have hFm : Measurable (fun θ : Vec (gaussDim d) => (∏ i ∈ T, (1 + dot (z i) θ)) ^ 2) := by
    unfold dot; fun_prop
  have hlint : ∫⁻ θ, ENNReal.ofReal ((∏ i ∈ T, (1 + dot (z i) θ)) ^ 2) ∂gaussianPrior (gaussDim d) v ≤
      ENNReal.ofReal (Real.exp (4 * v * κ ^ 2 + 2 * v * (d : ℝ) ^ 2 * T.card)) := by
    calc _ ≤ ∫⁻ θ, (ENNReal.ofReal (l / 2) * ENNReal.ofReal (Real.exp (4 * dot K θ)) +
          ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal (Real.exp (2 * ∑ i ∈ T, (dot (z i) θ) ^ 2)))
          ∂gaussianPrior (gaussDim d) v := by
          refine lintegral_mono (fun θ => ?_)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt θ)
      _ = ENNReal.ofReal (l / 2) * ∫⁻ θ, ENNReal.ofReal (Real.exp (4 * dot K θ)) ∂gaussianPrior (gaussDim d) v +
          ENNReal.ofReal (1 / (2 * l)) * ∫⁻ θ, ENNReal.ofReal (Real.exp (2 * ∑ i ∈ T, (dot (z i) θ) ^ 2))
            ∂gaussianPrior (gaussDim d) v := by
          rw [lintegral_add_left (by unfold dot; fun_prop), lintegral_const_mul _ (by unfold dot; fun_prop),
            lintegral_const_mul _ (by unfold dot; fun_prop)]
      _ ≤ ENNReal.ofReal (l / 2) * ENNReal.ofReal (Real.exp (8 * v * κ ^ 2)) +
          ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal (Real.exp (4 * v * ((d : ℝ) ^ 2 * T.card))) := by
          gcongr
          · rw [hL]
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.2
            nlinarith
          · refine hQ.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
            have : ∑ i ∈ T, normSq (z i) ≤ T.card * (d : ℝ) ^ 2 := by
              have := Finset.sum_le_card_nsmul T (fun i => normSq (z i)) ((d : ℝ) ^ 2)
                (fun i hi => aux_sl_z_le E (z i) (hz i hi))
              simpa using this
            nlinarith
      _ = ENNReal.ofReal (Real.exp (4 * v * κ ^ 2 + 2 * v * (d : ℝ) ^ 2 * T.card)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hl]
          have e1 : Real.exp (2 * v * (d : ℝ) ^ 2 * T.card - 4 * v * κ ^ 2) * Real.exp (8 * v * κ ^ 2) =
              Real.exp (4 * v * κ ^ 2 + 2 * v * (d : ℝ) ^ 2 * T.card) := by
            rw [← Real.exp_add]; congr 1; ring
          have e2 : Real.exp (4 * v * ((d : ℝ) ^ 2 * T.card)) =
              Real.exp (2 * v * (d : ℝ) ^ 2 * T.card - 4 * v * κ ^ 2) *
                Real.exp (4 * v * κ ^ 2 + 2 * v * (d : ℝ) ^ 2 * T.card) := by
            rw [← Real.exp_add]; congr 1; ring
          have hpos := Real.exp_pos (2 * v * (d : ℝ) ^ 2 * T.card - 4 * v * κ ^ 2)
          rw [e2, show Real.exp (2 * v * (d : ℝ) ^ 2 * T.card - 4 * v * κ ^ 2) / 2 * Real.exp (8 * v * κ ^ 2)
            = Real.exp (4 * v * κ ^ 2 + 2 * v * (d : ℝ) ^ 2 * T.card) / 2 by rw [← e1]; ring]
          field_simp; ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => sq_nonneg _)) hFm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hlint
