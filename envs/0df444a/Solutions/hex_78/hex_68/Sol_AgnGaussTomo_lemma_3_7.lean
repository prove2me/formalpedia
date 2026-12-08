-- Prove2me | solution 1 for AgnGaussTomo.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T20:59:15.403244+00:00
-- url     : https://prove2.me/submissions/ad91732e-6ff1-41cc-90de-d24bc7c3f99c

import Mathlib
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Definitions.hex_5c.hex_fe.Def_AgnGaussTomo_frobNorm
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Definitions.hex_2b.hex_bc.Def_AgnGaussTomo_IsWilliamson
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_ff.hex_3c.Thm_BosonicResources_gaussian_covariance_uncertainty
import Theorems.hex_47.hex_d9.Thm_BosonicLearn_loewner_inv_form_le

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open BosonicLearn Matrix Finset
open scoped Matrix MatrixOrder BigOperators ENNReal
/-! The overlap estimates below reuse the public proof of BosonicResources.lemma_B3.
The Williamson perturbation follows Appendix A.2.3 of Arulandu–Chen–Chen–Li–Ma. -/
namespace AgnGaussTomo
namespace Projection
noncomputable section
/-- Simultaneous diagonalization of two positive definite real quadratic forms by congruence. -/
private lemma sim_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (T : Matrix ι ι ℝ) (eig : ι → ℝ), IsUnit T ∧ (∀ i, 0 < eig i) ∧
      A = T * diagonal eig * Tᴴ ∧ B = T * Tᴴ := by
  let W := CFC.sqrt B
  have hW : W.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt B hB.isStrictlyPositive)
  have hW2 : W * W = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let H := W⁻¹ * A * W⁻¹
  have hH : H.PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B := W⁻¹)
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit))
    simpa only [hW.inv.isHermitian.eq] using h
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hs : H = U * diagonal hH.isHermitian.eigenvalues * Uᴴ := by
    have spec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using spec
  refine ⟨W * U, hH.isHermitian.eigenvalues, hW.isUnit.mul hU, hH.eigenvalues_pos, ?_, ?_⟩
  · calc A = W * H * W := by
           dsimp [H]
           rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hWd, Matrix.one_mul,
             Matrix.nonsing_inv_mul_cancel_right _ _ hWd]
         _ = _ := by
           conv_lhs => rw [hs]
           rw [Matrix.conjTranspose_mul, hW.isHermitian.eq]
           simp only [Matrix.mul_assoc]
  · rw [← hW2, Matrix.conjTranspose_mul, hW.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul]

private lemma relative_spectrum {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B T : Matrix ι ι ℝ) (eig : ι → ℝ) (hT : IsUnit T)
    (hA : A = T * diagonal eig * Tᴴ) (hB : B = T * Tᴴ) :
    (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace = ∑ i, (eig i - 1)^2 ∧
      (A+B).det = B.det * ∏ i, (eig i + 1) ∧ A.det = B.det * ∏ i, eig i ∧
      ∀ k : ℝ, (∀ i, 0 ≤ k * (eig i + 1) - 1) → (k • (A+B) - B).PosSemidef := by
  have hTd := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hT'd := (Matrix.isUnit_iff_isUnit_det Tᴴ).mp (by simpa using hT)
  have hplus : A+B = T * diagonal (fun i => eig i + 1) * Tᴴ := by
    rw [hA, hB, ← Matrix.diagonal_add, Matrix.diagonal_one, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  have hminus : A-B = T * diagonal (fun i => eig i - 1) * Tᴴ := by
    rw [hA, hB, ← Matrix.diagonal_sub, Matrix.diagonal_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hrel : B⁻¹ * (A-B) = (Tᴴ)⁻¹ * diagonal (fun i => eig i - 1) * Tᴴ := by
    rw [hminus, hB, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hTd]
  constructor
  · rw [Matrix.mul_assoc (B⁻¹ * (A-B)), hrel]
    let D := diagonal (fun i => eig i - 1)
    change ((Tᴴ)⁻¹ * D * Tᴴ * ((Tᴴ)⁻¹ * D * Tᴴ)).trace = _
    have h : (Tᴴ)⁻¹ * D * Tᴴ * ((Tᴴ)⁻¹ * D * Tᴴ) = (Tᴴ)⁻¹ * (D * D) * Tᴴ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT'd]
    rw [h, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hT'd, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]
  constructor
  · rw [hplus, hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  constructor
  · rw [hA, hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  · intro k hk
    have H := (Matrix.posSemidef_diagonal_iff.mpr hk).mul_mul_conjTranspose_same T
    have eqd : diagonal (fun i => k * (eig i + 1) - 1) =
        k • diagonal (fun i => eig i + 1) - (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [hij]
    rw [eqd, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul] at H
    rw [hplus, hB]
    exact H


/-- The determinant of the normalized midpoint of two equally voluminous covariances
has a quadratic log bound in their relative eigenvalue displacements. -/
private lemma midpoint_log_bound {ι : Type} [Fintype ι]
    (eig : ι → ℝ) (D : ℝ) (hl : ∀ i, 2/3 ≤ eig i)
    (hprod : ∏ i, eig i = 1)
    (hmid : D = ∏ i, ((eig i + 1)/2)) :
    Real.log D ≤ (3/16) * ∑ i, (eig i - 1)^2 := by
  have hpos (i : ι) : 0 < eig i := by linarith [hl i]
  let x (i : ι) := (eig i-1)^2 / (4*eig i)
  have hx0 (i : ι) : 0 ≤ x i := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hpos i).le)
  have hx1 (i : ι) : x i ≤ (3/8)*(eig i-1)^2 := by
    dsimp [x]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (hpos i))).mpr
    nlinarith [mul_nonneg (sq_nonneg (eig i-1)) (sub_nonneg.mpr (hl i))]
  have heq (i : ι) : 1 + x i = ((eig i+1)/2)^2 / eig i := by
    dsimp [x]
    field_simp [(hpos i).ne']
    ring
  have hD2 : D^2 = ∏ i, (1+x i) := by
    simp_rw [heq]
    rw [Finset.prod_div_distrib, hprod, div_one, Finset.prod_pow, hmid]
  have hlog := congrArg Real.log hD2
  rw [Real.log_pow, Real.log_prod (fun i _ => ne_of_gt (by linarith [hx0 i]))] at hlog
  have hsum : ∑ i, Real.log (1+x i) ≤ (3/8)* ∑ i, (eig i-1)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hh := Real.log_le_sub_one_of_pos (x := 1+x i) (by linarith [hx0 i])
    linarith [hx1 i]
  norm_num at hlog
  linarith

/-- A comparison of the explicit pure-state overlap with the two whitened displacements.
The normalization 2^(-d) is the common determinant in d real phase-space dimensions. -/
private lemma matrix_overlap_loss {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (z : ι → ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A.det = B.det) (hdetB : B.det = (1/2 : ℝ)^(Fintype.card ι))
    (δ : ℝ) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1/3)
    (hcov : Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace ≤ δ)
    (hvec : Real.sqrt (z ⬝ᵥ (B⁻¹ *ᵥ z)) ≤ δ) :
    1 - (1 / Real.sqrt (A+B).det * Real.exp (-(1/2) * (z ⬝ᵥ ((A+B)⁻¹ *ᵥ z)))) ≤ (3/4*δ)^2 := by
  obtain ⟨T,eig,hu,heig,ha,hb⟩ := sim_congr A B hA hB
  obtain ⟨htr,hdet,hprod,hPSD⟩ := relative_spectrum A B T eig hu ha hb
  rw [htr] at hcov
  have hq0 : 0 ≤ ∑ i, (eig i-1)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : ∑ i, (eig i-1)^2 ≤ δ^2 := by
    nlinarith [Real.sq_sqrt hq0, mul_self_le_mul_self (Real.sqrt_nonneg _) hcov]
  have hl (i : ι) : 2/3 ≤ eig i := by
    have hm : (eig i - 1)^2 ≤ ∑ j, (eig j - 1)^2 :=
      Finset.single_le_sum (f := fun j => (eig j-1)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hd := mul_self_le_mul_self hd0 hd1
    nlinarith [sq_nonneg (eig i - 2/3)]
  have hB0 := hB.det_pos
  have hprod1 : ∏ i, eig i = 1 := by
    rw [hAB] at hprod
    exact (mul_right_inj' hB0.ne').mp (by simpa using hprod.symm : B.det * ∏ i, eig i = B.det * 1)
  have hmid : (A+B).det = ∏ i, ((eig i + 1)/2) := by
    rw [hdet, hdetB, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  have hD := (hA.add hB).det_pos
  have hlog := midpoint_log_bound eig _ hl hprod1 hmid
  have hbound := BosonicLearn.loewner_inv_form_le B (A+B) hB (hA.add hB) (3/5) (by norm_num)
    (hPSD (3/5) fun i => by linarith [hl i]) z
  have hnorm : 0 ≤ z ⬝ᵥ (B⁻¹ *ᵥ z) := by
    simpa using hB.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hmean : z ⬝ᵥ (B⁻¹ *ᵥ z) ≤ δ^2 := by
    nlinarith [Real.sq_sqrt hnorm, mul_self_le_mul_self (Real.sqrt_nonneg _) hvec]
  have hexp : 1 / Real.sqrt (A+B).det = Real.exp (-(Real.log (A+B).det /2)) := by
    rw [← Real.log_sqrt hD.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hD)]
    exact one_div _
  rw [hexp, ← Real.exp_add]
  have hineq := Real.add_one_le_exp (-(Real.log (A+B).det / 2) + -(1/2) * (z ⬝ᵥ ((A+B)⁻¹ *ᵥ z)))
  nlinarith only [hineq, hlog, hq, hbound, hmean, sq_nonneg δ]

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal InnerProductSpace

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne NuclearExpansion traceSize State)
open BosonicLearn BosonicResources
open scoped ENNReal InnerProductSpace ComplexConjugate

private lemma pure_overlap_sum {I : Type} (u v : Hilbert I) :
    (∑' i, ∑' j, rankOne u i j * rankOne v j i).re = ‖⟪v,u⟫_ℂ‖^2 := by
  have he : ∀ i j, rankOne u i j * rankOne v j i =
      (u i * star (v i)) * (v j * star (u j)) := by
    intro i j
    simp only [rankOne]
    ring
  simp_rw [he, tsum_mul_left]
  rw [tsum_mul_right]
  have hi (x y : Hilbert I) : (∑' i, x i * star (y i)) = ⟪y,x⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    rfl
  rw [hi, hi, ← inner_conj_symm u v, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma pure_residual_norm {I : Type} (u v : Hilbert I) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - ⟪v,u⟫_ℂ • v‖ = Real.sqrt (1 - ‖⟪v,u⟫_ℂ‖^2) := by
  have hs : ‖u - ⟪v,u⟫_ℂ • v‖^2 = 1 - ‖⟪v,u⟫_ℂ‖^2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, ← inner_conj_symm u v, Complex.mul_conj]
    simp [hu, hv, norm_smul, -Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    ring
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

/-- A difference of two rank-one projectors has a nuclear expansion with two terms.
Remove the component of each unit vector along the other. -/
private lemma pure_projector_dist {I : Type} (u v : Hilbert I) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    traceDist (rankOne u) (rankOne v) ≤ ENNReal.ofReal (Real.sqrt (1 - ‖⟪v,u⟫_ℂ‖^2)) := by
  classical
  let r := u - ⟪v,u⟫_ℂ • v
  let s := v - ⟪u,v⟫_ℂ • u
  let L (k : ℕ) : Hilbert I := if k = 0 then u else if k = 1 then -s else 0
  let R (k : ℕ) : Hilbert I := if k = 0 then r else if k = 1 then v else 0
  have hL {k : ℕ} (hk : k ∉ ({0,1} : Finset ℕ)) : L k = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [L, hk.1, hk.2]
  let e : NuclearExpansion (rankOne u - rankOne v) := {
    left := L
    right := R
    summable := summable_of_ne_finset_zero (s := {0,1}) fun k hk => by simp [hL hk]
    coefficients := by
      intro i j
      rw [tsum_eq_sum (s := {0,1}) (fun k hk => by simp [hL hk])]
      simp only [Finset.sum_insert (by decide : (0:ℕ) ∉ ({1}:Finset ℕ)), Finset.sum_singleton]
      simp only [L, R, if_pos, if_false, Nat.one_ne_zero, Matrix.sub_apply, rankOne]
      change u i * star (u j) - v i * star (v j) =
        u i * star (u j - ⟪v,u⟫_ℂ * v j) + (-(v i - ⟪u,v⟫_ℂ * u i)) * star (v j)
      rw [star_sub, star_mul', show star ⟪v,u⟫_ℂ = ⟪u,v⟫_ℂ from inner_conj_symm u v]
      ring }
  have hweight := iInf_le (fun e : NuclearExpansion (rankOne u - rankOne v) =>
    ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖)) e
  change traceSize (rankOne u - rankOne v) ≤ ENNReal.ofReal (∑' k, ‖L k‖ * ‖R k‖) at hweight
  rw [tsum_eq_sum (s := {0,1}) (fun k hk => by simp [hL hk])] at hweight
  have hs : ‖s‖ = Real.sqrt (1 - ‖⟪v,u⟫_ℂ‖ ^ 2) := by
    rw [show ‖s‖ = _ from pure_residual_norm v u hv hu, norm_inner_symm]
  have hr : ‖r‖ = _ := pure_residual_norm u v hu hv
  simp [L, R, hu, hv, hr, hs] at hweight
  unfold traceDist
  apply (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  convert hweight using 1
  rw [mul_two, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

private theorem pure_traceDist_le_overlap {I : Type} (p q : State I) (hp : IsPure p) (hq : IsPure q) :
    traceDist p.coefficients q.coefficients ≤ ENNReal.ofReal
      (Real.sqrt (1 - (∑' u, ∑' v, p.coefficients u v * q.coefficients v u).re)) := by
  obtain ⟨u, hu, heu⟩ := hp
  obtain ⟨v, hv, hev⟩ := hq
  rw [heu, hev, pure_overlap_sum]
  exact pure_projector_dist u v hu hv
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
private abbrev M (ι : Type) := Matrix ι ι ℝ

omit [DecidableEq ι] in
private theorem frob_sq (A : M ι) : frobNorm A ^ 2 = ∑ i, ∑ j, (A i j)^2 := by
  unfold frobNorm; rw [Real.sq_sqrt (by positivity)]; simp

omit [DecidableEq ι] in
private theorem frob_nonneg (A : M ι) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

private theorem op_nonneg (A : M ι) : 0 ≤ opNorm A := norm_nonneg _

omit [DecidableEq ι] in
private theorem frob_trans (A : M ι) : frobNorm Aᵀ = frobNorm A := by
  unfold frobNorm; rw [Finset.sum_comm]; rfl

private theorem op_trans (A : M ι) : opNorm Aᵀ = opNorm A := by
  change ‖Aᵀ‖ = ‖A‖
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private theorem frob_mul_left (A B : M ι) :
    frobNorm (A*B) ≤ opNorm A * frobNorm B := by
  apply (sq_le_sq₀ (frob_nonneg _) (mul_nonneg (op_nonneg _) (frob_nonneg _))).mp
  rw [mul_pow, frob_sq, frob_sq, Finset.sum_comm, Finset.sum_comm (f := fun i j => (B i j)^2),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let col : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k => B k j)
  have h := A.l2_opNorm_mulVec col
  have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  exact h2

private theorem frob_mul_right (A B : M ι) :
    frobNorm (A*B) ≤ frobNorm A * opNorm B := by
  rw [← frob_trans, transpose_mul, mul_comm]
  simpa only [frob_trans,op_trans] using frob_mul_left Bᵀ Aᵀ

open scoped Matrix.Norms.Frobenius in
private theorem frob_add (A B : M ι) : frobNorm (A+B) ≤ frobNorm A+frobNorm B := by
  have eqn (X : M ι) : frobNorm X = ‖X‖ := by
    simp [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simpa only [eqn] using norm_add_le A B

private theorem op_le_frob (A : M ι) : opNorm A ≤ frobNorm A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (frob_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frob_nonneg _) (norm_nonneg x))).mp
  rw [mul_pow, frob_sq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)

private theorem trace_square_le (A : M ι) : (A*A).trace ≤ frobNorm A ^ 2 := by
  rw [frob_sq]
  have h : (A*A).trace = ∑ i, ∑ j, A i j * A j i := rfl
  rw [h]
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      (show A i j * A j i ≤ (A i j ^ 2 + A j i ^ 2)/2 by nlinarith [sq_nonneg (A i j - A j i)])))
  refine h2.trans_eq ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => A j i ^ 2)]; ring

private theorem frob_smul' (t : ℝ) (A : M ι) : frobNorm (t • A) = |t| * frobNorm A := by
  apply (sq_eq_sq₀ (frob_nonneg _) (mul_nonneg (abs_nonneg _) (frob_nonneg _))).mp
  simp only [mul_pow, sq_abs, frob_sq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem diagonal_frob_sq (f : ι → ℝ) :
    frobNorm (diagonal f)^2 = ∑ i, (f i)^2 := by
  rw [frob_sq]; simp [diagonal_apply]

private theorem op_congr (S : M ι) : opNorm S * opNorm S = opNorm (S*Sᵀ) := by
  change ‖S‖ * ‖S‖ = ‖S*Sᵀ‖
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact CStarRing.norm_self_mul_star.symm

private theorem frob_entry_le (A : M ι) (i j : ι) : |A i j| ≤ frobNorm A := by
  apply (sq_le_sq₀ (abs_nonneg _) (frob_nonneg _)).mp
  rw [sq_abs, frob_sq]
  calc _ ≤ ∑ b, (A i b)^2 := single_le_sum (fun b _ => sq_nonneg (A i b)) (mem_univ j)
       _ ≤ _ := single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (A a b)) (mem_univ i)

private theorem traced_square_bound (A H : M ι) :
    Real.sqrt (A*H*A*H).trace ≤ opNorm A * frobNorm H := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨mul_nonneg (op_nonneg _) (frob_nonneg _),?_⟩
  rw [mul_assoc (A*H)]
  exact (trace_square_le (A*H)).trans ((sq_le_sq₀ (frob_nonneg _) (mul_nonneg (op_nonneg _) (frob_nonneg _))).mpr (frob_mul_left A H))

private theorem vector_error (A : M ι) (z : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (hA : opNorm A ≤ c^2) :
    Real.sqrt (z ⬝ᵥ (A *ᵥ z)) ≤ c * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 z
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (A *ᵥ z)
  apply (Real.sqrt_le_iff).mpr ⟨mul_nonneg hc (norm_nonneg _),?_⟩
  have hz : inner ℝ y x = z ⬝ᵥ (A *ᵥ z) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  have hn : ‖y‖ ≤ opNorm A * ‖x‖ := A.l2_opNorm_mulVec x
  calc _ ≤ ‖x‖*‖y‖ := by rw [← hz,mul_comm]; exact real_inner_le_norm _ _
       _ ≤ ‖x‖*(c^2 * ‖x‖) := by gcongr; exact hn.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
       _ = _ := by change _ = (c*‖x‖)^2; ring
private def ungroupIdx {n : ℕ} (i : InterleavedQuadrature (Fin n)) : Fin n ⊕ Fin n :=
  if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1

private theorem group_ungroup {n : ℕ} (i : InterleavedQuadrature (Fin n)) :
    groupIdx (ungroupIdx i) = i := by
  rcases i with ⟨i,k⟩
  fin_cases k <;> rfl

private def groupEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ InterleavedQuadrature (Fin n) where
  toFun := groupIdx
  invFun := ungroupIdx
  left_inv := by rintro (i|i) <;> rfl
  right_inv := group_ungroup

private theorem group_frob {n : ℕ} (A : OscillatorCovariance (Fin n)) :
    frobNorm (grouped A) = frobNorm A := by
  unfold frobNorm
  congr 1
  change (∑ i, ∑ j, ‖A (groupEquiv n i) (groupEquiv n j)‖^2) = _
  calc _ = ∑ i, ∑ j, ‖A (groupEquiv n i) j‖^2 :=
         Finset.sum_congr rfl fun i _ => (groupEquiv n).sum_comp (fun j => ‖A (groupEquiv n i) j‖ ^ 2)
       _ = _ := (groupEquiv n).sum_comp (fun i => ∑ j, ‖A i j‖^2)

private theorem group_gauss {n : ℕ} {V : OscillatorCovariance (Fin n)}
    {ρ : State (Occupation (Fin n))} {m : InterleavedQuadrature (Fin n) → ℝ}
    (h : GaussianAt ρ.coefficients m V) :
    IsGaussianState ρ (m ∘ groupIdx) ((1/2:ℝ) • grouped V) := by
  change GaussianAt _ (fun i => m (groupIdx (ungroupIdx i)))
    (fun i j => 2 * ((1/2:ℝ) * V (groupIdx (ungroupIdx i)) (groupIdx (ungroupIdx j))))
  simpa only [group_ungroup, ← mul_assoc, show (2:ℝ)*(1/2)=1 by norm_num, one_mul] using h

private theorem group_one {n : ℕ} :
    grouped (1 : OscillatorCovariance (Fin n)) = 1 :=
  Matrix.submatrix_one_equiv (groupEquiv n)

private theorem group_inv {n : ℕ} (A : OscillatorCovariance (Fin n)) :
    (grouped A)⁻¹ = grouped A⁻¹ :=
  Matrix.inv_submatrix_equiv A (groupEquiv n) (groupEquiv n)

private theorem group_le {n : ℕ} {A B : OscillatorCovariance (Fin n)} (hle : A ≤ B) :
    grouped A ≤ grouped B := le_iff.mpr <| (le_iff.mp hle).submatrix groupIdx
/-- Write a positive covariance and its inverse in the same orthonormal eigenbasis. -/
private theorem inverse_coordinates (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ (e : Matrix ι ι ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ) (a : ι → ℝ),
      (∀ i, 0 < a i) ∧ e A = diagonal a ∧ e A⁻¹ = diagonal (fun i => (a i)⁻¹) ∧
      (∀ X, opNorm (e X) = opNorm X) ∧ (∀ X, (e X).PosSemidef ↔ X.PosSemidef) := by
  let u := hA.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star u)
  let a := hA.isHermitian.eigenvalues
  have ha (i) : 0 < a i := hA.eigenvalues_pos i
  have hdiag : e A = diagonal a := by
    simpa [e,u,a] using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨e, a, ha, hdiag, ?_, ?_, ?_⟩
  · have hL : e A * e A⁻¹ = 1 := by
      rw [← map_mul, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), map_one]
    have hR : e A * diagonal (fun i => (a i)⁻¹) = 1 := by
      rw [hdiag, diagonal_mul_diagonal]; simp [(ha _).ne']
    exact Matrix.right_inv_eq_right_inv hL hR
  · intro X
    change ‖e X‖ = ‖X‖
    simp only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  · intro X
    rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef]
    exact ⟨fun h => by simpa using map_nonneg e.symm h, fun h => map_nonneg e h⟩


private theorem scalar_op_order (A : M ι) (hA : A.PosDef) (t : ℝ) (ht : 0 ≤ t) :
    opNorm A ≤ t ↔ A ≤ t • 1 := by
  obtain ⟨e,a,ha,hd,_,hn,hp⟩ := inverse_coordinates A hA
  rw [← hn A, hd, le_iff, ← hp (t • 1 - A), map_sub, map_smul, map_one, hd,
    ← diagonal_one (n := ι), ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
  change ‖(diagonal a : M ι)‖ ≤ t ↔ _
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg ht]
  simp [abs_of_pos (ha _), Real.norm_eq_abs, sub_nonneg]

private theorem det_order_rigidity (A B : M ι) (hA : A.PosDef) (hB : B.PosDef)
    (hle : B ≤ A) (heq : A.det = B.det) : A=B := by
  obtain ⟨T,a,hT,ha,hd,hi⟩ := sim_congr A B hA hB
  have hu := T.isUnit_iff_isUnit_det.mp hT
  have hv : IsUnit (Tᴴ).det := by simpa using hu
  have hcancel (D : M ι) : T⁻¹ * (T*D*Tᴴ) * (T⁻¹)ᴴ = D := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul,mul_assoc,
      ← conjTranspose_mul,Matrix.nonsing_inv_mul _ hu,conjTranspose_one,mul_one]
  have hD : 1 ≤ diagonal a := by
    apply le_iff.mpr
    have H := (le_iff.mp hle).mul_mul_conjTranspose_same T⁻¹
    rw [hd,hi,show T*Tᴴ=T*(1:M ι)*Tᴴ by rw [mul_one], mul_sub, sub_mul,
      hcancel,hcancel] at H
    exact H
  have hge (i) : 1 ≤ a i := by
    simpa using (le_iff.mp hD).diag_nonneg (i:=i)
  have prod := (relative_spectrum A B T a hT hd hi).2.2.1
  rw [heq] at prod
  have he : ∏ i, a i = 1 := (mul_right_inj' hB.det_pos.ne').mp (by simpa using prod.symm)
  have hall (i) : a i = 1 := by
    apply le_antisymm _ (hge i)
    by_contra! hn
    have H := Finset.prod_lt_prod (s := Finset.univ) (f := fun _ : ι => (1:ℝ)) (g := a)
      (by simp) (fun j _ => hge j) ⟨i, mem_univ i, hn⟩
    simp [he] at H
  rw [hd,hi,show diagonal a=(1:M ι) by simp [funext hall,diagonal_one],mul_one]
private abbrev G (n : ℕ) := Fin n ⊕ Fin n
private abbrev JM (n : ℕ) := J (Fin n) ℝ

private theorem jt_j (n : ℕ) : (JM n)ᵀ * JM n = 1 := by
  rw [J_transpose, neg_mul, J_squared, neg_neg]

private theorem norm_J_le (n : ℕ) : opNorm (JM n) ≤ 1 := by
  cases isEmpty_or_nonempty (G n) with
  | inl h =>
    have hz : JM n = 0 := Subsingleton.elim _ _
    change ‖JM n‖ ≤ 1; rw [hz,norm_zero]; norm_num
  | inr h =>
    have hn := l2_opNorm_conjTranspose_mul_self (JM n)
    rw [conjTranspose_eq_transpose_of_trivial,jt_j,norm_one] at hn
    change ‖JM n‖ ≤ 1
    nlinarith [sq_nonneg (‖JM n‖-1)]

private theorem op_jRotate_le {n : ℕ} (A : M (G n)) :
    opNorm ((JM n)ᵀ*A*JM n) ≤ opNorm A := by
  have hp : opNorm ((JM n)ᵀ*A) ≤ opNorm (JM n) * opNorm A := by
    simpa only [op_trans] using (show opNorm ((JM n)ᵀ*A) ≤ opNorm (JM n)ᵀ * opNorm A from Matrix.l2_opNorm_mul _ _)
  have hl := (mul_le_mul_of_nonneg_right (norm_J_le n) (op_nonneg A))
  rw [one_mul] at hl
  exact (show opNorm ((JM n)ᵀ*A*JM n) ≤ opNorm ((JM n)ᵀ*A)*opNorm (JM n) from Matrix.l2_opNorm_mul _ _).trans
    (by simpa using mul_le_mul (hp.trans hl) (norm_J_le n) (op_nonneg _) (op_nonneg A))

private theorem frob_jRotate_le {n : ℕ} (A : M (G n)) :
    frobNorm ((JM n)ᵀ*A*JM n) ≤ frobNorm A := by
  have hp := frob_mul_left (JM n)ᵀ A
  rw [op_trans] at hp
  have hl := (mul_le_mul_of_nonneg_right (norm_J_le n) (frob_nonneg A))
  rw [one_mul] at hl
  exact (frob_mul_right _ _).trans
    (by simpa using mul_le_mul (hp.trans hl) (norm_J_le n) (op_nonneg _) (frob_nonneg A))

private theorem pure_grouped_cov {n : ℕ} (V : OscillatorCovariance (Fin n))
    (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
    (hρ : GaussianAt ρ.coefficients m V) (hp : BosonicResources.IsPure ρ) (hn : opNorm V⁻¹ ≤ 2) :
    (grouped V).PosDef ∧ opNorm (grouped V)⁻¹ ≤ 2 ∧ opNorm (grouped V) ≤ 2 ∧
      (JM n)ᵀ * grouped V * JM n = (grouped V)⁻¹ := by
  let X := grouped V
  let B := (1/2:ℝ) • X
  have hg := group_gauss hρ
  have hB : B.PosDef := (BosonicResources.gaussian_overlap _ _ _ _ _ _ hg hg).1
  have htwo : (2:ℝ) • B = X := by simp [B,smul_smul]
  have hX : X.PosDef := htwo ▸ hB.smul (show (0:ℝ)<2 by norm_num)
  have hdetB := (BosonicResources.pure_iff_det _ _ _ hg).mp hp
  change B.det = _ at hdetB
  have hdetX : X.det = 1 := by
    rw [← htwo,det_smul,hdetB,Fintype.card_sum,Fintype.card_fin,pow_add,
      ← mul_pow,← mul_pow]; norm_num
  have hVp : V.PosDef := by
    have h := hX.submatrix (Function.LeftInverse.injective (fun i => group_ungroup i))
    convert h using 1; ext i j
    change V i j = V (groupIdx (ungroupIdx i)) (groupIdx (ungroupIdx j))
    rw [group_ungroup,group_ungroup]
  have hxNorm : opNorm X⁻¹ ≤ 2 := by
    apply (scalar_op_order X⁻¹ hX.inv 2 (by norm_num)).mpr
    have H := group_le ((scalar_op_order V⁻¹ hVp.inv 2 (by norm_num)).mp hn)
    rw [← group_inv] at H
    change X⁻¹ ≤ (2:ℝ) • grouped (1 : OscillatorCovariance (Fin n)) at H
    rwa [group_one] at H
  have hbi : B⁻¹ = (2:ℝ) • X⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp [B,smul_smul, Matrix.nonsing_inv_mul X (X.isUnit_iff_isUnit_det.mp hX.isUnit)]
  have hunc := BosonicResources.gaussian_covariance_uncertainty _ _ _ hg
  change (B - (1/4:ℝ) • ((fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0)ᵀ * B⁻¹ *
    (fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0))).PosSemidef at hunc
  have hsign : fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0 = -JM n := by
    dsimp [JM,J]; rw [fromBlocks_neg]; simp
  rw [hbi,hsign] at hunc
  have hLo : (JM n)ᵀ*X⁻¹*JM n ≤ X := by
    apply le_iff.mpr
    change (X - (JM n)ᵀ*X⁻¹*JM n).PosSemidef
    convert hunc.smul (show (0:ℝ)≤2 by norm_num) using 1
    simp only [smul_sub,htwo,transpose_neg,neg_mul,mul_neg,mul_smul_comm,smul_mul_assoc,smul_smul]
    norm_num
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hJpos : ((JM n)ᵀ*X⁻¹*JM n).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hX.inv.conjTranspose_mul_mul_same
      (B := JM n) (mulVec_injective_of_isUnit ((JM n).isUnit_iff_isUnit_det.mpr (isUnit_det_J _ _)))
  have hJe : X = (JM n)ᵀ*X⁻¹*JM n := by
    apply det_order_rigidity _ _ hX hJpos hLo
    rw [det_mul,det_mul,det_transpose,det_nonsing_inv, Ring.inverse_eq_inv,hdetX,inv_one,mul_one]
    exact (J_det_mul_J_det _ _).symm
  have hpur : (JM n)ᵀ*X*JM n=X⁻¹ := by
    conv_lhs => rw [hJe]
    calc _ = ((JM n)ᵀ*(JM n)ᵀ)*X⁻¹*(JM n*JM n) := by noncomm_ring
         _ = _ := by rw [J_transpose,neg_mul_neg,J_squared]; simp
  exact ⟨hX,hxNorm,by simpa only [← hJe] using (op_jRotate_le X⁻¹).trans hxNorm,hpur⟩
private theorem rotate_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (JM n)ᵀ * diagonal (Sum.elim d d) * JM n = diagonal (Sum.elim d d) := by
  dsimp only [JM]; rw [← fromBlocks_diagonal, J_transpose, J]
  simp only [fromBlocks_neg, fromBlocks_multiply, neg_zero, neg_neg, zero_mul, mul_zero,
    zero_add, add_zero, one_mul, mul_one, neg_mul, mul_neg]

/-- The squared symplectic eigenvalue errors are controlled by the Frobenius error of
the quadratic covariance expression, even though the conjugating matrix is not orthogonal. -/
private theorem eigen_error {n : ℕ} (R S : M (G n)) (d : Fin n → ℝ)
    (hw : IsWilliamson R S d) :
    frobNorm (diagonal (Sum.elim d d) - 1) ≤ frobNorm ((JM n)ᵀ*R*JM n*R - 1) := by
  let D := diagonal (Sum.elim d d)
  let T := Sᵀ
  let K := JM n
  let E := Kᵀ*R*K*R - 1
  let H := D*D-1
  have hu : IsUnit T.det := by simpa [T] using SymplecticGroup.symplectic_det hw.1
  have hKS : T*K*S = K := SymplecticGroup.mem_iff'.mp hw.1
  have hKt : T*Kᵀ*S = Kᵀ := by
    simpa [T,transpose_mul,mul_assoc] using congrArg transpose hKS
  have hD : Kᵀ*D*K=D := rotate_diagonal d
  have hX : T*E*T⁻¹ = H := by
    have hT : T*E = H*T := by
      dsimp only [E,H]; rw [hw.2.2,mul_sub,sub_mul,mul_one,one_mul]
      congr 1
      change T*(Kᵀ*(S*D*T)*K*(S*D*T)) = D*D*T
      calc _ = ((T*Kᵀ*S)*D*(T*K*S))*D*T := by noncomm_ring
           _ = _ := by rw [hKt,hKS,hD]
    rw [hT,mul_assoc,Matrix.mul_nonsing_inv T hu,mul_one]
  have hs : (H*H).trace = (E*E).trace := by
    rw [← hX]
    calc _ = (T*(E*E)*T⁻¹).trace := by
               congr 1
               calc _ = T*E*(T⁻¹*T)*E*T⁻¹ := by noncomm_ring
                    _ = _ := by rw [Matrix.nonsing_inv_mul T hu,mul_one]; noncomm_ring
         _ = _ := by rw [trace_mul_cycle,Matrix.nonsing_inv_mul T hu,one_mul]
  have hd (i : G n) : 0 < Sum.elim d d i := by cases i <;> apply hw.2.1
  have hcomp : frobNorm (D-1)^2 ≤ (H*H).trace := by
    change frobNorm (diagonal (Sum.elim d d)-1)^2 ≤
      ((diagonal (Sum.elim d d)*diagonal (Sum.elim d d)-1)*
      (diagonal (Sum.elim d d)*diagonal (Sum.elim d d)-1)).trace
    rw [← diagonal_one (n := G n)]
    simp only [diagonal_mul_diagonal,diagonal_sub,diagonal_frob_sq,trace_diagonal]
    apply Finset.sum_le_sum
    intro i _
    let a := Sum.elim d d i
    have h0 := (hd i).le
    change (a-1)^2 ≤ (a*a-1)*(a*a-1)
    have H : 0 ≤ (a-1)^2 * (a*(a+2)) := mul_nonneg (sq_nonneg _) (mul_nonneg h0 (by linarith))
    linarith only [show (a*a-1)*(a*a-1) - (a-1)^2 = (a-1)^2*(a*(a+2)) by ring,H]
  rw [hs] at hcomp
  exact (sq_le_sq₀ (frob_nonneg _) (frob_nonneg _)).mp (hcomp.trans (trace_square_le E))

/-- Removing the Williamson diagonal is locally Lipschitz near a pure covariance. -/
private theorem projection_stability {n : ℕ} (X R S : M (G n)) (d : Fin n → ℝ)
    (hX : X.PosDef) (hx : opNorm X ≤ 2) (hp : (JM n)ᵀ * X * JM n = X⁻¹)
    (hw : IsWilliamson R S d) (ζ : ℝ) (hz : 0 ≤ ζ) (hs : ζ ≤ 1/20)
    (he : frobNorm (R-X) ≤ 2*ζ) :
    frobNorm (S*Sᵀ - X) ≤ 62*ζ := by
  let K := JM n
  let D := diagonal (Sum.elim d d)
  let P := S*Sᵀ
  have hR : R.PosDef := by
    have hD : D.PosDef := PosDef.diagonal (by rintro (i|i) <;> apply hw.2.1)
    rw [hw.2.2]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same
      (B:=S) (vecMul_injective_of_isUnit (S.isUnit_iff_isUnit_det.mpr (SymplecticGroup.symplectic_det hw.1)))
  have hu := S.isUnit_iff_isUnit_det.mpr (SymplecticGroup.symplectic_det hw.1)
  have hP : P.PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial,mul_one] using
      (PosDef.one : (1 : M (G n)).PosDef).mul_mul_conjTranspose_same
        (B:=S) (vecMul_injective_of_isUnit hu)
  have hRn : opNorm R ≤ 3 := by
    have h := norm_add_le (R-X) X
    change opNorm (R-X+X) ≤ opNorm (R-X) + opNorm X at h
    rw [sub_add_cancel] at h
    linarith [h,(op_le_frob _).trans he]
  have hE : frobNorm (Kᵀ*R*K*R-1) ≤ 10*ζ := by
    have hh : Kᵀ*R*K*R-1 = (Kᵀ*(R-X)*K)*R + (Kᵀ*X*K)*(R-X) := by
      rw [← Matrix.nonsing_inv_mul X (X.isUnit_iff_isUnit_det.mp hX.isUnit), ← hp]; noncomm_ring
    rw [hh]
    apply (frob_add _ _).trans
    have h1 := (frob_mul_right (Kᵀ*(R-X)*K) R).trans (mul_le_mul
      ((frob_jRotate_le _).trans he) hRn (op_nonneg _) (by positivity))
    have h2 := (frob_mul_left (Kᵀ*X*K) (R-X)).trans (mul_le_mul
      ((op_jRotate_le _).trans hx) he (frob_nonneg _) (by norm_num))
    linarith
  have hD : frobNorm (D-1) ≤ 10*ζ := (eigen_error R S d hw).trans hE
  have lower : (1:M (G n)) ≤ (2:ℝ) • D := by
    apply le_iff.mpr
    rw [← diagonal_one,show D = diagonal (Sum.elim d d) from rfl,← diagonal_smul,diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    have hb := (frob_entry_le (D-1) i i).trans hD
    simp only [D,Matrix.sub_apply,diagonal_apply_eq,one_apply_eq,Pi.smul_apply,smul_eq_mul,
      abs_le] at hb ⊢
    change 0 ≤ 2 * Sum.elim d d i - 1
    linarith [hb.1]
  have hPn : opNorm P ≤ 6 := by
    apply (scalar_op_order P hP 6 (by norm_num)).mpr
    have H := (le_iff.mp lower).mul_mul_conjTranspose_same S
    simp only [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, mul_one,
      mul_smul_comm, smul_mul_assoc] at H
    have lp : P ≤ (2:ℝ) • R := by rw [hw.2.2]; exact le_iff.mpr H
    have hr := (scalar_op_order R hR 3 (by norm_num)).mp hRn
    apply lp.trans
    convert smul_le_smul_of_nonneg_left hr (show (0:ℝ)≤2 by norm_num) using 1 <;> norm_num [smul_smul]
  have hpR : frobNorm (R-P) ≤ 60*ζ := by
    have heq : R-P = S*(D-1)*Sᵀ := by rw [hw.2.2]; dsimp only [P,D]; noncomm_ring
    rw [heq]
    calc _ ≤ (opNorm S * frobNorm (D-1)) * opNorm S := by
               simpa only [op_trans] using (frob_mul_right (S*(D-1)) Sᵀ).trans
                 (mul_le_mul_of_nonneg_right (frob_mul_left _ _) (op_nonneg _))
         _ = opNorm P * frobNorm (D-1) := by rw [← op_congr]; ring
         _ ≤ 6 * (10*ζ) := mul_le_mul hPn hD (frob_nonneg _) (by norm_num)
         _ = 60*ζ := by ring
  have negf : frobNorm (P-R) = frobNorm (R-P) := by
    unfold frobNorm; simp only [Matrix.sub_apply,Real.norm_eq_abs,abs_sub_comm]
  have hsum := frob_add (P-R) (R-X)
  rw [show P-R+(R-X)=P-X by abel,negf] at hsum
  linarith
set_option maxHeartbeats 1000000 in
private theorem pure_projection_bound {n : ℕ} (ψ ψhat : State (Occupation (Fin n)))
    (m μ : InterleavedQuadrature (Fin n) → ℝ) (V A Vhat : OscillatorCovariance (Fin n))
    (hp : OptGaussTomo.bosePure n ψ) (hψ : GaussianAt ψ.coefficients m V)
    (hψhat : GaussianAt ψhat.coefficients μ Vhat) (hn : opNorm V⁻¹ ≤ 2)
    (ζ : ℝ) (hz : 0 ≤ ζ) (hs : ζ ≤ 1/400)
    (hm : Real.sqrt (∑ i, (μ i-m i)^2) ≤ ζ)
    (hcov : frobNorm (A-(1/2:ℝ) • (1+V)) ≤ ζ)
    (S : M (G n)) (d : Fin n → ℝ) (hw : IsWilliamson (grouped ((2:ℝ) • A-1)) S d)
    (hhat : grouped Vhat = S*Sᵀ) :
    traceDist ψhat.coefficients ψ.coefficients ≤ ENNReal.ofReal (124*ζ) := by
  let X := grouped V
  let R := grouped ((2:ℝ) • A-1)
  let P := grouped Vhat
  let B := (1/2:ℝ) • X
  let C := (1/2:ℝ) • P
  let z := (μ ∘ groupIdx) - (m ∘ groupIdx)
  have hpψ : BosonicResources.IsPure ψ := hp.2
  obtain ⟨hx,hi,hxNorm,heq⟩ := pure_grouped_cov V ψ m hψ hpψ hn
  have hr : frobNorm (R-X) ≤ 2*ζ := by
    have h : R-X = grouped ((2:ℝ) • (A - (1/2:ℝ) • (1+V))) := by
      ext i j
      simp only [R,X,grouped,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
      ring
    rw [h,group_frob,frob_smul',abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    linarith
  have hf : frobNorm (P-X) ≤ 62*ζ := by
    rw [show P=S*Sᵀ from hhat]
    exact projection_stability _ _ _ d hx hxNorm heq hw ζ hz (by linarith) hr
  have hg := group_gauss hψ
  have hg' := group_gauss hψhat
  change IsGaussianState ψ (m ∘ groupIdx) B at hg
  change IsGaussianState ψhat (μ ∘ groupIdx) C at hg'
  obtain ⟨hC,hB,_,_,htrace⟩ := BosonicResources.gaussian_overlap _ _ _ _ _ _ hg' hg
  have hdetC : C.det = (1/4:ℝ)^n := by
    change ((1/2:ℝ) • grouped Vhat).det = _
    rw [hhat,det_smul,det_mul,det_transpose,SymplecticGroup.det_eq_one hw.1,
      Fintype.card_sum,Fintype.card_fin,pow_add,← mul_pow]
    norm_num
  have hdetB := (BosonicResources.pure_iff_det _ _ _ hg).mp hpψ
  have hp' := (BosonicResources.pure_iff_det _ _ _ hg').mpr hdetC
  have hbpow : B.det = (1/2:ℝ)^(Fintype.card (G n)) := by
    rw [hdetB,Fintype.card_sum,Fintype.card_fin,pow_add,← mul_pow]; norm_num
  have hbi : B⁻¹ = (2:ℝ) • X⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp [B,smul_smul, Matrix.nonsing_inv_mul X (X.isUnit_iff_isUnit_det.mp hx.isUnit)]
  have hbinorm : opNorm B⁻¹ ≤ 4 := by
    rw [hbi]
    change ‖(2:ℝ) • X⁻¹‖ ≤ 4
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    change opNorm X⁻¹ ≤ 2 at hi
    change 2*opNorm X⁻¹ ≤ 4; linarith
  have hdiff : frobNorm (C-B) ≤ 31*ζ := by
    change frobNorm ((1/2:ℝ) • P - (1/2:ℝ) • X) ≤ _
    rw [← smul_sub,frob_smul',abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    linarith
  have hcov' : Real.sqrt (B⁻¹*(C-B)*B⁻¹*(C-B)).trace ≤ 124*ζ :=
    (traced_square_bound _ _).trans <| by
      simpa only [mul_assoc,show (4:ℝ)*31=124 from by norm_num,← mul_assoc] using
        mul_le_mul hbinorm hdiff (frob_nonneg _) (by norm_num : (0:ℝ)≤4)
  have hzn : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (G n))‖ ≤ ζ := by
    rw [EuclideanSpace.norm_eq]
    have he : (∑ i, (z i)^2) = ∑ i, (μ i-m i)^2 :=
      (groupEquiv n).sum_comp (fun i => (μ i-m i)^2)
    simpa only [PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,he] using hm
  have hvec : Real.sqrt (z ⬝ᵥ (B⁻¹ *ᵥ z)) ≤ 124*ζ :=
    (vector_error B⁻¹ z 2 (by norm_num) (by norm_num; exact hbinorm)).trans <| by linarith
  have loss := matrix_overlap_loss C B z hC hB (hdetC.trans hdetB.symm) hbpow
    (124*ζ) (by positivity) (by linarith) hcov' hvec
  have dist := pure_traceDist_le_overlap ψhat ψ hp' hpψ
  rw [htrace,Complex.ofReal_re] at dist
  apply dist.trans (ENNReal.ofReal_le_ofReal ?_)
  apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  change 1 - (1 / Real.sqrt (C+B).det * Real.exp (-(1/2) * (z ⬝ᵥ ((C+B)⁻¹ *ᵥ z)))) ≤ _
  exact loss.trans (by nlinarith [sq_nonneg ζ])

end
end Projection
end AgnGaussTomo

open AgnGaussTomo AgnGaussTomo.Projection

theorem solution : ∃ C : ℝ, 0 < C ∧ ∃ ζ₀ : ℝ, 0 < ζ₀ ∧
    ∀ (n : ℕ) (ψ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)),
      ψ ∈ OptGaussTomo.bosePure n → GaussianAt ψ.coefficients m V → opNorm V⁻¹ ≤ 2 →
      ∀ ζ : ℝ, 0 ≤ ζ → ζ ≤ ζ₀ →
      ∀ (μhat : InterleavedQuadrature (Fin n) → ℝ) (Sigmahat : OscillatorCovariance (Fin n)),
        Real.sqrt (∑ a, (μhat a - m a) ^ 2) ≤ ζ →
        frobNorm (Sigmahat - (1 / 2 : ℝ) • (1 + V)) ≤ ζ →
        ∀ (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (d : Fin n → ℝ),
          IsWilliamson (grouped ((2 : ℝ) • Sigmahat - 1)) S d →
          ∀ (Vhat : OscillatorCovariance (Fin n)), grouped Vhat = S * S.transpose →
          ∀ ψhat : State (Occupation (Fin n)), GaussianAt ψhat.coefficients μhat Vhat →
            BosonicLearn.traceDist ψhat.coefficients ψ.coefficients ≤ ENNReal.ofReal (C * ζ) := by
  refine ⟨124, by norm_num, 1/400, by norm_num, ?_⟩
  intro n ψ m V hp hg hn ζ hz hs μ A hm hc S d hw Vhat hhat ψhat hg'
  exact pure_projection_bound ψ ψhat m μ V A Vhat hp hg hg' hn ζ hz hs hm hc S d hw hhat
