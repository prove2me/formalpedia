-- Prove2me | solution 1 for BosonicResources.wigner_learning_upper
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T18:20:32.747311+00:00
-- url     : https://prove2.me/submissions/288e2789-374c-4b1f-98a5-9baf848cdd7c

import Mathlib
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
import Theorems.hex_dc.hex_f9.Thm_BanditAlgorithm_pinsker_squared_event_difference
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Theorems.hex_47.hex_d9.Thm_BosonicLearn_loewner_inv_form_le
import Theorems.hex_0f.hex_6b.Thm_BosonicLearn_gaussian_sample_concentration
import Definitions.hex_86.hex_64.Def_BosonicLearn_sequentialLaw
import Definitions.hex_94.hex_56.Def_BosonicLearn_transcriptLaw
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Theorems.hex_8d.hex_b2.Thm_BosonicResources_adaptive_seed_calibration
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Definitions.hex_b6.hex_c7.Def_BosonicLearn_collectiveSuccess
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState

section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix
namespace RelativeGaussian

/-- For positive real densities, the log-likelihood ratio is the pointwise difference of logs. -/
private theorem llr_eq_log_densities {X : Type*} [MeasurableSpace X]
    (P Q m : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite m]
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hpos : ∀ x, 0 < p x) (hqpos : ∀ x, 0 < q x)
    (hP : P = m.withDensity (fun x => ENNReal.ofReal (p x)))
    (hQ : Q = m.withDensity (fun x => ENNReal.ofReal (q x))) :
    P ≪ Q ∧ llr P Q =ᵐ[P] fun x => Real.log (p x) - Real.log (q x) := by
  have hPm : P ≪ m := hP ▸ withDensity_absolutelyContinuous _ _
  have hQm : Q ≪ m := hQ ▸ withDensity_absolutelyContinuous _ _
  have hmQ : m ≪ Q := by
    intro s hs
    rw [hQ, withDensity_apply_eq_zero hq.ennreal_ofReal] at hs
    have hfull : {x | ENNReal.ofReal (q x) ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall (fun x => ENNReal.ofReal_ne_zero_iff.mpr (hqpos x))
    simpa only [hfull, Set.univ_inter] using hs
  have hPQ : P ≪ Q := hPm.trans hmQ
  refine ⟨hPQ, ?_⟩
  have hpr : P.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (p x) := by
    rw [hP]
    exact Measure.rnDeriv_withDensity _ hp.ennreal_ofReal
  have hqr : Q.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (q x) := by
    rw [hQ]
    exact Measure.rnDeriv_withDensity _ hq.ennreal_ofReal
  filter_upwards [hPQ (Measure.rnDeriv_eq_div hPm hQm), hPm hpr, hPm hqr] with x hratio hp' hq'
  simp only [llr, hratio, hp', hq', ENNReal.toReal_div, ENNReal.toReal_ofReal (hpos x).le,
    ENNReal.toReal_ofReal (hqpos x).le, Real.log_div (hpos x).ne' (hqpos x).ne']

private def quad {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x)

private theorem quad_sum {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    quad A x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


set_option backward.isDefEq.respectTransparency false in
private theorem shifted_moment {d : Type} [Fintype d] [DecidableEq d]
    (A S : Matrix d d ℝ) (hS : S.PosSemidef) (μ ν : EuclideanSpace ℝ d) :
    let P := multivariateGaussian μ S
    Integrable (fun x => quad A (x - ν)) P ∧
    (∫ x, quad A (x - ν) ∂P) = (A * S).trace + quad A (μ - ν) := by
  let P := multivariateGaussian μ S
  have hL (i : d) : MemLp (fun x : EuclideanSpace ℝ d => x i) 2 P := by
    change MemLp (fun x => EuclideanSpace.proj i x) 2 P
    exact ContinuousLinearMap.comp_memLp' _ IsGaussian.memLp_two_id
  have hm (i : d) : ∫ x : EuclideanSpace ℝ d, x i ∂P = μ i := by
    have h := (EuclideanSpace.proj i).integral_comp_id_comm (μ := P) IsGaussian.integrable_id
    simpa [P] using h
  have hme (i j : d) : ∫ x : EuclideanSpace ℝ d, x i * x j ∂P = S j i + μ i * μ j := by
    have h := covariance_eval_multivariateGaussian (μ := μ) hS i j
    rw [covariance_eq_sub (hL i) (hL j), hm, hm] at h
    have hs : S i j = S j i := by simpa using hS.isHermitian.apply j i
    simp only [Pi.mul_apply] at h
    linarith
  have hI (i : d) : Integrable (fun x : EuclideanSpace ℝ d => x i) P := (hL i).integrable (by norm_num)
  have hprod (i j : d) := (hL i).integrable_mul (hL j)
  have hshift (i j : d) : Integrable (fun x : EuclideanSpace ℝ d => A i j * ((x i - ν i) * (x j - ν j))) P :=
    (((hL i).sub (memLp_const _)).integrable_mul ((hL j).sub (memLp_const _))).const_mul _
  have hs (i j : d) : ∫ x : EuclideanSpace ℝ d, (x i - ν i) * (x j - ν j) ∂P =
      S j i + (μ i - ν i) * (μ j - ν j) := by
    have he (x : EuclideanSpace ℝ d) : (x i - ν i) * (x j - ν j) =
        (x i * x j - ν j * x i) - ν i * x j + ν i * ν j := by ring
    simp_rw [he]
    rw [integral_add (f := fun x : EuclideanSpace ℝ d => x i * x j - ν j * x i - ν i * x j) (g := fun _ => ν i * ν j) (((hprod i j).sub ((hI i).const_mul _)).sub ((hI j).const_mul _)) (integrable_const _),
      integral_sub (f := fun x : EuclideanSpace ℝ d => x i*x j - ν j*x i) (g := fun x => ν i*x j) ((hprod i j).sub ((hI i).const_mul _)) ((hI j).const_mul _),
      integral_sub (f := fun x : EuclideanSpace ℝ d => x i*x j) (g := fun x => ν j*x i) (hprod i j) ((hI i).const_mul _), integral_const_mul, integral_const_mul, hm, hm, hme]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have he (x : EuclideanSpace ℝ d) : quad A (x - ν) = ∑ i, ∑ j, A i j * ((x i-ν i)*(x j-ν j)) := quad_sum A _
  refine ⟨?_, ?_⟩
  · simp_rw [he]; exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hshift i j))
  · simp_rw [he]; rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hshift i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hshift _ j), integral_const_mul, hs, mul_add, Finset.sum_add_distrib]
    rfl

private noncomputable def normConst {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) : ℝ :=
  1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card d * S.det)

private noncomputable def dens {d : Type} [Fintype d] [DecidableEq d] (μ : EuclideanSpace ℝ d) (S : Matrix d d ℝ)
    (x : EuclideanSpace ℝ d) : ℝ := normConst S * Real.exp (-(1/2) * quad S⁻¹ (x-μ))

private lemma nc_pos {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℝ} (hs : S.PosDef) : 0 < normConst S := by
  unfold normConst; have := hs.det_pos; positivity

private theorem log_normalizer {d : Type} [Fintype d] [DecidableEq d] {S T : Matrix d d ℝ}
    (hs : S.PosDef) (ht : T.PosDef) :
    Real.log (normConst S) - Real.log (normConst T) = (Real.log T.det - Real.log S.det) / 2 := by
  have hp : (0:ℝ) < (2 * Real.pi)^Fintype.card d := by positivity
  simp only [normConst, one_div, Real.log_inv, Real.log_sqrt (mul_pos hp hs.det_pos).le,
    Real.log_sqrt (mul_pos hp ht.det_pos).le, Real.log_mul hp.ne' hs.det_pos.ne', Real.log_mul hp.ne' ht.det_pos.ne']
  ring

noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem kl_gaussian {d : Type} [Fintype d] [DecidableEq d] (μ ν : EuclideanSpace ℝ d)
    (S T : Matrix d d ℝ) (hS : S.PosDef) (hT : T.PosDef) :
    klDiv (multivariateGaussian μ S) (multivariateGaussian ν T) =
      ENNReal.ofReal (((T⁻¹ * S).trace - Fintype.card d + Real.log T.det - Real.log S.det +
        (WithLp.ofLp (μ-ν) ⬝ᵥ (T⁻¹ *ᵥ WithLp.ofLp (μ-ν)))) / 2) := by
  let P := multivariateGaussian μ S
  let Q := multivariateGaussian ν T
  have hdens (m : EuclideanSpace ℝ d) (A : Matrix d d ℝ) (hA : A.PosDef) :
      multivariateGaussian m A = volume.withDensity (fun x => ENNReal.ofReal (dens m A x)) :=
    BosonicResources.multivariateGaussian_density m A hA
  have hmeas (m : EuclideanSpace ℝ d) (A : Matrix d d ℝ) : Measurable (dens m A) := by
    unfold dens; simp_rw [quad_sum]; fun_prop
  have hpos (m : EuclideanSpace ℝ d) (A : Matrix d d ℝ) (hA : A.PosDef) (x) : 0 < dens m A x :=
    mul_pos (nc_pos hA) (Real.exp_pos _)
  obtain ⟨hac, hr⟩ := llr_eq_log_densities P Q volume _ _ (hmeas _ _) (hmeas _ _) (hpos _ _ hS) (hpos _ _ hT)
    (hdens _ _ hS) (hdens _ _ hT)
  let c := (Real.log T.det - Real.log S.det) / 2
  have hratio : llr P Q =ᵐ[P] fun x => c + (1/2 : ℝ) * (quad T⁻¹ (x-ν) - quad S⁻¹ (x-μ)) := by
    filter_upwards [hr] with x hx
    rw [hx]; simp only [dens, Real.log_mul (nc_pos hS).ne' (Real.exp_pos _).ne',
      Real.log_mul (nc_pos hT).ne' (Real.exp_pos _).ne', Real.log_exp]
    have h := log_normalizer hS hT; dsimp [c]; linarith
  obtain ⟨hiT, heT⟩ := shifted_moment T⁻¹ S hS.posSemidef μ ν
  obtain ⟨hiS, heS⟩ := shifted_moment S⁻¹ S hS.posSemidef μ μ
  have hi := (hiT.sub hiS).const_mul (1/2 : ℝ)
  have hInt : Integrable (llr P Q) P := ((integrable_const c).add hi).congr hratio.symm
  change klDiv P Q = _
  rw [klDiv_of_ac_of_integrable hac hInt, integral_congr_ae hratio]
  change ENNReal.ofReal ((∫ x, c + (1/2 : ℝ) * (quad T⁻¹ (x-ν) - quad S⁻¹ (x-μ)) ∂P) + Q.real Set.univ - P.real Set.univ) = _
  rw [integral_add (f := fun _ => c) (g := fun x => (1/2:ℝ) * (quad T⁻¹ (x-ν) - quad S⁻¹ (x-μ))) (integrable_const _) hi, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub hiT hiS, heT, heS, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.trace_one, probReal_univ]
  simp only [sub_self, quad, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, add_zero]
  congr 1; dsimp [c]; ring

end
end RelativeGaussian
end

section
open MeasureTheory ProbabilityTheory InformationTheory Matrix Finset
open scoped ENNReal Matrix MatrixOrder BigOperators
namespace RelativeGaussian
/-- Simultaneous diagonalization of two positive definite real quadratic forms by congruence. -/
lemma sim_congr {ι : Type} [Fintype ι] [DecidableEq ι]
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

lemma relative_spectrum {ι : Type} [Fintype ι] [DecidableEq ι]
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


private lemma log_quad_bound (x : ℝ) (hx : 1/2 ≤ x) : x - 1 - Real.log x ≤ (x - 1)^2 := by
  let f (y : ℝ) := Real.log y - y + 1 + (y-1)^2
  let df (y : ℝ) := (y-1)*(2*y-1)/y
  have deriv_f (y : ℝ) (hy : 0 < y) : HasDerivAt f (df y) y := by
    have H := (((Real.hasDerivAt_log hy.ne').sub (hasDerivAt_id y)).add_const 1).add (((hasDerivAt_id y).sub_const 1).pow 2)
    convert H using 1
    all_goals first | rfl | (simp [df, id]; field_simp [hy.ne']; ring)
  have h0 (y : ℝ) (hy : 0 < y) : ContinuousAt f y := (deriv_f y hy).continuousAt
  have goal : f 1 ≤ f x := by
    by_cases hh : 1 ≤ x
    · apply (monotoneOn_of_hasDerivWithinAt_nonneg (f' := df) (convex_Ici (1:ℝ)) _ _ _) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
      · intro y hy; exact (h0 y (by linarith [Set.mem_Ici.mp hy])).continuousWithinAt
      · intro y hy; exact (deriv_f y (by linarith [Set.mem_Ici.mp (interior_subset hy)])).hasDerivWithinAt
      · intro y hy; have h := Set.mem_Ici.mp (interior_subset hy); dsimp [df]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    · have hz := le_of_not_ge hh
      apply (antitoneOn_of_hasDerivWithinAt_nonpos (f' := df) (convex_Icc (1/2:ℝ) 1) _ _ _) (Set.mem_Icc.mpr ⟨hx,hz⟩) (Set.mem_Icc.mpr ⟨by norm_num,le_rfl⟩) hz
      · intro y hy; exact (h0 y (by linarith [hy.1])).continuousWithinAt
      · intro y hy; exact (deriv_f y (by linarith [(interior_subset hy).1])).hasDerivWithinAt
      · intro y hy; have h := Set.mem_Icc.mp (interior_subset hy); dsimp [df]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) (by linarith [h.1])) (by linarith [h.1])
  simp [f] at goal; linarith

private theorem trace_log_bound {d : Type} [Fintype d] [DecidableEq d]
    (S T : Matrix d d ℝ) (hS : S.PosDef) (hT : T.PosDef)
    (hsmall : Real.sqrt (T⁻¹ * (S-T) * T⁻¹ * (S-T)).trace ≤ 1/2) :
    (T⁻¹*S).trace - Fintype.card d + Real.log T.det - Real.log S.det ≤
       (T⁻¹*(S-T)*T⁻¹*(S-T)).trace := by
  obtain ⟨W,e,hW,he,hs,ht⟩ := sim_congr S T hS hT
  obtain ⟨htr, -, hd, -⟩ := relative_spectrum S T W e hW hs ht
  have hl (i : d) : 1/2 ≤ e i := by
    rw [htr] at hsmall
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun i : d => (e i-1)^2) (by intros; positivity) (Finset.mem_univ i)
    nlinarith [Real.sq_sqrt (x := ∑ i, (e i-1)^2) (by positivity), Real.sqrt_nonneg (∑ i, (e i-1)^2)]
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hW'd := (Matrix.isUnit_iff_isUnit_det Wᴴ).mp (by simpa using hW)
  have ts : (T⁻¹*S).trace = ∑ i, e i := by
    rw [ht,hs,Matrix.mul_inv_rev]
    have eqm : (Wᴴ)⁻¹ * W⁻¹ * (W * diagonal e * Wᴴ) = (Wᴴ)⁻¹ * diagonal e * Wᴴ := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hWd]
    rw [eqm, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hW'd, Matrix.one_mul, Matrix.trace_diagonal]
  rw [ts, hd, Real.log_mul hT.det_pos.ne' (Finset.prod_pos (fun i _ => he i)).ne', Real.log_prod (fun i _ => (he i).ne'), htr]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => log_quad_bound (e i) (hl i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

open MarkovChainCLT

/-- The upper half of the sharp local total variation comparison. -/
theorem parameter_tv_upper {d : Type} [Fintype d] [DecidableEq d] (μ ν : EuclideanSpace ℝ d) (S T : Matrix d d ℝ)
    (hS : S.PosDef) (hT : T.PosDef)
    (δsmall : Real.sqrt (T⁻¹*(S-T)*T⁻¹*(S-T)).trace ≤ 1/2) :
    tvDist (multivariateGaussian μ S) (multivariateGaussian ν T) ≤
      1 / Real.sqrt 2 * max (Real.sqrt (T⁻¹*(S-T)*T⁻¹*(S-T)).trace)
        (Real.sqrt ((WithLp.ofLp ν - WithLp.ofLp μ) ⬝ᵥ (T⁻¹ *ᵥ (WithLp.ofLp ν - WithLp.ofLp μ)))) := by
  let u := WithLp.ofLp ν - WithLp.ofLp μ
  let F := (T⁻¹*(S-T)*T⁻¹*(S-T)).trace
  let G := u ⬝ᵥ (T⁻¹ *ᵥ u)
  let Δ := max (Real.sqrt F) (Real.sqrt G)
  change _ ≤ 1 / Real.sqrt 2 * Δ
  have d0 : 0 ≤ Δ := (Real.sqrt_nonneg F).trans (le_max_left _ _)
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have hk := trace_log_bound S T hS hT δsmall
  have hsign : WithLp.ofLp (μ-ν) = -u := by dsimp [u]; change WithLp.ofLp μ - WithLp.ofLp ν = -(_-_); abel
  have hkl := kl_gaussian μ ν S T hS hT
  rw [hsign, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at hkl
  let P := multivariateGaussian μ S
  let Q := multivariateGaussian ν T
  have hkle : klDiv P Q ≤ ENNReal.ofReal (Δ ^ 2) := by
    rw [show klDiv P Q = _ from hkl]
    apply ENNReal.ofReal_le_ofReal
    have hf : F ≤ Δ ^2 := (Real.sqrt_le_left d0).mp (le_max_left _ _)
    have hg : G ≤ Δ ^2 := (Real.sqrt_le_left d0).mp (le_max_right _ _)
    change (T⁻¹ * S).trace - ↑(Fintype.card d) + Real.log T.det - Real.log S.det ≤ F at hk
    change ((T⁻¹ * S).trace - ↑(Fintype.card d) + Real.log T.det - Real.log S.det + G)/2 ≤ Δ^2
    linarith
  have hfin : klDiv P Q ≠ ⊤ := (lt_of_le_of_lt hkle ENNReal.ofReal_lt_top).ne
  have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkle).trans_eq (ENNReal.toReal_ofReal (sq_nonneg Δ))
  unfold tvDist
  refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
  rintro _ ⟨B, hB, rfl⟩
  change |P.real B - Q.real B| ≤ _
  have hb := BanditAlgorithm.pinsker_squared_event_difference P Q hB hfin
  have habs := sq_abs (P.real B - Q.real B)
  have hs : (Real.sqrt 2 * |P.real B - Q.real B|)^2 ≤ Δ^2 := by
    rw [mul_pow, h2, habs]; nlinarith
  have := (sq_le_sq₀ (mul_nonneg h2p.le (abs_nonneg _)) d0).mp hs
  rw [one_div_mul_eq_div]; exact (le_div_iff₀ h2p).mpr (by linarith)

end RelativeGaussian
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder ENNReal Matrix.Norms.L2Operator

namespace Calibrated

abbrev Obs (d : Type) := EuclideanSpace ℝ d
abbrev Mat (d : Type) := Matrix d d ℝ

instance matMeasurable {d : Type} : MeasurableSpace (Mat d) :=
  inferInstanceAs (MeasurableSpace (d → d → ℝ))

instance matBorel {d : Type} [Fintype d] : BorelSpace (Mat d) :=
  inferInstanceAs (BorelSpace (d → d → ℝ))

lemma closed_psd {d : Type} [Fintype d] :
    IsClosed {a : Mat d | a.PosSemidef} := by
  have hset : {a : Mat d | a.PosSemidef} =
      {a : Mat d | aᴴ = a} ∩ ⋂ x : d → ℝ, {a : Mat d | 0 ≤ star x ⬝ᵥ (a *ᵥ x)} := by
    ext a
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [hset]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x => ?_)
  apply isClosed_le continuous_const
  unfold dotProduct Matrix.mulVec
  fun_prop

lemma measurable_sqrt {d : Type} [Fintype d] [DecidableEq d] :
    Measurable (CFC.sqrt : Mat d → Mat d) := by
  let A : Set (Mat d) := {a | 0 ≤ a}
  have hA : MeasurableSet A := by simpa [A,Matrix.nonneg_iff_posSemidef] using (closed_psd (d := d)).measurableSet
  have h₁ : Measurable (A.domRestrict (CFC.sqrt : Mat d → Mat d)) :=
    CFC.continuousOn_sqrt.domRestrict.measurable
  have h₂ : Measurable (Aᶜ.domRestrict (CFC.sqrt : Mat d → Mat d)) := by
    have eq : Aᶜ.domRestrict (CFC.sqrt : Mat d → Mat d) = fun _ => 0 :=
      funext fun a => CFC.sqrt_of_not_nonneg a.prop
    rw [eq]
    exact measurable_const
  exact (measurable_of_restrict_of_restrict_compl hA h₁ h₂)

noncomputable def normal {d : Type} [Fintype d] [DecidableEq d]
    (v : Obs d) (S : Mat d) : ProbabilityMeasure (Obs d) :=
  ⟨multivariateGaussian v S, inferInstance⟩

lemma measurable_normal {d : Type} [Fintype d] [DecidableEq d] :
    Measurable (fun p : Obs d × Mat d => normal p.1 p.2) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let f (p : (Obs d × Mat d) × Obs d) : Obs d :=
    p.1.1 + (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt p.1.2)) p.2
  have hf : Measurable f := by
    apply Measurable.add (measurable_fst.comp measurable_fst)
    change Measurable (fun p : (Obs d × Mat d) × Obs d =>
      WithLp.toLp 2 ((CFC.sqrt p.1.2) *ᵥ WithLp.ofLp p.2))
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_lambda
    intro i
    unfold Matrix.mulVec dotProduct
    apply Finset.measurable_fun_sum
    intro j _
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_sqrt.comp (measurable_snd.comp measurable_fst)))).mul
      (((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (d → ℝ))).comp measurable_snd)
  have he (p : Obs d × Mat d) :
      multivariateGaussian p.1 p.2 B = stdGaussian (Obs d) ((Prod.mk p) ⁻¹' (f ⁻¹' B)) :=
    Measure.map_apply (hf.comp measurable_prodMk_left) hB
  simp_rw [he]
  exact measurable_measure_prodMk_left (hf hB)

end Calibrated
end

section
open Real
namespace Calibrated

/-- Error budget for a fixed confidence level and M quadratic in the dimension. -/
lemma statistical_budget (n M : ℕ) (hn : 1 ≤ n) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (hM : (2000*(n:ℝ)/ε)^2 ≤ M) :
    let χ : ℝ := Real.sqrt (2*n)+4
    let ζ : ℝ := 2*χ/Real.sqrt M+2*χ^2/M
    0 ≤ ζ ∧ 3*ζ < 1 ∧ 0 ≤ 1-3*ζ ∧
    (2*n:ℝ) * (3*ζ)^2 ≤ (ε/2)^2 ∧ 3*(χ^2/(M:ℝ)) ≤ (ε/2)^2 := by
  let A := Real.sqrt (2*(n:ℝ))
  let b := Real.sqrt (M:ℝ)
  let x := (A+4)/b
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hA2 : A^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
  have hAp : 0 ≤ A := Real.sqrt_nonneg _
  have hA : 1 ≤ A := by nlinarith
  have hb2 : b^2 = (M:ℝ) := Real.sq_sqrt (by positivity)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb' : 2000*(n:ℝ)/ε ≤ b := by
    apply (sq_le_sq₀ (by positivity) hb0).mp
    simpa only [hb2] using hM
  have hb : 0 < b := lt_of_lt_of_le (by positivity : 0 < 2000*(n:ℝ)/ε) hb'
  have hcap := (div_le_iff₀ he).mp hb'
  have hxb : x*b = A+4 := div_mul_cancel₀ _ hb.ne'
  have hx0 : 0 ≤ x := div_nonneg (by positivity) hb.le
  have hxA : x*A ≤ ε/200 := by
    apply (mul_le_mul_iff_of_pos_right hb).mp
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ A from hA) hAp,
      mul_le_mul_of_nonneg_right hA hAp, mul_nonneg (sub_nonneg.mpr hA) hAp,
      show (x*A)*b = (A+4)*A by rw [mul_right_comm,hxb]]
  have hx : x ≤ ε/200 := (le_mul_of_one_le_right hx0 hA).trans hxA
  have hx1 : x ≤ 1 := by linarith
  have herr : (A+4)^2/(M:ℝ) = x^2 := by dsimp [x]; rw [div_pow,hb2]
  have hzEq : 2*(A+4)/b + 2*(A+4)^2/(M:ℝ) = 2*x+2*x^2 := by
    rw [mul_div_assoc,mul_div_assoc, herr]
  let z := 2*x+2*x^2
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz : z ≤ 4*x := by dsimp [z]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hzA : 3*z*A ≤ ε/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hz hAp]
  have hzsmall : 3*z < 1 := by linarith
  have hmean : 3*x^2 ≤ (ε/2)^2 := by
    have hx' : 2*x ≤ ε/2 := by linarith
    nlinarith [sq_le_sq₀ (a := 2*x) (b := ε/2) (by positivity) (by positivity) |>.mpr hx',
      sq_nonneg x]
  change 0 ≤ 2*(A+4)/b + 2*(A+4)^2/(M:ℝ) ∧ _
  change 0 ≤ 2*(A+4)/b + 2*(A+4)^2/(M:ℝ) ∧ 3*(2*(A+4)/b + 2*(A+4)^2/(M:ℝ)) < 1 ∧
    0 ≤ 1-3*(2*(A+4)/b + 2*(A+4)^2/(M:ℝ)) ∧
    (2*n:ℝ)*(3*(2*(A+4)/b + 2*(A+4)^2/(M:ℝ)))^2 ≤ (ε/2)^2 ∧ 3*((A+4)^2/(M:ℝ)) ≤ (ε/2)^2
  rw [hzEq,herr]
  refine ⟨hz0,hzsmall,by linarith,?_,hmean⟩
  have hs := (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hz0) hAp)
    (by positivity : (0:ℝ) ≤ ε/2)).mpr hzA
  rw [mul_pow,hA2] at hs
  exact (mul_comm _ _).le.trans hs
end Calibrated
end

section
open Matrix Finset MeasureTheory ProbabilityTheory MarkovChainCLT RelativeGaussian
open scoped Matrix MatrixOrder BigOperators ENNReal

namespace Calibrated

/-- A relative Loewner interval bounds each eigenvalue after whitening. -/
private lemma covariance_trace_interval {d : Type} [Fintype d] [DecidableEq d]
    (A S : Matrix d d ℝ) (hA : A.PosDef) (hS : S.PosDef) (a : ℝ)
    (hlo : (A - (1-a) • S).PosSemidef) (hup : ((1+a) • S - A).PosSemidef) :
    (S⁻¹ * (A-S) * S⁻¹ * (A-S)).trace ≤ (Fintype.card d : ℝ) * a^2 := by
  obtain ⟨T,e,hT,_,hAT,hST⟩ := sim_congr A S hA hS
  have hTd := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTd' := (Matrix.isUnit_iff_isUnit_det Tᴴ).mp (by simpa using hT)
  let F (M : Matrix d d ℝ) := T⁻¹ * M * T⁻¹ᴴ
  have FA : F A = diagonal e := by
    rw [hAT]
    simp only [F, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hTd, Matrix.mul_nonsing_inv _ hTd', Matrix.mul_one]
  have FS : F S = 1 := by
    rw [hST]
    simp only [F, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hTd', Matrix.mul_one]
    exact Matrix.nonsing_inv_mul _ hTd
  have Fsub (M N : Matrix d d ℝ) : F (M-N) = F M - F N := by simp [F, Matrix.mul_sub, Matrix.sub_mul]
  have Fsmul (k : ℝ) (M : Matrix d d ℝ) : F (k • M) = k • F M := by simp [F]
  have h₁ : (F (A - (1-a) • S)).PosSemidef := hlo.mul_mul_conjTranspose_same _
  have h₂ : (F ((1+a) • S - A)).PosSemidef := hup.mul_mul_conjTranspose_same _
  rw [Fsub, Fsmul, FA, FS] at h₁ h₂
  have eigB (i : d) : (e i - 1)^2 ≤ a^2 := by
    have l := h₁.diag_nonneg (i := i)
    have u := h₂.diag_nonneg (i := i)
    simp at l u
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
  rw [(relative_spectrum A S T e hT hAT hST).1]
  exact (Finset.sum_le_sum (fun i _ => eigB i)).trans_eq (by simp)

/-- One calibrated seed suffices to transfer the relative sample covariance bounds. -/
theorem calibrated_parameters {d : Type} [Fintype d] [DecidableEq d]
    (S V B : Matrix d d ℝ) (hS : S.PosDef) (hV : V.PosSemidef) (hcal : ((2:ℝ) • S - V).PosSemidef)
    (z : d → ℝ) (ζ u : ℝ) (hζ : 0 ≤ ζ) (hsmall : 3*ζ < 1)
    (h₁ : (B - (1-ζ) • (S+V)).PosSemidef) (h₂ : ((1+ζ) • (S+V) - B).PosSemidef)
    (hz : z ⬝ᵥ ((S+V)⁻¹ *ᵥ z) ≤ u) :
    (B-V).PosDef ∧
      (S⁻¹ * ((B-V)-S) * S⁻¹ * ((B-V)-S)).trace ≤ (Fintype.card d : ℝ) * (3*ζ)^2 ∧
      z ⬝ᵥ (S⁻¹ *ᵥ z) ≤ 3*u := by
  have hc : ((3:ℝ) • S - (S + V)).PosSemidef := by
    convert hcal using 1
    module
  have h₃ := hc.smul hζ
  have hlo : ((B-V) - (1-3*ζ) • S).PosSemidef := by
    convert h₁.add h₃ using 1
    module
  have hup : ((1+3*ζ) • S - (B-V)).PosSemidef := by
    convert h₂.add h₃ using 1
    module
  have hp : (B-V).PosDef := by
    have hh := (hS.smul (sub_pos.mpr hsmall)).add_posSemidef hlo
    simpa only [add_sub_cancel] using hh
  refine ⟨hp, covariance_trace_interval (B-V) S hp hS _ hlo hup, ?_⟩
  exact (BosonicLearn.loewner_inv_form_le (S+V) S (hS.add_posSemidef hV) hS 3 (by norm_num) hc z).trans
    (mul_le_mul_of_nonneg_left hz (by norm_num))

end Calibrated
end

section
open Matrix Finset MeasureTheory ProbabilityTheory MarkovChainCLT RelativeGaussian
open scoped Matrix MatrixOrder BigOperators ENNReal

namespace Calibrated
abbrev D (n : ℕ) := Fin n ⊕ Fin n
abbrev Batch (d : Type) (M : ℕ) := Fin M → Obs d

noncomputable def empiricalMean {d : Type} (M : ℕ) (y : Batch d M) : d → ℝ :=
  fun i => (1/(M:ℝ)) * ∑ j, WithLp.ofLp (y j) i

noncomputable def empiricalCov {d : Type} (M : ℕ) (y : Batch d M) : Mat d :=
  Matrix.of fun i j => (1/(M:ℝ)) * ∑ k, (WithLp.ofLp (y k) i - empiricalMean M y i) *
    (WithLp.ofLp (y k) j - empiricalMean M y j)

lemma measurable_empiricalMean {d : Type} [Fintype d] (M : ℕ) :
    Measurable (empiricalMean (d := d) M) := by
  apply measurable_pi_lambda
  intro i
  unfold empiricalMean
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  exact (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply j))

lemma measurable_empiricalCov {d : Type} [Fintype d] (M : ℕ) :
    Measurable (empiricalCov (d := d) M) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  unfold empiricalCov
  change Measurable (fun y : Batch d M => (1/(M:ℝ)) * ∑ k, (WithLp.ofLp (y k) i - empiricalMean M y i) *
    (WithLp.ofLp (y k) j - empiricalMean M y j))
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro k _
  have m (r : d) := (measurable_pi_apply r).comp ((WithLp.measurable_ofLp 2 (d → ℝ)).comp
    (measurable_pi_apply (X := fun _ : Fin M => Obs d) k))
  have m' (r : d) := (measurable_pi_apply r).comp (measurable_empiricalMean (d := d) M)
  exact ((m i).sub (m' i)).mul ((m j).sub (m' j))

noncomputable def estimate {d : Type} [Fintype d] [DecidableEq d] (M : ℕ)
    (p : Mat d × Batch d M) : ProbabilityMeasure (Obs d) :=
  normal (WithLp.toLp 2 (empiricalMean M p.2)) (empiricalCov M p.2 - p.1)

lemma measurable_estimate {d : Type} [Fintype d] [DecidableEq d] (M : ℕ) :
    Measurable (estimate (d := d) M) := by
  change Measurable ((fun p : Obs d × Mat d => normal p.1 p.2) ∘
    (fun p : Mat d × Batch d M => (WithLp.toLp 2 (empiricalMean M p.2), empiricalCov M p.2-p.1)))
  apply measurable_normal.comp
  apply Measurable.prodMk
  · exact (WithLp.measurable_toLp 2 _).comp ((measurable_empiricalMean M).comp measurable_snd)
  · apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_empiricalCov M).comp measurable_snd)))).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))

/-- A measurable certificate for TV accuracy, used before integrating over calibration. -/
def certificate {d : Type} [Fintype d] [DecidableEq d] (M : ℕ) (μ : d → ℝ) (S : Mat d) (ε : ℝ) :
    Set (Mat d × Batch d M) := {p |
  let A := empiricalCov M p.2 - p.1
  let z := empiricalMean M p.2 - μ
  A.PosDef ∧ (S⁻¹*(A-S)*S⁻¹*(A-S)).trace ≤ (ε/2)^2 ∧ z ⬝ᵥ (S⁻¹ *ᵥ z) ≤ (ε/2)^2}

lemma measurable_certificate {d : Type} [Fintype d] [DecidableEq d] (M : ℕ) (μ : d → ℝ) (S : Mat d) (ε : ℝ) :
    MeasurableSet (certificate M μ S ε) := by
  let A (p : Mat d × Batch d M) := empiricalCov M p.2 - p.1
  let z (p : Mat d × Batch d M) := empiricalMean M p.2 - μ
  have mA : Measurable A := by
    apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
    exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_empiricalCov M).comp measurable_snd)))).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
  have mz : Measurable z := ((measurable_empiricalMean M).comp measurable_snd).sub_const μ
  have pd : MeasurableSet {a : Mat d | a.PosDef} := by
    have eq : {a : Mat d | a.PosDef} = {a | a.PosSemidef} ∩ {a | a.det ≠ 0} := by
      ext a
      exact ⟨fun h => ⟨h.posSemidef,h.det_pos.ne'⟩,
        fun h => h.1.posDef_iff_det_ne_zero.mpr h.2⟩
    rw [eq]
    exact closed_psd.measurableSet.inter (isOpen_ne.preimage continuous_id.matrix_det).measurableSet
  have cf : Continuous (fun a : Mat d => (S⁻¹*(a-S)*S⁻¹*(a-S)).trace) := by fun_prop
  have cg : Continuous (fun v : d → ℝ => v ⬝ᵥ (S⁻¹ *ᵥ v)) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact (mA pd).inter ((measurableSet_le (cf.measurable.comp mA) measurable_const).inter
    (measurableSet_le (cg.measurable.comp mz) measurable_const))

lemma tv_of_certificate {d : Type} [Fintype d] [DecidableEq d] (M : ℕ) (μ : d → ℝ) (S : Mat d) (ε : ℝ)
    (he : 0 < ε) (he1 : ε < 1) (hS : S.PosDef) (p : Mat d × Batch d M) (hp : p ∈ certificate M μ S ε) :
    tvDist (estimate M p : Measure (Obs d)) (multivariateGaussian (WithLp.toLp 2 μ) S) ≤ ε := by
  let A := empiricalCov M p.2 - p.1
  let z := empiricalMean M p.2 - μ
  obtain ⟨hA,hF,hG⟩ := hp
  have f : Real.sqrt (S⁻¹*(A-S)*S⁻¹*(A-S)).trace ≤ ε/2 := (Real.sqrt_le_left (by positivity)).2 hF
  have g : Real.sqrt (z ⬝ᵥ (S⁻¹ *ᵥ z)) ≤ ε/2 := (Real.sqrt_le_left (by positivity)).2 hG
  have hu := parameter_tv_upper (WithLp.toLp 2 (empiricalMean M p.2)) (WithLp.toLp 2 μ) A S hA hS (f.trans (by linarith))
  have hz : μ - empiricalMean M p.2 = -z := by dsimp [z]; abel
  change tvDist (multivariateGaussian _ _) _ ≤ _
  apply hu.trans
  change 1 / Real.sqrt 2 * max _ (Real.sqrt ((μ-empiricalMean M p.2) ⬝ᵥ (S⁻¹ *ᵥ (μ-empiricalMean M p.2)))) ≤ ε
  rw [hz, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have h := mul_le_mul_of_nonneg_left (max_le f g) (by positivity : 0 ≤ 1 / Real.sqrt 2)
  refine h.trans ?_
  have hr : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (x := 2) (by norm_num),Real.sqrt_nonneg 2]
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hr
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ ε/2 by positivity)]

lemma conditional_success (n M : ℕ) (hn : 1 ≤ n) (hM1 : 1 ≤ M) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (hM : (2000*(n:ℝ)/ε)^2 ≤ M) (μ : D n → ℝ) (S V : Mat (D n))
    (hS : S.PosDef) (hV : V.PosSemidef) (hcal : ((2:ℝ) • S - V).PosSemidef) :
    ENNReal.ofReal (5/6) ≤
      (Measure.pi (fun _ : Fin M => multivariateGaussian (WithLp.toLp 2 μ) (S+V)))
        (Prod.mk V ⁻¹' certificate M μ S ε) := by
  have hc := BosonicLearn.gaussian_sample_concentration M hM1 4 (by norm_num) μ (S+V) (hS.add_posSemidef hV)
  have hp : ENNReal.ofReal (5/6) ≤ 1-ENNReal.ofReal (3*Real.exp (- (4:ℝ)^2/2)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (4:ℝ)^2/2 = 8 := by norm_num
    rw [neg_div, hpow, Real.exp_neg]
    have hx := Real.add_one_le_exp (4:ℝ)
    have h8 : 25 ≤ Real.exp 8 := by
      rw [show (8:ℝ) = 4+4 by norm_num,Real.exp_add]
      nlinarith [mul_le_mul_of_nonneg_left (show 5 ≤ Real.exp 4 by linarith) (Real.exp_pos 4).le]
    have hi := (inv_anti₀ (by norm_num : (0:ℝ)<25) h8)
    norm_num at hi ⊢
    linarith
  apply hp.trans (hc.trans (measure_mono ?_))
  intro y hy
  let χ : ℝ := Real.sqrt (2*n)+4
  let ζ : ℝ := 2*χ/Real.sqrt M+2*χ^2/M
  change (empiricalMean M y - μ) ⬝ᵥ ((S+V)⁻¹ *ᵥ (empiricalMean M y - μ)) ≤ χ^2/M ∧
    (empiricalCov M y - (1-ζ) • (S+V)).PosSemidef ∧ ((1+ζ) • (S+V) - empiricalCov M y).PosSemidef at hy
  obtain ⟨hz0,hzs,_,hcov,hmean⟩ := statistical_budget n M hn ε he he1 hM
  obtain ⟨hpd,htrace,hquad⟩ := calibrated_parameters S V (empiricalCov M y) hS hV hcal
    (empiricalMean M y-μ) ζ (χ^2/M) hz0 hzs hy.2.1 hy.2.2 hy.1
  refine ⟨hpd,htrace.trans ?_, hquad.trans hmean⟩
  simpa [D,ζ,χ,Fintype.card_sum, two_mul] using hcov
end Calibrated
end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped ENNReal

namespace Calibrated

abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def takeHist {O : Type} {L t : ℕ} (h : L ≤ t) (x : Hist O t) : Hist O L :=
  fun i => x (Fin.castLE h i)

def lastHist {O : Type} (L M : ℕ) (x : Hist O (L+M)) : Hist O M :=
  fun i => x (Fin.natAdd L i)

lemma measurable_take {O : Type} [MeasurableSpace O] {L t : ℕ} (h : L ≤ t) :
    Measurable (takeHist (O := O) h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_last {O : Type} [MeasurableSpace O] (L M : ℕ) :
    Measurable (lastHist (O := O) L M) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def snocHist {O : Type} {t : ℕ} (p : Hist O t × O) : Hist O (t+1) :=
  Fin.snoc (α := fun _ => O) p.1 p.2

lemma measurable_snoc {O : Type} [MeasurableSpace O] (t : ℕ) : Measurable (snocHist (O := O) (t := t)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocHist] using (measurable_snd : Measurable (Prod.snd : Hist O t × O → O))
  · simp only [snocHist,Fin.snoc_castSucc]
    exact ((measurable_pi_apply (X := fun _ : Fin t => O) j).comp measurable_fst)

private lemma take_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    takeHist (Nat.le_add_right L (k+1)) (snocHist (b,o)) = takeHist (Nat.le_add_right L k) b := by
  funext i
  change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.castLE (Nat.le_add_right L k) i)) = _
  exact Fin.snoc_castSucc (α := fun _ => O) o _ _

private lemma last_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    lastHist L (k+1) (snocHist (b,o)) = snocHist (lastHist L k b, o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => O) b o (Fin.last (L+k)) = Fin.snoc (α := fun _ => O) _ _ (Fin.last k)
    simp
  · change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.natAdd L j)) = Fin.snoc (α := fun _ => O) _ _ (Fin.castSucc j)
    simp only [Fin.snoc_castSucc]
    rfl

lemma seq_probability {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw κ t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hκ ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (measurable_snoc t).aemeasurable

private lemma snoc_pi {O : Type} [MeasurableSpace O] (P : Measure O) [IsProbabilityMeasure P]
    (k : ℕ) (f : Hist O (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, ∫⁻ o, f (snocHist (b,o)) ∂P ∂Measure.pi (fun _ : Fin k => P)) =
    ∫⁻ x, f x ∂Measure.pi (fun _ : Fin (k+1) => P) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => O) (Fin.last k)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) (Fin.last k)).symm
  have hm : ((P.prod (Measure.pi (fun _ : Fin k => P))).map e.symm) = _ := h.map_eq
  rw [← hm,lintegral_map hf e.symm.measurable]
  calc
    _ = ∫⁻ p, f (snocHist (p.2,p.1)) ∂(P.prod (Measure.pi fun _ : Fin k => P)) :=
      (lintegral_prod_symm' _ ((hf.comp (measurable_snoc k)).comp measurable_swap)).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      simp [e,snocHist,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- The law of a repeated final measurement is an iid statistical experiment conditional on its prefix. -/
theorem integral_repeated {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (L : ℕ) (hL : L ≤ N) (K : Kernel (Hist O L) O) [IsMarkovKernel K]
    (hpost : ∀ (t : Fin N) (h : L ≤ t) (x : Hist O t), κ t x = K (takeHist h x))
    (k : ℕ) (hk : L+k ≤ N) (f : Hist O L × Hist O k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) hk) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin k => K h)) ∂sequentialLaw κ L hL := by
  induction k with
  | zero =>
    apply lintegral_congr
    intro h
    rw [Measure.pi_of_empty (fun _ : Fin 0 => K h) (lastHist L 0 h), lintegral_dirac']
    · rfl
    · exact hf.comp measurable_prodMk_left
  | succ k ih =>
    let g (p : Hist O L × Hist O k) := ∫⁻ o, f (p.1,snocHist (p.2,o)) ∂K p.1
    have hinner : Measurable (fun p : (Hist O L × Hist O k) × O => f (p.1.1, snocHist (p.1.2,p.2))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snoc k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hg : Measurable g := hinner.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
    have := seq_probability κ hκ (L+k) (by omega)
    have := hκ ⟨L+k,hk⟩
    have hb : Measurable (fun x : Hist O (L+(k+1)) => f (takeHist (Nat.le_add_right L (k+1)) x,lastHist L (k+1) x)) :=
      hf.comp ((measurable_take _).prodMk (measurable_last _ _))
    change (∫⁻ x, f _ ∂((sequentialLaw κ (L+k) _ ⊗ₘ κ ⟨L+k,hk⟩).map snocHist)) = _
    refine (lintegral_map hb (measurable_snoc (L+k))).trans ?_
    refine (Measure.lintegral_compProd (hb.comp (measurable_snoc (L+k)))).trans ?_
    simp only [Function.comp_apply, hpost ⟨L+k,hk⟩ (Nat.le_add_right L k)]
    refine Eq.trans (b := ∫⁻ x, g (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) (by omega)) ?_ ?_
    · apply lintegral_congr
      intro x
      apply lintegral_congr
      intro o
      rw [take_snoc L k x o,last_snoc L k x o]
    rw [ih (by omega) g hg]
    apply lintegral_congr
    intro h
    exact snoc_pi (K h) k (fun y => f (h,y)) (hf.comp measurable_prodMk_left)
end Calibrated
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace Calibrated

/-- Retain the prefix of a scheme and repeat its last measurement using that prefix. -/
noncomputable def repeatReadout {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) : AdaptiveScheme n (L+M) O where
  povm t x := if h : (t:ℕ) < L then R.povm ⟨t,Nat.lt_succ_of_lt h⟩ x
    else R.povm (Fin.last L) (takeHist (le_of_not_gt h) x)
  round ρ t := if h : (t:ℕ) < L then R.round ρ ⟨t,Nat.lt_succ_of_lt h⟩
    else (R.round ρ (Fin.last L)).comap (takeHist (le_of_not_gt h)) (measurable_take _)
  round_markov ρ t := by
    split
    · exact R.round_markov ρ _
    · have := R.round_markov ρ (Fin.last L)
      infer_instance
  round_born ρ hρ t x := by
    split
    · exact R.round_born ρ hρ _ _
    · simp only [Kernel.comap_apply]
      exact R.round_born ρ hρ _ _

lemma gaussian_repeat {n L M : ℕ}
    (R : AdaptiveScheme n (L+1) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (hR : IsGaussianScheme R) : IsGaussianScheme (repeatReadout R M) := by
  intro t x
  dsimp [repeatReadout]
  split
  · exact hR _ _
  · exact hR _ _

private lemma prefix_eq {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (t : ℕ) (ht : t ≤ L) :
    sequentialLaw ((repeatReadout R M).round ρ) t (ht.trans (Nat.le_add_right L M)) =
    sequentialLaw (R.round ρ) t (ht.trans (Nat.le_succ L)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [sequentialLaw]
    rw [ih (Nat.le_of_succ_le ht)]
    simp only [repeatReadout, dif_pos (show t<L by omega)]

theorem repeated_integral {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (f : Hist O L × Hist O M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L M) x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ (Fin.last L) h))
      ∂sequentialLaw (R.round ρ) L (Nat.le_succ L) := by
  have := R.round_markov ρ (Fin.last L)
  rw [← prefix_eq R M ρ L le_rfl]
  apply integral_repeated ((repeatReadout R M).round ρ) ((repeatReadout R M).round_markov ρ)
    L (Nat.le_add_right L M) (R.round ρ (Fin.last L)) _ M le_rfl f hf
  intro t ht x
  simp only [repeatReadout,dif_neg (not_lt.mpr ht),Kernel.comap_apply]

end Calibrated
end

section
open BosonicResources BosonicLearn MeasureTheory ProbabilityTheory MarkovChainCLT
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix

namespace Calibrated

lemma two_stage (n L M : ℕ) (hn : 1 ≤ n) (hM1 : 1 ≤ M) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (hM : (2000*(n:ℝ)/ε)^2 ≤ M) (R : AdaptiveScheme n (L+1) (Obs (D n)))
    (V : Hist (Obs (D n)) L → Mat (D n)) (hV : ∀ i j, Measurable (fun h => V h i j))
    (hread : ∀ h, IsGaussianMeasurement (R.povm (Fin.last L) h) (V h)) :
    ∃ est : Kernel (Hist (Obs (D n)) (L+M)) (ProbabilityMeasure (Obs (D n))), IsMarkovKernel est ∧
    ∀ (ρ : State (Occupation (Fin n))) (μ : D n → ℝ) (S : Mat (D n)),
      IsGaussianState ρ μ S →
      ENNReal.ofReal (5/6) ≤ (sequentialLaw (R.round ρ.coefficients) L (Nat.le_succ L))
        {h | ((2:ℝ) • S-V h).PosSemidef} →
      ENNReal.ofReal (2/3) ≤ ∫⁻ x, est x {ν | tvDist (ν : Measure (Obs (D n)))
        (multivariateGaussian (WithLp.toLp 2 μ) S) ≤ ε} ∂transcriptLaw (repeatReadout R M) ρ.coefficients := by
  let T := Hist (Obs (D n)) L
  let Y := Hist (Obs (D n)) M
  let obs (p : T × Y) : Mat (D n) × Y := (V p.1, p.2)
  have mv : Measurable V := measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hV i)
  have mobs : Measurable obs := (mv.comp measurable_fst).prodMk measurable_snd
  let splitHist (x : Hist (Obs (D n)) (L+M)) : T × Y := (takeHist (Nat.le_add_right L M) x,lastHist L M x)
  have msplit : Measurable splitHist := (measurable_take _).prodMk (measurable_last _ _)
  let estf := estimate M ∘ obs ∘ splitHist
  have mest : Measurable estf := (measurable_estimate _).comp (mobs.comp msplit)
  refine ⟨Kernel.deterministic estf mest,inferInstance,?_⟩
  intro ρ μ S hρ hcal
  let π := sequentialLaw (R.round ρ.coefficients) L (Nat.le_succ L)
  let K := R.round ρ.coefficients (Fin.last L)
  let G : Set T := {h | ((2:ℝ) • S-V h).PosSemidef}
  have mG : MeasurableSet G := by
    apply MeasurableSet.preimage closed_psd.measurableSet
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact measurable_const.sub (hV i j)
  let B := obs ⁻¹' certificate M μ S ε
  have mB : MeasurableSet B := mobs (measurable_certificate M μ S ε)
  let f : T × Y → ℝ≥0∞ := B.indicator (fun _ => 1)
  have mf : Measurable f := measurable_const.indicator mB
  have hS := (gaussian_overlap ρ ρ μ μ S S hρ hρ).1
  have hgood (h : T) (hh : h ∈ G) :
      ENNReal.ofReal (5/6) ≤ ∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => K h) := by
    have hl : K h = multivariateGaussian (WithLp.toLp 2 μ) (S+V h) :=
      (R.round_born _ ρ.density _ _).trans (gaussian_measurement_law _ _ (hread h) ρ μ S hρ)
    obtain ⟨seed,hs,_⟩ := hread h
    have hpsd := (gaussian_overlap (seed 0) (seed 0) _ _ _ _ (hs 0) (hs 0)).1.posSemidef
    have hm : MeasurableSet (Prod.mk h ⁻¹' B) := measurable_prodMk_left mB
    have hi (y : Y) : f (h,y) = (Prod.mk h ⁻¹' B).indicator (fun _ => (1:ℝ≥0∞)) y := by
      by_cases hy : (h,y) ∈ B <;> simp [f,Set.indicator,hy]
    simp_rw [hi]
    rw [lintegral_indicator_const hm,one_mul,hl]
    exact conditional_success n M hn hM1 ε he he1 hM μ S (V h) hS hpsd hh
  have hprefix : ENNReal.ofReal (5/6) ≤ π G := hcal
  have joint : ENNReal.ofReal (2/3) ≤ ∫⁻ x, f (splitHist x) ∂transcriptLaw (repeatReadout R M) ρ.coefficients := by
    rw [show (∫⁻ x, f (splitHist x) ∂transcriptLaw (repeatReadout R M) ρ.coefficients) =
      (∫⁻ h, ∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => K h) ∂π) from repeated_integral R M ρ.coefficients f mf]
    calc
      _ ≤ ENNReal.ofReal (5/6) * ENNReal.ofReal (5/6) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/6)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ ≤ ENNReal.ofReal (5/6) * π G := mul_le_mul_right hprefix _
      _ = ∫⁻ h, G.indicator (fun _ => ENNReal.ofReal (5/6)) h ∂π := (lintegral_indicator_const mG _).symm
      _ ≤ _ := lintegral_mono fun h => by
        by_cases hh : h ∈ G
        · simpa [hh] using hgood h hh
        · simp [Set.indicator_of_notMem hh]
  apply joint.trans (lintegral_mono ?_)
  intro x
  change f (splitHist x) ≤ Measure.dirac (estf x) {ν | tvDist (ν : Measure (Obs (D n))) (multivariateGaussian (WithLp.toLp 2 μ) S) ≤ ε}
  by_cases h : splitHist x ∈ B
  · have hh := tv_of_certificate M μ S ε he he1 hS (obs (splitHist x)) h
    rw [Measure.dirac_apply_of_mem (show estf x ∈ _ from hh)]
    simp [f,h]
  · simp [f,h]

end Calibrated
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open MarkovChainCLT (tvDist)
open scoped ENNReal Matrix

open BosonicResources Calibrated

/-- The adaptive Gaussian upper bound in Theorem 1, stated independently of its
collective lower bound. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ E : ℝ, 16 ≤ E →
      ∃ N : ℕ, (N : ℝ) ≤ C * ((n : ℝ) ^ 2 / ε ^ 2 +
          ((n : ℝ) + Real.log (Real.log (Real.log E))) * Real.log (Real.log E)) ∧
        ∃ Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)), IsGaussianScheme Sch ∧
          ∃ est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n))
              (ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n))),
            IsMarkovKernel est ∧
            ∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
                (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
              IsGaussianState ρ μ S →
              (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
              ENNReal.ofReal (2 / 3) ≤
                ∫⁻ x, est x {ν | tvDist (ν : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
                  (multivariateGaussian (WithLp.toLp 2 μ) S) ≤ ε} ∂(transcriptLaw Sch ρ.coefficients) := by
  obtain ⟨A,hA,h⟩ := adaptive_seed_calibration
  refine ⟨A+4000001, by positivity, ?_⟩
  intro n hn ε he he1 E hE
  obtain ⟨L,hL,R,hR,V,mV,hr,hs⟩ := h n hn E hE
  let q := (n:ℝ)^2/ε^2
  let b := ((n:ℝ) + Real.log (Real.log (Real.log E)))*Real.log (Real.log E)
  let M : ℕ := ⌈(2000*(n:ℝ)/ε)^2⌉₊
  have hM := Nat.le_ceil ((2000*(n:ℝ)/ε)^2)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : 1 ≤ q := by
    apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (by positivity : 0 ≤ (n:ℝ)),
      mul_nonneg (sub_nonneg.mpr he1.le) he.le]
  have hb : 0 ≤ b := by
    have hlog : Real.exp 1 ≤ Real.log E := by
      have h16 := Real.log_le_log (by norm_num : (0:ℝ)<16) hE
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow] at h16
      norm_num at h16
      linarith only [h16,Real.log_two_gt_d9,Real.exp_one_lt_d9]
    have hlog' := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hlog)).mpr hlog
    dsimp [b]
    exact mul_nonneg (add_nonneg (by positivity) (Real.log_nonneg hlog')) (by linarith)
  have heq : (2000*(n:ℝ)/ε)^2 = 4000000*q := by dsimp [q]; ring
  have hM1 : 1 ≤ M := by
    by_contra! hnM
    have : M=0 := by omega
    change (2000*(n:ℝ)/ε)^2 ≤ (M:ℝ) at hM
    rw [this,Nat.cast_zero,heq] at hM
    linarith
  have hM' := Nat.ceil_lt_add_one (sq_nonneg (2000*(n:ℝ)/ε))
  change (M:ℝ) < _ at hM'
  refine ⟨L+M,?_,repeatReadout R M, gaussian_repeat R hR,?_⟩
  · rw [Nat.cast_add]
    change (L:ℝ)+(M:ℝ) ≤ (A+4000001)*(q+b)
    change (L:ℝ) ≤ A*b at hL
    rw [heq] at hM'
    nlinarith [mul_nonneg hA.le (show 0 ≤ q by linarith)]
  · obtain ⟨est,hm,good⟩ := two_stage n L M hn hM1 ε he he1 hM R V mV hr
    exact ⟨est,hm,fun ρ μ S hρ hcov => good ρ μ S hρ (hs ρ μ S hρ hcov)⟩
    
end
