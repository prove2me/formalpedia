-- Prove2me | solution 2 for AdaptiveRefresh.Main.contractive_freedman
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-07T21:30:30.615945+00:00
-- url     : https://prove2.me/submissions/da2dc573-aace-4dcf-92b5-bce6b9025b0d

import Definitions.hex_9f.hex_40.Def_AdaptiveRefresh_Main_MatrixProcess
import Theorems.hex_71.hex_2d.Thm_TroppMatrixConcentration_ch3_probabilistic_lieb
import Theorems.hex_1b.hex_02.Thm_TroppMatrixConcentration_bernstein_mgf_cgf
import Theorems.hex_46.hex_08.Thm_TroppMatrixConcentration_ch8_trace_exp_monotone
import Theorems.hex_66.hex_22.Thm_TroppMatrixConcentration_ch3_tail_spectral_comparison
import Theorems.hex_75.hex_ef.Thm_QAlgorithms_Papers_Independent_Renew46_P38_contractiveTrace

set_option autoImplicit false

open MeasureTheory ProbabilityTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators RealInnerProductSpace Matrix

section ContractiveFreedmanHelpers

open TroppMatrixConcentration QAlgorithms.Papers.Independent.Renew46.P38

private abbrev Mat (d : ℕ) := Fin d → Fin d → ℝ

private def toC {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  A.map Complex.ofReal

@[simp] private lemma toC_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d) :
    toC A u v = (A u v : ℂ) := rfl

private lemma toC_zero {d : ℕ} : toC (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext u v; simp

private lemma toC_one {d : ℕ} : toC (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext u v; by_cases h : u = v <;> simp [Matrix.one_apply, h]

private lemma toC_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toC (A + B) = toC A + toC B := by
  ext u v; simp

private lemma toC_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toC (A - B) = toC A - toC B := by
  ext u v; simp

private lemma toC_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    toC (-A) = -toC A := by
  ext u v; simp

private lemma toC_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    toC (c • A) = c • toC A := by
  ext u v; simp [Complex.real_smul]

private lemma toC_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    toC (A * B) = toC A * toC B := by
  ext u v; simp [Matrix.mul_apply]

private lemma toC_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (toC A)ᴴ = toC Aᵀ := by
  ext u v; simp

private lemma isHermitian_toC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (toC A).IsHermitian := by
  rw [Matrix.IsHermitian, toC_conjTranspose, hA.eq]

private lemma quadForm_toC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (z : Fin d → ℂ) :
    (∑ u, ∑ v, star (z u) * toC A u v * z v) =
      (((∑ u, ∑ v, (z u).re * A u v * (z v).re) +
        (∑ u, ∑ v, (z u).im * A u v * (z v).im) : ℝ) : ℂ) := by
  have him : (∑ u, ∑ v, ((z u).re * (z v).im - (z u).im * (z v).re) * A u v) = 0 := by
    have h1 : (∑ u, ∑ v, (z u).re * (z v).im * A u v) =
        ∑ u, ∑ v, (z u).im * (z v).re * A u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      have := congrArg (fun M => M v u) hA.eq
      simp only [Matrix.transpose_apply] at this
      rw [this]; ring
    simp_rw [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  apply Complex.ext
  · simp [Finset.sum_add_distrib]
  · rw [Complex.ofReal_im]
    simp only [Complex.im_sum]
    calc (∑ u, ∑ v, (star (z u) * toC A u v * z v).im)
        = ∑ u, ∑ v, ((z u).re * (z v).im - (z u).im * (z v).re) * A u v := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simp; ring
      _ = 0 := him

private lemma loewner_to_loewnerLE {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : Loewner A B) :
    loewnerLE (toC A) (toC B) := by
  have hBA : (B - A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, hB.eq, hA.eq]
  rw [loewnerLE, ← toC_sub]
  refine ⟨isHermitian_toC hBA, fun x => ?_⟩
  have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * toC (B - A) i j * xj) =
      ∑ i, ∑ j, star (x i) * toC (B - A) i j * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype _ _ (fun _ => by simp)
  rw [hsum, quadForm_toC hBA, Complex.nonneg_iff]
  refine ⟨?_, by simp⟩
  simp only [Complex.ofReal_re, Matrix.sub_apply]
  have hform : ∀ f : Fin d → ℝ, 0 ≤ ∑ u, ∑ v, f u * (B u v - A u v) * f v := fun f => by
    calc 0 ≤ (∑ u, ∑ v, f u * B u v * f v) - (∑ u, ∑ v, f u * A u v * f v) :=
          sub_nonneg.mpr (hAB f)
      _ = _ := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  exact add_nonneg (hform _) (hform _)

private lemma opNorm_eq_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    opNorm A = ‖A‖ := rfl

private lemma opNorm_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    opNorm Aᵀ = opNorm A := by
  rw [opNorm_eq_norm, opNorm_eq_norm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose A

private lemma abs_entry_le_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d) :
    |A u v| ≤ opNorm A := by
  rw [opNorm_eq_norm]
  let eu : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single u 1)
  let ev : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single v 1)
  have heu : ‖eu‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [eu, Pi.single_apply]
  have hev : ‖ev‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ev, Pi.single_apply]
  have hinner : A u v = ⟪eu, Matrix.toEuclideanCLM (𝕜 := ℝ) A ev⟫ := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [eu, ev, dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hinner, ← Real.norm_eq_abs]
  calc ‖⟪eu, Matrix.toEuclideanCLM (𝕜 := ℝ) A ev⟫‖
      ≤ ‖eu‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ev‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖ev‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖A‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        nlinarith [norm_nonneg A]

private lemma loewner_smul_one_of_opNorm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {c : ℝ} (hc : opNorm A ≤ c) : Loewner A (c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro x
  let ex : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have h1 : (∑ u, ∑ v, x u * A u v * x v) = ⟪ex, Matrix.toEuclideanCLM (𝕜 := ℝ) A ex⟫ := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ex]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have h2 : (∑ u, ∑ v, x u * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) u v * x v) = c * ‖ex‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ex,
      Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [h1, h2]
  calc ⟪ex, Matrix.toEuclideanCLM (𝕜 := ℝ) A ex⟫
      ≤ ‖ex‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A ex‖ := real_inner_le_norm _ _
    _ ≤ ‖ex‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖ex‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = opNorm A * ‖ex‖ ^ 2 := by
        rw [opNorm_eq_norm, Matrix.l2_opNorm_toEuclideanCLM]; ring
    _ ≤ c * ‖ex‖ ^ 2 := by gcongr

private lemma real_cfc_sub_const_exp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian) :
    cfc (fun t : ℝ => Real.exp t - 1) M = matrixExp M - 1 := by
  have hMsa : IsSelfAdjoint M := hM
  rw [cfc_sub (f := Real.exp) (g := fun _ => (1 : ℝ)) M, CFC.real_exp_eq_normedSpace_exp hMsa,
    cfc_const_one ℝ M]
  rfl

private lemma traceExp_add_smul_one {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    traceExp (M + c • (1 : Matrix (Fin d) (Fin d) ℂ)) = Real.exp c * traceExp M := by
  let _instQ : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hcomm : Commute M (c • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    simp [Commute, SemiconjBy]
  have halg : c • (1 : Matrix (Fin d) (Fin d) ℂ) =
      algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c :=
    (Algebra.algebraMap_eq_smul_one c).symm
  have hsa : IsSelfAdjoint (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c) := by
    rw [isSelfAdjoint_iff, Algebra.algebraMap_eq_smul_one, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have hexp_c : NormedSpace.exp (c • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (Real.exp c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [halg, ← CFC.real_exp_eq_normedSpace_exp hsa, cfc_algebraMap,
      Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [traceExp, matrixExp, NormedSpace.exp_add_of_commute hcomm, hexp_c]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

private lemma traceExp_conj_le {d : ℕ} [NeZero d] (M P : Matrix (Fin d) (Fin d) ℂ)
    (hM : M.IsHermitian) (hP : loewnerLE (P * Pᴴ) 1) :
    traceExp (P * M * Pᴴ) ≤ traceExp M + (d : ℝ) := by
  have hPMP : (P * M * Pᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  have hcont : ContinuousOn (fun t : ℝ => Real.exp t - 1) Set.univ :=
    (Real.continuous_exp.sub continuous_const).continuousOn
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => Real.exp t - 1) :=
    ConvexOn.sub convexOn_exp (concaveOn_const 1 convex_univ)
  have hj := contractiveTrace Set.univ (fun t : ℝ => Real.exp t - 1)
    Set.ordConnected_univ hcont hconv (Set.mem_univ 0) (by simp) d 1 (NeZero.pos d) le_rfl
  let x : Fin 1 → Matrix (Fin d) (Fin d) ℂ := fun _ => M
  let a : Fin 1 → Matrix (Fin d) (Fin d) ℂ := fun _ => Pᴴ
  have hcol : (1 - columnSquares a).PosSemidef := by
    have heq : columnSquares a = P * Pᴴ := by
      simp [columnSquares, a, Matrix.star_eq_conjTranspose]
    rw [heq]; exact hP
  have hj_app := hj x a (fun _ => ⟨hM, Set.subset_univ _⟩) (by simpa using hcol)
  simp only [combination, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    x, a, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at hj_app
  rw [real_cfc_sub_const_exp (P * M * Pᴴ) hPMP,
    real_cfc_sub_const_exp M hM] at hj_app
  simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
    Complex.natCast_re, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at hj_app
  have hPP_psd : (P * Pᴴ).PosSemidef := by
    simpa using (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)).conjTranspose_mul_mul_same Pᴴ
  have hPP_re : 0 ≤ (Matrix.trace (P * Pᴴ)).re := by
    have := hPP_psd.trace_nonneg
    rw [Complex.nonneg_iff] at this
    exact this.1
  let S : Matrix (Fin d) (Fin d) ℂ := cfc (fun t : ℝ => Real.exp (t / 2)) M
  have hS_herm : S.IsHermitian := IsSelfAdjoint.cfc
  have hSS : S * S = matrixExp M := by
    have hMsa : IsSelfAdjoint M := hM
    dsimp [S]
    rw [← cfc_mul (fun t : ℝ => Real.exp (t / 2)) (fun t : ℝ => Real.exp (t / 2)) M]
    have hfun : (fun t : ℝ => Real.exp (t / 2) * Real.exp (t / 2)) = Real.exp := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    rw [hfun, CFC.real_exp_eq_normedSpace_exp hMsa]; rfl
  have hPnorm : ‖P‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose P, ← Matrix.l2_opNorm_toEuclideanCLM Pᴴ]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    let fv : Fin d →₀ ℂ := Finsupp.equivFunOnFinite.symm v.ofLp
    have hfv : ∀ i, fv i = v.ofLp i := fun _ => rfl
    have hlo := hP.2 fv
    have hsum : (fv.sum fun i xi => fv.sum fun j xj => star xi * (1 - P * Pᴴ) i j * xj) =
        ∑ i, ∑ j, star (v.ofLp i) * (1 - P * Pᴴ) i j * v.ofLp j := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype _ _ (fun _ => by simp [hfv])
    rw [hsum, Complex.nonneg_iff] at hlo
    have hre := hlo.1
    have hv_sq : ‖v‖ ^ 2 = (∑ i, star (v.ofLp i) * v.ofLp i).re := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Complex.sq_norm, Complex.normSq_apply]
    have hPv_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Pᴴ v‖ ^ 2 =
        (∑ i, ∑ j, star (v.ofLp i) * (P * Pᴴ) i j * v.ofLp j).re := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (∑ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Pᴴ v).ofLp i‖ ^ 2) =
          (∑ i, star ((Pᴴ *ᵥ v.ofLp) i) * (Pᴴ *ᵥ v.ofLp) i).re := by
        simp [Matrix.ofLp_toEuclideanCLM, Complex.sq_norm, Complex.normSq_apply]
      rw [h1]; congr 1
      calc (∑ i, star ((Pᴴ *ᵥ v.ofLp) i) * (Pᴴ *ᵥ v.ofLp) i)
          = star (Pᴴ *ᵥ v.ofLp) ⬝ᵥ (Pᴴ *ᵥ v.ofLp) := rfl
        _ = (star v.ofLp ᵥ* P) ⬝ᵥ (Pᴴ *ᵥ v.ofLp) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star v.ofLp ⬝ᵥ (P *ᵥ (Pᴴ *ᵥ v.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v.ofLp ⬝ᵥ ((P * Pᴴ) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = ∑ i, ∑ j, star (v.ofLp i) * (P * Pᴴ) i j * v.ofLp j := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hone : (∑ i, ∑ j, star (v.ofLp i) * (1 : Matrix (Fin d) (Fin d) ℂ) i j * v.ofLp j).re = ‖v‖ ^ 2 := by
      rw [hv_sq]
      simp [Matrix.one_apply]
    have hsplit : (∑ i, ∑ j, star (v.ofLp i) * (1 - P * Pᴴ) i j * v.ofLp j).re =
        ‖v‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Pᴴ v‖ ^ 2 := by
      rw [← hone, hPv_sq, ← Complex.sub_re, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.sub_apply]; ring
    rw [hsplit] at hre
    have h1sq : (1 : ℝ) ^ 2 = 1 := one_pow 2
    linarith
  have hPtP : (1 - Pᴴ * P).PosSemidef := by
    have hHerm : (1 - Pᴴ * P).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    refine ⟨hHerm, fun fv => ?_⟩
    have hsum : (fv.sum fun i xi => fv.sum fun j xj => star xi * (1 - Pᴴ * P) i j * xj) =
        ∑ i, ∑ j, star (fv i) * (1 - Pᴴ * P) i j * fv j := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype _ _ (fun _ => by simp)
    rw [hsum]
    let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i => fv i)
    have hv_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P v‖ ≤ ‖v‖ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P v‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖P‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ 1 * ‖v‖ := by gcongr
        _ = ‖v‖ := one_mul _
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hv_norm
    have him : (∑ i, ∑ j, star (fv i) * (1 - Pᴴ * P) i j * fv j).im = 0 := by
      have hconj := hHerm.eq
      have h2 : (∑ i, ∑ j, star (fv i) * (1 - Pᴴ * P) i j * fv j) =
          star (∑ i, ∑ j, star (fv i) * (1 - Pᴴ * P) i j * fv j) := by
        simp only [star_sum, star_mul, star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hji := congrArg (fun M => M i j) hconj
        simp only [Matrix.conjTranspose_apply] at hji
        rw [← hji]; ring
      exact Complex.conj_eq_iff_im.mp h2.symm
    have hre_diff : (∑ i, ∑ j, star (fv i) * (1 - Pᴴ * P) i j * fv j).re =
        ‖v‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 := by
      have hv1 : ‖v‖ ^ 2 = (∑ i, ∑ j, star (fv i) * (1 : Matrix (Fin d) (Fin d) ℂ) i j * fv j).re := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, Matrix.one_apply, Complex.sq_norm, Complex.normSq_apply]
      have hv2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P v‖ ^ 2 =
          (∑ i, ∑ j, star (fv i) * (Pᴴ * P) i j * fv j).re := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : (∑ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) P v).ofLp i‖ ^ 2) =
            (∑ i, star ((P *ᵥ (fun k => fv k)) i) * (P *ᵥ (fun k => fv k)) i).re := by
          simp [v, Complex.sq_norm, Complex.normSq_apply]
        rw [h1]; congr 1
        calc (∑ i, star ((P *ᵥ (fun k => fv k)) i) * (P *ᵥ (fun k => fv k)) i)
            = star (P *ᵥ (fun k => fv k)) ⬝ᵥ (P *ᵥ (fun k => fv k)) := rfl
          _ = (star (fun k => fv k) ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ (fun k => fv k)) := by
              rw [Matrix.star_mulVec]
          _ = star (fun k => fv k) ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ (fun k => fv k))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star (fun k => fv k) ⬝ᵥ ((Pᴴ * P) *ᵥ (fun k => fv k)) := by rw [Matrix.mulVec_mulVec]
          _ = ∑ i, ∑ j, star (fv i) * (Pᴴ * P) i j * fv j := by
              simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hv1, hv2, ← Complex.sub_re, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.sub_apply]; ring
    rw [Complex.nonneg_iff]
    exact ⟨by linarith, him.symm⟩
  have hS_conj := hPtP.conjTranspose_mul_mul_same S
  have hS_re : 0 ≤ (Matrix.trace (Sᴴ * (1 - Pᴴ * P) * S)).re := by
    have := hS_conj.trace_nonneg
    rw [Complex.nonneg_iff] at this
    exact this.1
  rw [hS_herm.eq] at hS_re
  have htr : Matrix.trace (S * (1 - Pᴴ * P) * S) =
      Matrix.trace (matrixExp M) - Matrix.trace (P * matrixExp M * Pᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, hSS]
    congr 1
    rw [← hSS, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm S,
      Matrix.mul_assoc, Matrix.trace_mul_comm Pᴴ]
    simp only [Matrix.mul_assoc]
  rw [htr, Complex.sub_re] at hS_re
  change 0 ≤ traceExp M - (Matrix.trace (P * matrixExp M * Pᴴ)).re at hS_re
  change traceExp (P * M * Pᴴ) - (d : ℝ) ≤
    (Matrix.trace (P * matrixExp M * Pᴴ)).re - (Matrix.trace (P * Pᴴ)).re at hj_app
  change traceExp (P * M * Pᴴ) ≤ traceExp M + (d : ℝ)
  linarith

private lemma lambdaMax_toC_le_of_loewner {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) {c : ℝ} (hc : Loewner A (c • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    lambdaMax (toC A) ≤ c := by
  have hC : (toC A).IsHermitian := isHermitian_toC hA
  rw [lambdaMax, hC.spectrum_real_eq_range_eigenvalues]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro r ⟨i, rfl⟩
  have hev := hC.mulVec_eigenvectorBasis i
  let v : Fin d → ℂ := ⇑(hC.eigenvectorBasis i)
  have hv_ne : ‖WithLp.toLp 2 v‖ = 1 := by simp [v]
  have hc_symm : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_smul]
  have hlo := loewner_to_loewnerLE hA hc_symm hc
  have hps := hlo.2 (Finsupp.equivFunOnFinite.symm v)
  have hsum : ((Finsupp.equivFunOnFinite.symm v).sum fun u xu =>
      (Finsupp.equivFunOnFinite.symm v).sum fun w xw =>
        star xu * (toC (c • (1 : Matrix (Fin d) (Fin d) ℝ)) - toC A) u w * xw) =
      ∑ u, ∑ w, star (v u) * (toC (c • (1 : Matrix (Fin d) (Fin d) ℝ)) - toC A) u w * v w := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun u _ => Finsupp.sum_fintype _ _ (fun _ => by simp)
  rw [hsum, Complex.nonneg_iff] at hps
  have hre := hps.1
  have hv_sq : (∑ u, star (v u) * v u) = 1 := by
    have h0 := congrArg (fun x => x ^ 2) hv_ne
    rw [EuclideanSpace.norm_sq_eq] at h0
    simp only [one_pow, Complex.sq_norm, Complex.normSq_apply] at h0
    apply Complex.ext
    · simpa [Complex.star_def] using h0
    · simp [mul_comm]
  have hvA : (∑ u, ∑ w, star (v u) * toC A u w * v w) = (hC.eigenvalues i : ℂ) := by
    have hmul : (toC A *ᵥ v) = (hC.eigenvalues i : ℂ) • v := by
      simpa [v, Complex.real_smul] using hev
    calc (∑ u, ∑ w, star (v u) * toC A u w * v w)
        = star v ⬝ᵥ (toC A *ᵥ v) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = star v ⬝ᵥ ((hC.eigenvalues i : ℂ) • v) := by rw [hmul]
      _ = (hC.eigenvalues i : ℂ) * (∑ u, star (v u) * v u) := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = (hC.eigenvalues i : ℂ) := by rw [hv_sq, mul_one]
  have hvI : (∑ u, ∑ w, star (v u) * toC (c • (1 : Matrix (Fin d) (Fin d) ℝ)) u w * v w) =
      (c : ℂ) := by
    rw [toC_smul, toC_one]
    simp only [Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
    calc (∑ u, ∑ w, star (v u) * ((c : ℂ) * if u = w then 1 else 0) * v w)
        = (c : ℂ) * (∑ u, star (v u) * v u) := by
          simp [Finset.mul_sum, mul_comm, mul_left_comm]
      _ = (c : ℂ) := by rw [hv_sq, mul_one]
  have hsub : (∑ u, ∑ w, star (v u) * (toC (c • (1 : Matrix (Fin d) (Fin d) ℝ)) - toC A) u w * v w) =
      (c : ℂ) - (hC.eigenvalues i : ℂ) := by
    rw [← hvI, ← hvA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => by simp [Matrix.sub_apply]; ring
  rw [hsub, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
  linarith

private lemma real_eigenvalues_le_lambdaMax {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hAh : A.IsHermitian) :
    ∀ i, hAh.eigenvalues i ≤ lambdaMax (toC A) ∧
         -hAh.eigenvalues i ≤ lambdaMax (toC (-A)) := by
  have hspec := hAh.spectral_theorem
  let U : Matrix (Fin d) (Fin d) ℝ := hAh.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.prop
  have heig_mem : ∀ i, hAh.eigenvalues i ∈ spectrum ℝ (toC A) := fun i => by
    let w : Fin d → ℝ := fun j => U j i
    have hw_col : w = U *ᵥ Pi.single i 1 := by ext j; simp [w, Matrix.mulVec]
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 : w ⬝ᵥ w = 1 := by
        have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) hU_mul
        simpa [Matrix.mul_apply, dotProduct, w, Matrix.conjTranspose_apply] using this
      rw [h0] at h1; simp at h1
    have hAw : A *ᵥ w = hAh.eigenvalues i • w := by
      rw [hw_col]
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
      change (U * (Matrix.diagonal hAh.eigenvalues * Uᴴ)) *ᵥ (U *ᵥ Pi.single i 1) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hUhw : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
      rw [hUhw, Matrix.diagonal_mulVec_single]
      simp
    let vc : Fin d → ℂ := fun j => (w j : ℂ)
    have hvc_ne : vc ≠ 0 := by
      intro h0; apply hw_ne; ext j
      exact Complex.ofReal_injective (congrFun h0 j)
    have hvc_eig : ((hAh.eigenvalues i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) - toC A) *ᵥ vc = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hmv : toC A *ᵥ vc = (hAh.eigenvalues i : ℝ) • vc := by
        ext j
        have hj := congrFun hAw j
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj ⊢
        simp only [toC_apply, vc, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.real_smul]
        exact congrArg Complex.ofReal hj
      rw [hmv, sub_self]
    rw [spectrum.mem_iff]
    intro hunit
    rcases hunit with ⟨u, hu⟩
    have hinv : (u⁻¹ : Matrix (Fin d) (Fin d) ℂ) *
        ((hAh.eigenvalues i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) - toC A) = 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← hu]; simp
    have hv0 : vc = 0 := by
      calc vc = (1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ vc := (Matrix.one_mulVec vc).symm
        _ = ((u⁻¹ : Matrix (Fin d) (Fin d) ℂ) *
              ((hAh.eigenvalues i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) - toC A)) *ᵥ vc := by
            rw [hinv]
        _ = (u⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ
              (((hAh.eigenvalues i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) - toC A) *ᵥ vc) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hvc_eig, Matrix.mulVec_zero]
    exact hvc_ne hv0
  have heig_neg : ∀ i, -hAh.eigenvalues i ∈ spectrum ℝ (toC (-A)) := fun i => by
    have hmem := heig_mem i
    rw [spectrum.mem_iff] at hmem ⊢
    rw [toC_neg]
    intro hunit
    apply hmem
    have heq : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (-hAh.eigenvalues i) - -toC A =
        -(algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (hAh.eigenvalues i) - toC A) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, neg_smul]; abel
    have hneg : IsUnit (-(algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (-hAh.eigenvalues i) - -toC A)) :=
      hunit.neg
    rwa [heq, neg_neg] at hneg
  have hC : (toC A).IsHermitian := isHermitian_toC hA
  have hCn : (toC (-A)).IsHermitian := isHermitian_toC (by simp [Matrix.IsSymm, Matrix.transpose_neg, hA.eq])
  have hbddA : BddAbove (spectrum ℝ (toC A)) := by
    rw [hC.spectrum_real_eq_range_eigenvalues]; exact Set.Finite.bddAbove (Set.finite_range _)
  have hbddnA : BddAbove (spectrum ℝ (toC (-A))) := by
    rw [hCn.spectrum_real_eq_range_eigenvalues]; exact Set.Finite.bddAbove (Set.finite_range _)
  exact fun i => ⟨le_csSup hbddA (heig_mem i), le_csSup hbddnA (heig_neg i)⟩

private lemma loewner_lambdaMax {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    Loewner A (lambdaMax (toC A) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hAh : A.IsHermitian := by simpa [Matrix.IsHermitian] using hA.eq
  have hspec := hAh.spectral_theorem
  let U : Matrix (Fin d) (Fin d) ℝ := hAh.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.prop
  have hbounds := real_eigenvalues_le_lambdaMax hA hAh
  have hU_spec : U * Matrix.diagonal hAh.eigenvalues * Uᴴ = A := by
    have h1 := hspec.symm
    simp only [Unitary.conjStarAlgAut_apply] at h1
    exact h1
  intro x
  let y : Fin d → ℝ := Uᴴ *ᵥ x
  have hquad : (∑ u, ∑ v, x u * A u v * x v) = ∑ i, hAh.eigenvalues i * (y i) ^ 2 := by
    calc (∑ u, ∑ v, x u * A u v * x v)
        = x ⬝ᵥ (A *ᵥ x) := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = x ⬝ᵥ ((U * Matrix.diagonal hAh.eigenvalues * Uᴴ) *ᵥ x) := by rw [hU_spec]
      _ = (x ᵥ* U) ⬝ᵥ (Matrix.diagonal hAh.eigenvalues *ᵥ y) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
      _ = y ⬝ᵥ (Matrix.diagonal hAh.eigenvalues *ᵥ y) := by
          have hxy : x ᵥ* U = y := by
            dsimp [y]
            rw [← Matrix.mulVec_transpose, Matrix.conjTranspose_eq_transpose_of_trivial]
          rw [hxy]
      _ = ∑ i, hAh.eigenvalues i * (y i) ^ 2 := by
          simp [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ => by ring
  have hy_norm : (∑ i, (y i) ^ 2) = ∑ u, (x u) ^ 2 := by
    simp_rw [sq]
    change y ⬝ᵥ y = x ⬝ᵥ x
    calc y ⬝ᵥ y = (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x) := rfl
      _ = (x ᵥ* Uᴴᵀ) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [← Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (Uᴴᵀ *ᵥ (Uᴴ *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
            Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
  have hI_quad : (∑ u, ∑ v, x u * (lambdaMax (toC A) • (1 : Matrix (Fin d) (Fin d) ℝ)) u v * x v) =
      lambdaMax (toC A) * ∑ u, (x u) ^ 2 := by
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hquad, hI_quad, ← hy_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (hbounds i).1 (sq_nonneg _)

private lemma opNorm_le_max_lambdaMax {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) : opNorm A ≤ max (lambdaMax (toC A)) (lambdaMax (toC (-A))) := by
  have hAh : A.IsHermitian := by simpa [Matrix.IsHermitian] using hA.eq
  have hspec := hAh.spectral_theorem
  let U : Matrix (Fin d) (Fin d) ℝ := hAh.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.prop
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.prop
  have hU_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U x‖ = ‖x‖ := fun x => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.ofLp_toEuclideanCLM]
    simp_rw [sq]
    change (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    calc (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp)
        = (x.ofLp ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ x.ofLp) := by rw [← Matrix.vecMul_transpose]
      _ = x.ofLp ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ x.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = x.ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ x.ofLp) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec]
      _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hU_mul, Matrix.one_mulVec]
  have hUh_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ x‖ = ‖x‖ := fun x => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.ofLp_toEuclideanCLM]
    simp_rw [sq]
    change (Uᴴ *ᵥ x.ofLp) ⬝ᵥ (Uᴴ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    calc (Uᴴ *ᵥ x.ofLp) ⬝ᵥ (Uᴴ *ᵥ x.ofLp)
        = (x.ofLp ᵥ* Uᴴᵀ) ⬝ᵥ (Uᴴ *ᵥ x.ofLp) := by rw [← Matrix.vecMul_transpose]
      _ = x.ofLp ⬝ᵥ (Uᴴᵀ *ᵥ (Uᴴ *ᵥ x.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = x.ofLp ⬝ᵥ ((U * Uᴴ) *ᵥ x.ofLp) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
      _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hUU, Matrix.one_mulVec]
  have hbounds := real_eigenvalues_le_lambdaMax hA hAh
  have heig_bound : ∀ i, |hAh.eigenvalues i| ≤ max (lambdaMax (toC A)) (lambdaMax (toC (-A))) := fun i => by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [(hbounds i).2, le_max_right (lambdaMax (toC A)) (lambdaMax (toC (-A)))]
    · exact le_trans (hbounds i).1 (le_max_left _ _)
  let M := max (lambdaMax (toC A)) (lambdaMax (toC (-A)))
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (heig_bound 0)
  rw [opNorm_eq_norm, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x => ?_
  have hAx_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) A x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) U
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal hAh.eigenvalues)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ x)) := by
    ext j
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    have hs : U * Matrix.diagonal hAh.eigenvalues * Uᴴ = A := by
      have h1 := hspec.symm
      simp only [Unitary.conjStarAlgAut_apply] at h1
      exact h1
    rw [← Matrix.mul_assoc]
    exact (congrFun (congrArg (fun Z => Z *ᵥ x.ofLp) hs) j).symm
  rw [hAx_eq, hU_norm]
  have hdiag : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal hAh.eigenvalues)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ x)‖ ≤
      M * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ x‖ := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal hAh.eigenvalues)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ x)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal hAh.eigenvalues)‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖hAh.eigenvalues‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ x‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
      _ ≤ M * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Uᴴ x‖ := by
          gcongr
          rw [pi_norm_le_iff_of_nonneg hM0]
          intro i
          rw [Real.norm_eq_abs]
          exact heig_bound i
  simpa only [hUh_norm x] using hdiag

private noncomputable def lambdaMaxProxy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  opNorm (A + opNorm A • (1 : Matrix (Fin d) (Fin d) ℝ)) - opNorm A

private lemma continuous_lambdaMaxProxy {d : ℕ} :
    Continuous (lambdaMaxProxy (d := d)) := by
  unfold lambdaMaxProxy opNorm
  change Continuous (fun A : Matrix (Fin d) (Fin d) ℝ =>
    ‖A + ‖A‖ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ - ‖A‖)
  refine (continuous_norm.comp (continuous_id.add (continuous_norm.smul continuous_const))).sub
    continuous_norm

private lemma lambdaMaxProxy_eq_lambdaMax {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    lambdaMaxProxy A = lambdaMax (toC A) := by
  let B := A + opNorm A • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hB : B.IsSymm := by
    simp [B, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hA.eq]
  have hBn : (-B).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_neg, hB.eq]
  have hquad_smul : ∀ (x : Fin d → ℝ) (c : ℝ),
      (∑ u, ∑ v, x u * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) u v * x v) = c * ∑ u, (x u) ^ 2 := by
    intro x c
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  have h_le : lambdaMax (toC A) ≤ lambdaMaxProxy A := by
    refine lambdaMax_toC_le_of_loewner hA fun x => ?_
    have hB_lo := loewner_smul_one_of_opNorm_le B (le_refl (opNorm B)) x
    have hB_eq : (∑ u, ∑ v, x u * B u v * x v) =
        (∑ u, ∑ v, x u * A u v * x v) + opNorm A * ∑ u, (x u) ^ 2 := by
      rw [← hquad_smul x (opNorm A), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by
          by_cases huv : u = v <;> simp [B, huv]; ring
    rw [hB_eq, hquad_smul x (opNorm B)] at hB_lo
    rw [hquad_smul x (lambdaMaxProxy A)]
    have hprox : lambdaMaxProxy A = opNorm B - opNorm A := rfl
    rw [hprox, sub_mul]
    linarith
  have h_negB_lo : Loewner (-B) ((0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := fun x => by
    have hnA := loewner_smul_one_of_opNorm_le (-A) (le_refl (opNorm (-A))) x
    have hdiff : (∑ u, ∑ v, x u * (-B) u v * x v) =
        (∑ u, ∑ v, x u * (-A) u v * x v) - opNorm A * ∑ u, (x u) ^ 2 := by
      rw [← hquad_smul x (opNorm A), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by
          by_cases huv : u = v <;> simp [B, huv]; ring
    have hnorm_n : opNorm (-A) = opNorm A := by simp [opNorm_eq_norm]
    rw [hquad_smul x (opNorm (-A)), hnorm_n] at hnA
    rw [hdiff, hquad_smul x 0, zero_mul]
    linarith
  have hl_negB : lambdaMax (toC (-B)) ≤ 0 := lambdaMax_toC_le_of_loewner hBn h_negB_lo
  have h_ge : lambdaMaxProxy A ≤ lambdaMax (toC A) := by
    have hA_lo := loewner_lambdaMax hA
    have hB_lo : Loewner B ((lambdaMax (toC A) + opNorm A) • (1 : Matrix (Fin d) (Fin d) ℝ)) := fun x => by
      have h1 := hA_lo x
      have hB_eq : (∑ u, ∑ v, x u * B u v * x v) =
          (∑ u, ∑ v, x u * A u v * x v) + opNorm A * ∑ u, (x u) ^ 2 := by
        rw [← hquad_smul x (opNorm A), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by
            by_cases huv : u = v <;> simp [B, huv]; ring
      rw [hB_eq, hquad_smul x (lambdaMax (toC A) + opNorm A)]
      rw [hquad_smul x (lambdaMax (toC A))] at h1
      linarith
    have hl_B : lambdaMax (toC B) ≤ lambdaMax (toC A) + opNorm A :=
      lambdaMax_toC_le_of_loewner hB hB_lo
    have hnonneg : 0 ≤ lambdaMax (toC A) + opNorm A := by
      have hpos := h_negB_lo (Pi.single 0 1)
      have hpos' := hB_lo (Pi.single 0 1)
      have h0 : (∑ u, ∑ v, (Pi.single (M := fun _ => ℝ) 0 1 u) *
          (((0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) u v) * (Pi.single (M := fun _ => ℝ) 0 1 v)) = 0 := by simp
      have hneg_sum : (∑ u, ∑ v, (Pi.single (M := fun _ => ℝ) 0 1 u) * ((-B) u v) *
          (Pi.single (M := fun _ => ℝ) 0 1 v)) = -B 0 0 := by
        simp [Pi.single_apply]
      have hpos_sum : (∑ u, ∑ v, (Pi.single (M := fun _ => ℝ) 0 1 u) * (B u v) *
          (Pi.single (M := fun _ => ℝ) 0 1 v)) = B 0 0 := by
        simp [Pi.single_apply]
      have hrhs : (∑ u, ∑ v, (Pi.single (M := fun _ => ℝ) 0 1 u) *
          ((lambdaMax (toC A) + opNorm A) • (1 : Matrix (Fin d) (Fin d) ℝ)) u v *
          (Pi.single (M := fun _ => ℝ) 0 1 v)) = lambdaMax (toC A) + opNorm A := by
        simp [Pi.single_apply]
      rw [hneg_sum, h0] at hpos
      rw [hpos_sum, hrhs] at hpos'
      linarith
    have hB_norm := opNorm_le_max_lambdaMax hB
    have hmax : max (lambdaMax (toC B)) (lambdaMax (toC (-B))) ≤ lambdaMax (toC A) + opNorm A :=
      max_le hl_B (le_trans hl_negB hnonneg)
    change opNorm B - opNorm A ≤ lambdaMax (toC A)
    linarith
  exact le_antisymm h_ge h_le

private lemma continuous_mat_to_l2Op {d : ℕ} :
    Continuous (Matrix.of : Mat d → Matrix (Fin d) (Fin d) ℝ) := by
  let L : Mat d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := Matrix.of
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

private lemma measurable_mat_of_entrywise {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ u v, Measurable[m] (fun ω => A ω u v)) :
    Measurable[m] (fun ω => (fun u v => A ω u v : Mat d)) := by
  rw [measurable_pi_iff]
  intro u
  rw [measurable_pi_iff]
  intro v
  exact hA u v

private lemma measurable_comp_entrywise {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ u v, Measurable[m] (fun ω => A ω u v))
    {f : Matrix (Fin d) (Fin d) ℝ → ℝ} (hf : Continuous f) :
    Measurable[m] (fun ω => f (A ω)) :=
  (hf.comp continuous_mat_to_l2Op).measurable.comp (measurable_mat_of_entrywise hA)

private noncomputable def toC_of {d : ℕ} (z : Mat d) : Matrix (Fin d) (Fin d) ℂ :=
  toC (Matrix.of z)

private lemma continuous_toC_of {d : ℕ} : Continuous (toC_of (d := d)) := by
  let L : Mat d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := toC_of
      map_add' := fun a b => by ext u v; simp [toC_of]
      map_smul' := fun c a => by ext u v; simp [toC_of, Complex.real_smul] }
  exact L.continuous_of_finiteDimensional

private lemma measurable_toC_of {d : ℕ} : Measurable (toC_of (d := d)) :=
  continuous_toC_of.measurable

private lemma matrix_of_apply_eta {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.of (fun u v => M u v) = M := by
  ext u v; rfl

private lemma measurable_mat_entry {d : ℕ} (u v : Fin d) :
    Measurable (fun z : Mat d => z u v) :=
  Measurable.comp (measurable_pi_apply v) (measurable_pi_apply u : Measurable fun z : Mat d => z u)

private lemma measurable_matrixExp {d : ℕ} : Measurable (matrixExp (d := Fin d)) := by
  let _instQ : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (NormedSpace.exp_continuous (𝔸 := Matrix (Fin d) (Fin d) ℂ)).measurable

private lemma measurable_traceExp {d : ℕ} : Measurable (traceExp (d := Fin d)) := by
  let L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun A => (Matrix.trace A).re
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp [Complex.real_smul] }
  exact L.continuous_of_finiteDimensional.measurable.comp (measurable_matrixExp (d := d))

private lemma quad_nonneg_of_rat {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hq : ∀ q : Fin d → ℚ, (∑ u, ∑ v, (q u : ℝ) * A u v * (q v : ℝ)) ≤
      ∑ u, ∑ v, (q u : ℝ) * B u v * (q v : ℝ)) :
    Loewner A B := by
  intro x
  let S : Set (Fin d → ℝ) := {y | (∑ u, ∑ v, y u * A u v * y v) ≤ ∑ u, ∑ v, y u * B u v * y v}
  have hcontL : Continuous (fun y : Fin d → ℝ => ∑ u, ∑ v, y u * A u v * y v) := by
    refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
    exact ((continuous_apply u).mul continuous_const).mul (continuous_apply v)
  have hcontR : Continuous (fun y : Fin d → ℝ => ∑ u, ∑ v, y u * B u v * y v) := by
    refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
    exact ((continuous_apply u).mul continuous_const).mul (continuous_apply v)
  have hclosed : IsClosed S := isClosed_le hcontL hcontR
  have hdense : closure (Set.range (fun q : Fin d → ℚ => fun u : Fin d => (q u : ℝ))) = Set.univ := by
    have hr : Set.range (fun q : Fin d → ℚ => fun u : Fin d => (q u : ℝ)) =
        Set.pi Set.univ (fun _ => Set.range ((↑) : ℚ → ℝ)) := by
      ext y; constructor
      · rintro ⟨q, rfl⟩ u _; exact ⟨q u, rfl⟩
      · intro hy
        choose q hq using fun u => hy u (Set.mem_univ u)
        exact ⟨q, funext hq⟩
    rw [hr, closure_pi_set]
    ext y; simp [Rat.denseRange_cast.closure_eq]
  have hsub : Set.range (fun q : Fin d → ℚ => fun u : Fin d => (q u : ℝ)) ⊆ S := by
    rintro y ⟨q, rfl⟩; exact hq q
  have hx : x ∈ closure (Set.range (fun q : Fin d → ℚ => fun u : Fin d => (q u : ℝ))) := by
    rw [hdense]; exact Set.mem_univ x
  exact hclosed.closure_subset_iff.mpr hsub hx

private lemma matrixProcess_symm {Ω : Type*} {d : ℕ}
    (P Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) {ω : Ω} {n : ℕ}
    (hZ : ∀ i, 1 ≤ i → i ≤ n → (Z i ω).IsSymm) :
    (matrixProcess P Z n ω).IsSymm := by
  induction n with
  | zero => simp [matrixProcess, Matrix.IsSymm]
  | succ k ih =>
    have hZk := ih (fun i hi1 hik => hZ i hi1 (Nat.le_succ_of_le hik))
    have hZsucc := hZ (k + 1) (Nat.succ_pos _) le_rfl
    simp only [matrixProcess, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, hZk.eq, hZsucc.eq]

private lemma matrixProcess_psd {Ω : Type*} {d : ℕ}
    (P W : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) {ω : Ω} {n : ℕ}
    (hW : ∀ i, 1 ≤ i → i ≤ n → Loewner 0 (W i ω)) :
    Loewner 0 (matrixProcess P W n ω) := by
  induction n with
  | zero => intro x; simp [matrixProcess]
  | succ k ih =>
    have hVk := ih (fun i hi1 hik => hW i hi1 (Nat.le_succ_of_le hik))
    have hWk := hW (k + 1) (Nat.succ_pos _) le_rfl
    intro x
    have h0 : (∑ u, ∑ v, x u * (0 : Matrix (Fin d) (Fin d) ℝ) u v * x v) = 0 := by simp
    rw [h0]
    simp only [matrixProcess, Matrix.add_apply]
    have hsplit : (∑ u, ∑ v, x u * ((P (k + 1) ω * matrixProcess P W k ω *
          (P (k + 1) ω)ᵀ) u v + W (k + 1) ω u v) * x v) =
        (∑ u, ∑ v, x u * (P (k + 1) ω * matrixProcess P W k ω * (P (k + 1) ω)ᵀ) u v * x v) +
        (∑ u, ∑ v, x u * W (k + 1) ω u v * x v) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]
    have hWpos : 0 ≤ ∑ u, ∑ v, x u * W (k + 1) ω u v * x v := by
      simpa using hWk x
    have hPpos : 0 ≤ ∑ u, ∑ v, x u * (P (k + 1) ω * matrixProcess P W k ω *
        (P (k + 1) ω)ᵀ) u v * x v := by
      let y : Fin d → ℝ := (P (k + 1) ω)ᵀ *ᵥ x
      have hy : (∑ u, ∑ v, x u * (P (k + 1) ω * matrixProcess P W k ω *
            (P (k + 1) ω)ᵀ) u v * x v) = ∑ u, ∑ v, y u * matrixProcess P W k ω u v * y v := by
        calc (∑ u, ∑ v, x u * (P (k + 1) ω * matrixProcess P W k ω * (P (k + 1) ω)ᵀ) u v * x v)
            = x ⬝ᵥ ((P (k + 1) ω * matrixProcess P W k ω * (P (k + 1) ω)ᵀ) *ᵥ x) := by
              simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
          _ = (x ᵥ* P (k + 1) ω) ⬝ᵥ (matrixProcess P W k ω *ᵥ ((P (k + 1) ω)ᵀ *ᵥ x)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec]
          _ = y ⬝ᵥ (matrixProcess P W k ω *ᵥ y) := by
              have : x ᵥ* P (k + 1) ω = y := by simp [y, ← Matrix.mulVec_transpose]
              rw [this]
          _ = ∑ u, ∑ v, y u * matrixProcess P W k ω u v * y v := by
              simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hy]
      simpa using hVk y
    exact add_nonneg hPpos hWpos

private lemma matrixProcess_neg {Ω : Type*} {d : ℕ}
    (P Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (ω : Ω) :
    matrixProcess P (fun i ξ => -Z i ξ) n ω = -matrixProcess P Z n ω := by
  induction n with
  | zero => simp [matrixProcess]
  | succ k ih =>
    simp only [matrixProcess, ih, Matrix.mul_neg, Matrix.neg_mul]
    abel

private lemma matrixProcess_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ mΩ) (P Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (hP : ∀ i, 1 ≤ i → i ≤ n → ∀ u v, Measurable[F (i - 1)] (fun ω => P i ω u v))
    (hZ : ∀ i, 1 ≤ i → i ≤ n → ∀ u v, Measurable[F i] (fun ω => Z i ω u v)) :
    ∀ u v, Measurable[F n] (fun ω => matrixProcess P Z n ω u v) := by
  induction n with
  | zero => intro u v; simp [matrixProcess, measurable_const]
  | succ k ih =>
    have hk := ih (fun i hi1 hik => hP i hi1 (Nat.le_succ_of_le hik))
      (fun i hi1 hik => hZ i hi1 (Nat.le_succ_of_le hik))
    have hP_succ : ∀ u v, Measurable[F (k + 1)] (fun ω => P (k + 1) ω u v) := fun u v =>
      (hP (k + 1) (Nat.succ_pos _) le_rfl u v).mono (F.mono (Nat.le_succ k)) le_rfl
    have hZ_succ := hZ (k + 1) (Nat.succ_pos _) le_rfl
    have hk_mono : ∀ u v, Measurable[F (k + 1)] (fun ω => matrixProcess P Z k ω u v) := fun u v =>
      (hk u v).mono (F.mono (Nat.le_succ k)) le_rfl
    intro u v
    simp only [matrixProcess, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Measurable.add ?_ (hZ_succ u v)
    refine Finset.measurable_sum _ fun a _ => ?_
    refine Measurable.mul ?_ (hP_succ v a)
    refine Finset.measurable_sum _ fun b _ => ?_
    exact (hP_succ u b).mul (hk_mono b a)

private lemma condQuadForm_ae {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ} (m : MeasurableSpace Ω)
    (A : Ω → Matrix (Fin d) (Fin d) ℝ) (q : Fin d → ℚ)
    (hA : ∀ u v, Integrable (fun ξ => A ξ u v) μ) :
    (fun ω => ∑ u, ∑ v, (q u : ℝ) * (@conditionalMatrix Ω m₀ d μ m A) ω u v * (q v : ℝ))
      =ᵐ[μ] μ[fun ξ => ∑ u, ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ) | m] := by
  have hterm : ∀ u v, (fun ω => (q u : ℝ) * (@conditionalMatrix Ω m₀ d μ m A) ω u v * (q v : ℝ))
      =ᵐ[μ] μ[fun ξ => (q u : ℝ) * A ξ u v * (q v : ℝ) | m] := by
    intro u v
    have h1 := (condExp_smul (m₀ := m₀) (μ := μ) (q v : ℝ) (fun ξ => A ξ u v) m).symm
    have h2 := (condExp_smul (m₀ := m₀) (μ := μ) (q u : ℝ) (fun ξ => (q v : ℝ) * A ξ u v) m).symm
    filter_upwards [h1, h2] with ω hw1 hw2
    simp only [Pi.smul_apply, smul_eq_mul, conditionalMatrix] at hw1 hw2 ⊢
    change (q v : ℝ) * μ[fun ξ => A ξ u v | m] ω = μ[fun ξ => (q v : ℝ) * A ξ u v | m] ω at hw1
    change (q u : ℝ) * μ[fun ξ => (q v : ℝ) * A ξ u v | m] ω =
      μ[fun ξ => (q u : ℝ) * ((q v : ℝ) * A ξ u v) | m] ω at hw2
    have hmul : (fun ξ => (q u : ℝ) * A ξ u v * (q v : ℝ)) =
        fun ξ => (q u : ℝ) * ((q v : ℝ) * A ξ u v) := by ext ξ; ring
    rw [hmul, ← hw2, ← hw1]
    ring
  have hstep : ∀ u, (fun ω => ∑ v, (q u : ℝ) * (@conditionalMatrix Ω m₀ d μ m A) ω u v * (q v : ℝ))
      =ᵐ[μ] μ[fun ξ => ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ) | m] := by
    intro u
    have hcol : ∀ᵐ ω ∂μ, ∀ v ∈ (Finset.univ : Finset (Fin d)),
        (q u : ℝ) * (@conditionalMatrix Ω m₀ d μ m A) ω u v * (q v : ℝ) =
        μ[fun ξ => (q u : ℝ) * A ξ u v * (q v : ℝ) | m] ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun v _ => hterm u v
    have hsum_ce := MeasureTheory.condExp_finsetSum (m₀ := m₀) (μ := μ)
      (s := (Finset.univ : Finset (Fin d)))
      (f := fun v ξ => (q u : ℝ) * A ξ u v * (q v : ℝ))
      (fun v _ => ((hA u v).const_mul (q u : ℝ)).mul_const (q v : ℝ)) m
    filter_upwards [hcol, hsum_ce] with ω hω hs
    calc (∑ v, (q u : ℝ) * (@conditionalMatrix Ω m₀ d μ m A) ω u v * (q v : ℝ))
        = ∑ v, μ[fun ξ => (q u : ℝ) * A ξ u v * (q v : ℝ) | m] ω :=
          Finset.sum_congr rfl fun v hv => hω v hv
      _ = μ[fun ξ => ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ) | m] ω := by
          have hfn : (∑ i : Fin d, fun ξ => (q u : ℝ) * A ξ u i * (q i : ℝ)) =
              fun ξ => ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ) := by
            ext ξ; simp only [Finset.sum_apply]
          rw [hfn] at hs
          simpa [Finset.sum_apply] using hs.symm
  have hcol2 : ∀ᵐ ω ∂μ, ∀ u ∈ (Finset.univ : Finset (Fin d)),
      (∑ v, (q u : ℝ) * (@conditionalMatrix Ω m₀ d μ m A) ω u v * (q v : ℝ)) =
      μ[fun ξ => ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ) | m] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun u _ => hstep u
  have hsum_ce2 := MeasureTheory.condExp_finsetSum (m₀ := m₀) (μ := μ)
    (s := (Finset.univ : Finset (Fin d)))
    (f := fun u ξ => ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ))
    (fun u _ => integrable_finsetSum _ fun v _ => ((hA u v).const_mul (q u : ℝ)).mul_const (q v : ℝ)) m
  filter_upwards [hcol2, hsum_ce2] with ω hω hs
  calc (∑ u, ∑ v, (q u : ℝ) * (@conditionalMatrix Ω m₀ d μ m A) ω u v * (q v : ℝ))
      = ∑ u, μ[fun ξ => ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ) | m] ω :=
        Finset.sum_congr rfl fun u hu => hω u hu
    _ = μ[fun ξ => ∑ u, ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ) | m] ω := by
        have hfn : (∑ i : Fin d, fun ξ => ∑ v, (q i : ℝ) * A ξ i v * (q v : ℝ)) =
            fun ξ => ∑ u, ∑ v, (q u : ℝ) * A ξ u v * (q v : ℝ) := by
          ext ξ; simp only [Finset.sum_apply]
        rw [hfn] at hs
        simpa [Finset.sum_apply] using hs.symm

private lemma loewner_zero_cond_sq_ae {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    (F : Filtration ℕ mΩ) (Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (R : ℝ) (i : ℕ) (hZ : ∀ u v, Measurable[F i] (fun ω => Z i ω u v))
    (hZs : ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hincrement : ∀ᵐ ω ∂μ, opNorm (Z i ω) ≤ R) :
    ∀ᵐ ω ∂μ, Loewner 0 (conditionalMatrix μ (F (i - 1)) (fun ξ => Z i ξ * Z i ξ) ω) := by
  have hint_zz : ∀ u v, Integrable (fun ξ => (Z i ξ * Z i ξ) u v) μ := fun u v => by
    have hmeas : Measurable (fun ξ => (Z i ξ * Z i ξ) u v) := by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ =>
        ((hZ u k).mono (F.le i) le_rfl).mul ((hZ k v).mono (F.le i) le_rfl)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((d : ℝ) * max R 0 ^ 2) ?_
    filter_upwards [hincrement] with ω hω
    simp only [Real.norm_eq_abs, Matrix.mul_apply]
    calc |∑ k : Fin d, Z i ω u k * Z i ω k v|
        ≤ ∑ k : Fin d, |Z i ω u k * Z i ω k v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, max R 0 ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, sq]
          have h1 : |Z i ω u k| ≤ max R 0 := le_trans (le_trans (abs_entry_le_opNorm _ _ _) hω) (le_max_left _ _)
          have h2 : |Z i ω k v| ≤ max R 0 := le_trans (le_trans (abs_entry_le_opNorm _ _ _) hω) (le_max_left _ _)
          exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
      _ = (d : ℝ) * max R 0 ^ 2 := by simp [Finset.sum_const]
  have hrat : ∀ q : Fin d → ℚ, ∀ᵐ ω ∂μ,
      0 ≤ ∑ u, ∑ v, (q u : ℝ) * conditionalMatrix μ (F (i - 1)) (fun ξ => Z i ξ * Z i ξ) ω u v * (q v : ℝ) := by
    intro q
    let f : Ω → ℝ := fun ω => ∑ u, ∑ v, (q u : ℝ) * (Z i ω * Z i ω) u v * (q v : ℝ)
    have hf_ae := condQuadForm_ae μ (F (i - 1)) (fun ξ => Z i ξ * Z i ξ) q hint_zz
    have hf_nonneg : 0 ≤ᵐ[μ] f := by
      filter_upwards [hZs] with ω hω
      let y : Fin d → ℝ := Z i ω *ᵥ (fun v => (q v : ℝ))
      have hy : f ω = ∑ u, (y u) ^ 2 := by
        calc f ω = (fun u => (q u : ℝ)) ⬝ᵥ ((Z i ω * Z i ω) *ᵥ (fun v => (q v : ℝ))) := by
              simp [f, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
          _ = ((fun u => (q u : ℝ)) ᵥ* Z i ω) ⬝ᵥ (Z i ω *ᵥ (fun v => (q v : ℝ))) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = y ⬝ᵥ y := by
              have hxy : (fun u => (q u : ℝ)) ᵥ* Z i ω = y := by
                dsimp [y]
                rw [← Matrix.mulVec_transpose, hω.eq]
              rw [hxy]
          _ = ∑ u, (y u) ^ 2 := by simp [dotProduct, sq]
      rw [hy]
      exact Finset.sum_nonneg fun u _ => sq_nonneg _
    have hce_nonneg : 0 ≤ᵐ[μ] μ[f | F (i - 1)] := condExp_nonneg hf_nonneg
    filter_upwards [hf_ae, hce_nonneg] with ω heq hnn
    rw [heq]; exact hnn
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  exact quad_nonneg_of_rat 0 (conditionalMatrix μ (F (i - 1)) (fun ξ => Z i ξ * Z i ξ) ω) fun q => by
    simpa using hω q

private lemma opNorm_le_one_of_loewner_mul_transpose {d : ℕ} [NeZero d]
    (Q : Matrix (Fin d) (Fin d) ℝ) (hlo : Loewner (Q * Qᵀ) 1) : opNorm Q ≤ 1 := by
  rw [opNorm_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, sq, ← Matrix.l2_opNorm_conjTranspose Q, ← Matrix.l2_opNorm_conjTranspose_mul_self Qᴴ]
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← opNorm_eq_norm]
  have hA_symm : (Q * Qᵀ).IsSymm := by simp [Matrix.IsSymm, Matrix.transpose_mul]
  have hA_psd : Loewner 0 (Q * Qᵀ) := fun x => by
    have h0 : (∑ u, ∑ v, x u * (0 : Matrix (Fin d) (Fin d) ℝ) u v * x v) = 0 := by simp
    rw [h0]
    let y := Qᵀ *ᵥ x
    have hy : (∑ u, ∑ v, x u * (Q * Qᵀ) u v * x v) = ∑ u, (y u) ^ 2 := by
      calc (∑ u, ∑ v, x u * (Q * Qᵀ) u v * x v)
          = x ⬝ᵥ ((Q * Qᵀ) *ᵥ x) := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        _ = (x ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ x) := by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = y ⬝ᵥ y := by simp [y, ← Matrix.mulVec_transpose]
        _ = ∑ u, (y u) ^ 2 := by simp [dotProduct, sq]
    rw [hy]; exact Finset.sum_nonneg fun u _ => sq_nonneg _
  have hl1 : lambdaMax (toC (Q * Qᵀ)) ≤ 1 := lambdaMax_toC_le_of_loewner hA_symm (by simpa using hlo)
  have hl2 : lambdaMax (toC (-(Q * Qᵀ))) ≤ 0 :=
    lambdaMax_toC_le_of_loewner (by simp [Matrix.IsSymm, hA_symm.eq]) fun x => by
      have h0x := hA_psd x
      have h0 : (∑ u, ∑ v, x u * (0 : Matrix (Fin d) (Fin d) ℝ) u v * x v) = 0 := by simp
      rw [h0] at h0x
      have hneg : (∑ u, ∑ v, x u * (-(Q * Qᵀ)) u v * x v) =
          -(∑ u, ∑ v, x u * (Q * Qᵀ) u v * x v) := by
        simp_rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          simp only [Matrix.neg_apply]; ring
      have hz0 : (∑ u, ∑ v, x u * ((0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) u v * x v) = 0 := by simp
      rw [hneg, hz0]
      exact neg_nonpos.mpr h0x
  exact le_trans (opNorm_le_max_lambdaMax hA_symm) (max_le hl1 (le_trans hl2 zero_le_one))

-- Top-level deterministic step reconstruction definitions for Lemma 4.4 step m+1
private abbrev StepBeta (d m : ℕ) :=
  (Fin m → Mat d × Mat d × Mat d) × (Mat d × Mat d)

private noncomputable def stepPb {d m : ℕ} (b : StepBeta d m) (i : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if i = 0 then 0 else
  if hlt : i - 1 < m then Matrix.of (b.1 ⟨i - 1, hlt⟩).1 else
  if i = m + 1 then Matrix.of b.2.1 else 0

private noncomputable def stepWb {d m : ℕ} (b : StepBeta d m) (i : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if i = 0 then 0 else
  if hlt : i - 1 < m then Matrix.of (b.1 ⟨i - 1, hlt⟩).2.1 else
  if i = m + 1 then Matrix.of b.2.2 else 0

private noncomputable def stepZb {d m : ℕ} (b : StepBeta d m) (i : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if i = 0 then 0 else
  if hlt : i - 1 < m then Matrix.of (b.1 ⟨i - 1, hlt⟩).2.2 else 0

private noncomputable def stepEb {d m : ℕ} (b : StepBeta d m) :
    ℕ → Matrix (Fin d) (Fin d) ℝ :=
  fun k => matrixProcess (fun i (_ : Unit) => stepPb b i) (fun i (_ : Unit) => stepZb b i) k ()

private noncomputable def stepVb {d m : ℕ} (b : StepBeta d m) :
    ℕ → Matrix (Fin d) (Fin d) ℝ :=
  fun k => matrixProcess (fun i (_ : Unit) => stepPb b i) (fun i (_ : Unit) => stepWb b i) k ()

private def stepNotStopped {d m : ℕ} (τ variance : ℝ) (b : StepBeta d m) (r : ℕ) : Prop :=
  ∀ j ≤ r, ¬ (τ ≤ lambdaMaxProxy (stepEb b j) ∧ opNorm (stepVb b j) ≤ variance)

section OpenClassicalDefs
open Classical in
private noncomputable def stepP'b {d m : ℕ} (τ variance : ℝ) (b : StepBeta d m) (i : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if i = 0 then 0 else if stepNotStopped τ variance b (i - 1) then stepPb b i else 1

open Classical in
private noncomputable def stepW'b {d m : ℕ} (τ variance : ℝ) (b : StepBeta d m) (i : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if i = 0 then 0 else if stepNotStopped τ variance b (i - 1) then stepWb b i else 0

open Classical in
private noncomputable def stepZ'b {d m : ℕ} (τ variance : ℝ) (b : StepBeta d m) (i : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if i = 0 then 0 else if stepNotStopped τ variance b (i - 1) then stepZb b i else 0
end OpenClassicalDefs

private noncomputable def stepM'b {d m : ℕ} (τ variance θ ψ : ℝ) (b : StepBeta d m) :
    Matrix (Fin d) (Fin d) ℝ :=
  θ • matrixProcess (fun i (_ : Unit) => stepP'b τ variance b i)
        (fun i (_ : Unit) => stepZ'b τ variance b i) m () -
  ψ • matrixProcess (fun i (_ : Unit) => stepP'b τ variance b i)
        (fun i (_ : Unit) => stepW'b τ variance b i) m ()

private noncomputable def stepHb {d m : ℕ} (τ variance θ ψ : ℝ) (b : StepBeta d m) :
    Matrix (Fin d) (Fin d) ℝ :=
  stepP'b τ variance b (m + 1) * stepM'b τ variance θ ψ b * (stepP'b τ variance b (m + 1))ᵀ -
  ψ • stepW'b τ variance b (m + 1)

private lemma measurable_stepPb {d m : ℕ} :
    ∀ i u v, Measurable (fun b : StepBeta d m => stepPb b i u v) := fun i u v => by
  by_cases hi0 : i = 0
  · simp [stepPb, hi0]
  · by_cases hlt : i - 1 < m
    · simp only [stepPb, hi0, ↓reduceIte, hlt, ↓reduceDIte, Matrix.of_apply]
      have hcoord : Measurable (fun f : Fin m → Mat d × Mat d × Mat d => f ⟨i - 1, hlt⟩) :=
        measurable_pi_apply (a := (⟨i - 1, hlt⟩ : Fin m))
      exact (measurable_mat_entry u v).comp (measurable_fst.comp (hcoord.comp measurable_fst))
    · by_cases heq : i = m + 1
      · simp only [stepPb, hi0, ↓reduceIte, hlt, ↓reduceDIte]
        simp only [heq]
        exact (measurable_mat_entry u v).comp (measurable_fst.comp measurable_snd)
      · simp [stepPb, hi0, hlt, heq]

private lemma measurable_stepWb {d m : ℕ} :
    ∀ i u v, Measurable (fun b : StepBeta d m => stepWb b i u v) := fun i u v => by
  by_cases hi0 : i = 0
  · simp [stepWb, hi0]
  · by_cases hlt : i - 1 < m
    · simp only [stepWb, hi0, ↓reduceIte, hlt, ↓reduceDIte, Matrix.of_apply]
      have hcoord : Measurable (fun f : Fin m → Mat d × Mat d × Mat d => f ⟨i - 1, hlt⟩) :=
        measurable_pi_apply (a := (⟨i - 1, hlt⟩ : Fin m))
      exact (measurable_mat_entry u v).comp
        (measurable_fst.comp (measurable_snd.comp (hcoord.comp measurable_fst)))
    · by_cases heq : i = m + 1
      · simp only [stepWb, hi0, ↓reduceIte, hlt, ↓reduceDIte]
        simp only [heq]
        exact (measurable_mat_entry u v).comp (measurable_snd.comp measurable_snd)
      · simp [stepWb, hi0, hlt, heq]

private lemma measurable_stepZb {d m : ℕ} :
    ∀ i u v, Measurable (fun b : StepBeta d m => stepZb b i u v) := fun i u v => by
  by_cases hi0 : i = 0
  · simp [stepZb, hi0]
  · by_cases hlt : i - 1 < m
    · simp only [stepZb, hi0, ↓reduceIte, hlt, ↓reduceDIte, Matrix.of_apply]
      have hcoord : Measurable (fun f : Fin m → Mat d × Mat d × Mat d => f ⟨i - 1, hlt⟩) :=
        measurable_pi_apply (a := (⟨i - 1, hlt⟩ : Fin m))
      exact (measurable_mat_entry u v).comp
        (measurable_snd.comp (measurable_snd.comp (hcoord.comp measurable_fst)))
    · simp [stepZb, hi0, hlt]

private lemma measurable_proc_beta {β : Type*} [MeasurableSpace β] {d : ℕ}
    (P0 Z0 : β → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hP0 : ∀ i u v, Measurable (fun b => P0 b i u v))
    (hZ0 : ∀ i u v, Measurable (fun b => Z0 b i u v)) :
    ∀ k u v, Measurable (fun b => matrixProcess (fun i (_ : Unit) => P0 b i) (fun i (_ : Unit) => Z0 b i) k () u v) := by
  intro r
  induction r with
  | zero => intro u v; simp [matrixProcess]
  | succ s ihs =>
    intro u v
    simp only [matrixProcess, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Measurable.add ?_ (hZ0 (s + 1) u v)
    refine Finset.measurable_sum _ fun a _ => ?_
    refine Measurable.mul ?_ (hP0 (s + 1) v a)
    refine Finset.measurable_sum _ fun c _ => ?_
    exact (hP0 (s + 1) u c).mul (ihs c a)

private lemma measurableSet_stepNotStopped {d m : ℕ} (τ variance : ℝ) (r : ℕ) :
    MeasurableSet {b : StepBeta d m | stepNotStopped τ variance b r} := by
  have hEb := measurable_proc_beta (stepPb (d := d) (m := m)) (stepZb (d := d) (m := m))
    measurable_stepPb measurable_stepZb
  have hVb := measurable_proc_beta (stepPb (d := d) (m := m)) (stepWb (d := d) (m := m))
    measurable_stepPb measurable_stepWb
  have heq : {b : StepBeta d m | stepNotStopped τ variance b r} =
      ⋂ j ∈ Finset.range (r + 1),
        {b : StepBeta d m | τ ≤ lambdaMaxProxy (stepEb b j) ∧ opNorm (stepVb b j) ≤ variance}ᶜ := by
    ext b
    simp only [stepNotStopped, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range,
      Set.mem_compl_iff, Nat.lt_succ_iff]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun j _ => MeasurableSet.compl (MeasurableSet.inter ?_ ?_)
  · exact (measurable_comp_entrywise (hEb j) continuous_lambdaMaxProxy) measurableSet_Ici
  · exact (measurable_comp_entrywise (hVb j) continuous_norm) measurableSet_Iic

private lemma measurable_stepP'b {d m : ℕ} (τ variance : ℝ) :
    ∀ i u v, Measurable (fun b : StepBeta d m => stepP'b τ variance b i u v) := fun i u v => by
  classical
  by_cases hi0 : i = 0
  · simp [stepP'b, hi0]
  · have heq : (fun b : StepBeta d m => stepP'b τ variance b i u v) =
        fun b => if stepNotStopped τ variance b (i - 1) then stepPb b i u v else
          (1 : Matrix (Fin d) (Fin d) ℝ) u v := by
      ext b; simp only [stepP'b, hi0, ↓reduceIte]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_stepNotStopped τ variance (i - 1))
      (measurable_stepPb i u v) measurable_const

private lemma measurable_stepW'b {d m : ℕ} (τ variance : ℝ) :
    ∀ i u v, Measurable (fun b : StepBeta d m => stepW'b τ variance b i u v) := fun i u v => by
  classical
  by_cases hi0 : i = 0
  · simp [stepW'b, hi0]
  · have heq : (fun b : StepBeta d m => stepW'b τ variance b i u v) =
        fun b => if stepNotStopped τ variance b (i - 1) then stepWb b i u v else 0 := by
      ext b; simp only [stepW'b, hi0, ↓reduceIte]; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite (measurableSet_stepNotStopped τ variance (i - 1))
      (measurable_stepWb i u v) measurable_const

private lemma measurable_stepZ'b {d m : ℕ} (τ variance : ℝ) :
    ∀ i u v, Measurable (fun b : StepBeta d m => stepZ'b τ variance b i u v) := fun i u v => by
  classical
  by_cases hi0 : i = 0
  · simp [stepZ'b, hi0]
  · have heq : (fun b : StepBeta d m => stepZ'b τ variance b i u v) =
        fun b => if stepNotStopped τ variance b (i - 1) then stepZb b i u v else 0 := by
      ext b; simp only [stepZ'b, hi0, ↓reduceIte]; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite (measurableSet_stepNotStopped τ variance (i - 1))
      (measurable_stepZb i u v) measurable_const

private lemma measurable_stepM'b {d m : ℕ} (τ variance θ ψ : ℝ) :
    ∀ u v, Measurable (fun b : StepBeta d m => stepM'b τ variance θ ψ b u v) := fun u v => by
  have hE' := measurable_proc_beta (stepP'b (d := d) (m := m) τ variance)
    (stepZ'b (d := d) (m := m) τ variance) (measurable_stepP'b τ variance) (measurable_stepZ'b τ variance)
  have hV' := measurable_proc_beta (stepP'b (d := d) (m := m) τ variance)
    (stepW'b (d := d) (m := m) τ variance) (measurable_stepP'b τ variance) (measurable_stepW'b τ variance)
  simp only [stepM'b, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((hE' m u v).const_mul θ).sub ((hV' m u v).const_mul ψ)

private lemma measurable_stepHb {d m : ℕ} (τ variance θ ψ : ℝ) :
    ∀ u v, Measurable (fun b : StepBeta d m => stepHb τ variance θ ψ b u v) := fun u v => by
  simp only [stepHb, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Measurable.sub ?_ ((measurable_stepW'b τ variance (m + 1) u v).const_mul ψ)
  refine Finset.measurable_sum _ fun a _ => ?_
  refine Measurable.mul ?_ (measurable_stepP'b τ variance (m + 1) v a)
  refine Finset.measurable_sum _ fun c _ => ?_
  exact (measurable_stepP'b τ variance (m + 1) u c).mul (measurable_stepM'b τ variance θ ψ c a)

private noncomputable def stepPhi {Ω : Type*} {d : ℕ}
    (P W Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (ω : Ω) :
    StepBeta d m × Mat d :=
  (((fun j : Fin m =>
      (fun u v => P (j.1 + 1) ω u v,
       fun u v => W (j.1 + 1) ω u v,
       fun u v => Z (j.1 + 1) ω u v)),
    (fun u v => P (m + 1) ω u v, fun u v => W (m + 1) ω u v)),
   fun u v => Z (m + 1) ω u v)

private lemma measurable_stepPhi {Ω : Type*} [mΩ : MeasurableSpace Ω] {d N : ℕ}
    (F : Filtration ℕ mΩ) (P W Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (hmN : m + 1 ≤ N)
    (hP : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => P i ω u v))
    (hW : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => W i ω u v))
    (hZ : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F i] (fun ω => Z i ω u v)) :
    Measurable (stepPhi P W Z m) := by
  refine Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)) ?_
  · rw [measurable_pi_iff]
    intro j
    have hjN : j.1 + 1 ≤ N := le_trans j.2 (Nat.le_of_succ_le hmN)
    refine Measurable.prodMk (measurable_mat_of_entrywise fun u v =>
      (hP (j.1 + 1) (Nat.succ_pos _) hjN u v).mono (F.le _) le_rfl)
      (Measurable.prodMk (measurable_mat_of_entrywise fun u v =>
        (hW (j.1 + 1) (Nat.succ_pos _) hjN u v).mono (F.le _) le_rfl)
        (measurable_mat_of_entrywise fun u v =>
          (hZ (j.1 + 1) (Nat.succ_pos _) hjN u v).mono (F.le _) le_rfl))
  · exact measurable_mat_of_entrywise fun u v =>
      (hP (m + 1) (Nat.succ_pos _) hmN u v).mono (F.le _) le_rfl
  · exact measurable_mat_of_entrywise fun u v =>
      (hW (m + 1) (Nat.succ_pos _) hmN u v).mono (F.le _) le_rfl
  · exact measurable_mat_of_entrywise fun u v =>
      (hZ (m + 1) (Nat.succ_pos _) hmN u v).mono (F.le _) le_rfl

private lemma measurable_prod_of {Ω A B : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace A] [MeasurableSpace B] {f : Ω → A} {g : Ω → B}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω => (f ω, g ω)) :=
  hf.prodMk hg

private lemma measurable_pi_of {Ω ι : Type*} {A : ι → Type*} {m : MeasurableSpace Ω}
    [∀ i, MeasurableSpace (A i)] {f : Ω → ∀ i, A i}
    (hf : ∀ i, Measurable[m] (fun ω => f ω i)) :
    Measurable[m] f :=
  measurable_pi_iff.mpr hf

private lemma measurable_stepPhi_fst {Ω : Type*} [mΩ : MeasurableSpace Ω] {d N : ℕ}
    (F : Filtration ℕ mΩ) (P W Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (hmN : m + 1 ≤ N)
    (hP : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => P i ω u v))
    (hW : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => W i ω u v))
    (hZ : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F i] (fun ω => Z i ω u v)) :
    Measurable[F m] (Prod.fst ∘ stepPhi P W Z m) := by
  refine measurable_prod_of (measurable_pi_of fun j => ?_)
    (measurable_prod_of
      (@measurable_mat_of_entrywise _ (F m) d _ fun u v =>
        (hP (m + 1) (Nat.succ_pos _) hmN u v).mono (F.mono (by omega)) le_rfl)
      (@measurable_mat_of_entrywise _ (F m) d _ fun u v =>
        (hW (m + 1) (Nat.succ_pos _) hmN u v).mono (F.mono (by omega)) le_rfl))
  have hjN : j.1 + 1 ≤ N := le_trans j.2 (Nat.le_of_succ_le hmN)
  have hj1 : j.1 + 1 - 1 ≤ m := by omega
  have hj2 : j.1 + 1 ≤ m := j.2
  refine measurable_prod_of
    (@measurable_mat_of_entrywise _ (F m) d _ fun u v =>
      (hP (j.1 + 1) (Nat.succ_pos _) hjN u v).mono (F.mono hj1) le_rfl)
    (measurable_prod_of
      (@measurable_mat_of_entrywise _ (F m) d _ fun u v =>
        (hW (j.1 + 1) (Nat.succ_pos _) hjN u v).mono (F.mono hj1) le_rfl)
      (@measurable_mat_of_entrywise _ (F m) d _ fun u v =>
        (hZ (j.1 + 1) (Nat.succ_pos _) hjN u v).mono (F.mono hj2) le_rfl))

private lemma contractive_freedman_step {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d N : ℕ} [NeZero d]
    (F : Filtration ℕ mΩ)
    (P W Z P' W' Z' : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (R variance τ θ ψ : ℝ) (hR : 0 < R) (hθ_pos : 0 < θ) (hθ_lt : θ < 3 / R) (hψ_pos : 0 < ψ)
    (hψ_def : ψ = (θ ^ 2 / 2) / (1 - θ * R / 3))
    (m : ℕ) (hmN : m + 1 ≤ N)
    (notStopped : ℕ → Ω → Prop)
    (hns_def : ∀ k ω, notStopped k ω ↔
      ∀ j ≤ k, ¬ (τ ≤ lambdaMaxProxy (matrixProcess P Z j ω) ∧ opNorm (matrixProcess P W j ω) ≤ variance))
    (hP'_def : ∀ i ω, P' i ω = if i = 0 then 0 else by
      classical exact if notStopped (i - 1) ω then P i ω else 1)
    (hW'_def : ∀ i ω, W' i ω = if i = 0 then 0 else by
      classical exact if notStopped (i - 1) ω then W i ω else 0)
    (hZ'_def : ∀ i ω, Z' i ω = if i = 0 then 0 else by
      classical exact if notStopped (i - 1) ω then Z i ω else 0)
    (hP : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => P i ω u v))
    (hW : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => W i ω u v))
    (hZ : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F i] (fun ω => Z i ω u v))
    (hWs : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (W i ω).IsSymm)
    (hZs : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hmean : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, conditionalMatrix μ (F (i - 1)) (Z i) ω = 0)
    (hvariance : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ,
      Loewner (conditionalMatrix μ (F (i - 1)) (fun ξ => Z i ξ * Z i ξ) ω) (W i ω))
    (hincrement : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, opNorm (Z i ω) ≤ R)
    (hZ'_symm : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (Z' i ω).IsSymm)
    (hW'_symm : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (W' i ω).IsSymm)
    (hP'_c : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, Loewner (P' i ω * (P' i ω)ᵀ) 1)
    (hM'_bound : ∀ k ≤ N, ∀ᵐ ω ∂μ,
      0 ≤ traceExp (toC (θ • matrixProcess P' Z' k ω - ψ • matrixProcess P' W' k ω)) ∧
      traceExp (toC (θ • matrixProcess P' Z' k ω - ψ • matrixProcess P' W' k ω)) ≤
        d * Real.exp (θ * k * R)) :
    (∫ ω, traceExp (toC (θ • matrixProcess P' Z' (m + 1) ω - ψ • matrixProcess P' W' (m + 1) ω)) ∂μ) ≤
      (∫ ω, traceExp (toC (θ • matrixProcess P' Z' m ω - ψ • matrixProcess P' W' m ω)) ∂μ) + (d : ℝ) := by
  classical
  let E := matrixProcess P Z
  let V := matrixProcess P W
  let E' := matrixProcess P' Z'
  let V' := matrixProcess P' W'
  let M' (k : ℕ) (ω : Ω) := θ • E' k ω - ψ • V' k ω
  let Φ := stepPhi P W Z m
  have hΦ_meas : Measurable Φ := measurable_stepPhi F P W Z m hmN hP hW hZ
  have hΦ_fst_Fm : Measurable[F m] (Prod.fst ∘ Φ) := measurable_stepPhi_fst F P W Z m hmN hP hW hZ
  have hmN0 : m ≤ N := Nat.le_of_succ_le hmN
  have hsucc1 : 1 ≤ m + 1 := Nat.succ_pos _
  have hmatch : ∀ ω : Ω,
      (∀ j ≤ m, stepEb (Φ ω).1 j = E j ω ∧ stepVb (Φ ω).1 j = V j ω) ∧
      (notStopped m ω ↔ stepNotStopped τ variance (Φ ω).1 m) ∧
      stepM'b τ variance θ ψ (Φ ω).1 = M' m ω ∧
      stepP'b τ variance (Φ ω).1 (m + 1) = P' (m + 1) ω ∧
      stepW'b τ variance (Φ ω).1 (m + 1) = W' (m + 1) ω := by
    intro ω
    have hPb : ∀ i, 1 ≤ i → i ≤ m + 1 → stepPb (Φ ω).1 i = P i ω := by
      intro i hi1 him
      simp only [stepPb, Nat.ne_of_gt hi1, ↓reduceIte]
      by_cases hlt : i - 1 < m
      · ext u v; simp [hlt, Φ, stepPhi, Nat.sub_add_cancel hi1]
      · have heq : i = m + 1 := by omega
        ext u v; simp [heq, Φ, stepPhi]
    have hWb : ∀ i, 1 ≤ i → i ≤ m + 1 → stepWb (Φ ω).1 i = W i ω := by
      intro i hi1 him
      simp only [stepWb, Nat.ne_of_gt hi1, ↓reduceIte]
      by_cases hlt : i - 1 < m
      · ext u v; simp [hlt, Φ, stepPhi, Nat.sub_add_cancel hi1]
      · have heq : i = m + 1 := by omega
        ext u v; simp [heq, Φ, stepPhi]
    have hZb : ∀ i, 1 ≤ i → i ≤ m → stepZb (Φ ω).1 i = Z i ω := by
      intro i hi1 him
      have hlt : i - 1 < m := by omega
      ext u v; simp [stepZb, Nat.ne_of_gt hi1, hlt, Φ, stepPhi, Nat.sub_add_cancel hi1]
    have hEV : ∀ j ≤ m, stepEb (Φ ω).1 j = E j ω ∧ stepVb (Φ ω).1 j = V j ω := by
      intro j hjm
      induction j with
      | zero => simp [stepEb, stepVb, E, V, matrixProcess]
      | succ r ihr =>
        have hr := ihr (Nat.le_of_succ_le hjm)
        dsimp only [stepEb, stepVb, E, V] at hr
        simp only [stepEb, stepVb, E, V, matrixProcess]
        rw [hPb (r + 1) (Nat.succ_pos _) (Nat.le_succ_of_le hjm),
          hWb (r + 1) (Nat.succ_pos _) (Nat.le_succ_of_le hjm),
          hZb (r + 1) (Nat.succ_pos _) hjm, hr.1, hr.2]
        exact ⟨rfl, rfl⟩
    have hns : ∀ r ≤ m, notStopped r ω ↔ stepNotStopped τ variance (Φ ω).1 r := by
      intro r hrm
      rw [hns_def]
      dsimp only [E, V] at hEV
      constructor <;> intro h j hjr
      · rw [(hEV j (le_trans hjr hrm)).1, (hEV j (le_trans hjr hrm)).2]; exact h j hjr
      · rw [← (hEV j (le_trans hjr hrm)).1, ← (hEV j (le_trans hjr hrm)).2]; exact h j hjr
    have hP'eq : ∀ i ≤ m + 1, stepP'b τ variance (Φ ω).1 i = P' i ω := by
      intro i him
      rw [hP'_def]
      by_cases hi0 : i = 0
      · simp [stepP'b, hi0]
      · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        simp only [stepP'b, hi0, ↓reduceIte]
        by_cases hnsω : notStopped (i - 1) ω
        · have hnsb := (hns (i - 1) (by omega)).mp hnsω
          simp [hnsω, hnsb, hPb i hi1 him]
        · have hnsb : ¬ stepNotStopped τ variance (Φ ω).1 (i - 1) :=
            fun h => hnsω ((hns (i - 1) (by omega)).mpr h)
          simp [hnsω, hnsb]
    have hW'eq : ∀ i ≤ m + 1, stepW'b τ variance (Φ ω).1 i = W' i ω := by
      intro i him
      rw [hW'_def]
      by_cases hi0 : i = 0
      · simp [stepW'b, hi0]
      · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        simp only [stepW'b, hi0, ↓reduceIte]
        by_cases hnsω : notStopped (i - 1) ω
        · have hnsb := (hns (i - 1) (by omega)).mp hnsω
          simp [hnsω, hnsb, hWb i hi1 him]
        · have hnsb : ¬ stepNotStopped τ variance (Φ ω).1 (i - 1) :=
            fun h => hnsω ((hns (i - 1) (by omega)).mpr h)
          simp [hnsω, hnsb]
    have hZ'eq : ∀ i ≤ m, stepZ'b τ variance (Φ ω).1 i = Z' i ω := by
      intro i him
      rw [hZ'_def]
      by_cases hi0 : i = 0
      · simp [stepZ'b, hi0]
      · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        simp only [stepZ'b, hi0, ↓reduceIte]
        by_cases hnsω : notStopped (i - 1) ω
        · have hnsb := (hns (i - 1) (by omega)).mp hnsω
          simp [hnsω, hnsb, hZb i hi1 him]
        · have hnsb : ¬ stepNotStopped τ variance (Φ ω).1 (i - 1) :=
            fun h => hnsω ((hns (i - 1) (by omega)).mpr h)
          simp [hnsω, hnsb]
    have hEV' : ∀ r ≤ m,
        matrixProcess (fun i (_ : Unit) => stepP'b τ variance (Φ ω).1 i)
          (fun i (_ : Unit) => stepZ'b τ variance (Φ ω).1 i) r () = E' r ω ∧
        matrixProcess (fun i (_ : Unit) => stepP'b τ variance (Φ ω).1 i)
          (fun i (_ : Unit) => stepW'b τ variance (Φ ω).1 i) r () = V' r ω := by
      intro r hrm
      induction r with
      | zero => simp [E', V', matrixProcess]
      | succ s ihs =>
        have hs := ihs (Nat.le_of_succ_le hrm)
        simp only [E', V', matrixProcess]
        rw [hP'eq (s + 1) (Nat.le_succ_of_le hrm), hW'eq (s + 1) (Nat.le_succ_of_le hrm),
          hZ'eq (s + 1) hrm, hs.1, hs.2]
        exact ⟨rfl, rfl⟩
    refine ⟨hEV, hns m le_rfl, ?_, hP'eq (m + 1) le_rfl, hW'eq (m + 1) le_rfl⟩
    simp only [stepM'b, M', (hEV' m le_rfl).1, (hEV' m le_rfl).2]
  have hM'_step : ∀ ω : Ω,
      M' (m + 1) ω = stepHb τ variance θ ψ (Φ ω).1 +
        θ • (if stepNotStopped τ variance (Φ ω).1 m then Matrix.of (Φ ω).2 else 0) := by
    intro ω
    have hm1 := hmatch ω
    have hZ'succ : Z' (m + 1) ω =
        if stepNotStopped τ variance (Φ ω).1 m then Matrix.of (Φ ω).2 else 0 := by
      rw [hZ'_def]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hnsω : notStopped m ω
      · have ha : stepNotStopped τ variance (Φ ω).1 m := hm1.2.1.mp hnsω
        simp only [if_pos hnsω, if_pos ha]
        ext u v; rfl
      · have ha : ¬ stepNotStopped τ variance (Φ ω).1 m := fun h => hnsω (hm1.2.1.mpr h)
        simp [hnsω, ha]
    simp only [M', E', V', matrixProcess, stepHb, hm1.2.2.1, hm1.2.2.2.1, hm1.2.2.2.2, hZ'succ]
    simp only [M', smul_add, smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    abel
  let ν : Measure (StepBeta d m × Mat d) := μ.map Φ
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hΦ_meas.aemeasurable
  let ν₁ : Measure (StepBeta d m) := ν.fst
  have hν₁_eq : ν₁ = μ.map (Prod.fst ∘ Φ) := by
    simp [ν₁, ν, Measure.fst, Measure.map_map measurable_fst hΦ_meas]
  let f_step : StepBeta d m × Mat d → ℝ := fun p =>
    traceExp (toC_of fun u v => (stepHb τ variance θ ψ p.1 +
      θ • (if stepNotStopped τ variance p.1 m then Matrix.of p.2 else 0)) u v)
  have hf_step_meas : Measurable f_step := by
    have hf_mat : Measurable (fun p : StepBeta d m × Mat d =>
        (fun u v => (stepHb τ variance θ ψ p.1 +
          θ • (if stepNotStopped τ variance p.1 m then Matrix.of p.2 else 0)) u v : Mat d)) := by
      refine measurable_mat_of_entrywise fun u v => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine Measurable.add ((measurable_stepHb τ variance θ ψ u v).comp measurable_fst) ?_
      refine Measurable.const_mul ?_ θ
      have hite : (fun p : StepBeta d m × Mat d =>
          (if stepNotStopped τ variance p.1 m then Matrix.of p.2 else 0) u v) =
          fun p => if stepNotStopped τ variance p.1 m then p.2 u v else 0 := by
        ext p; split_ifs <;> simp
      rw [hite]
      exact Measurable.ite ((measurableSet_stepNotStopped τ variance m).preimage measurable_fst)
        ((measurable_mat_entry u v).comp measurable_snd) measurable_const
    exact measurable_traceExp.comp (measurable_toC_of.comp hf_mat)
  have hf_step_eq : (fun ω => traceExp (toC (M' (m + 1) ω))) = f_step ∘ Φ := by
    ext ω
    simp only [f_step, Function.comp_apply, toC_of, matrix_of_apply_eta, hM'_step ω]
  have hf_step_Φ_int : Integrable (fun ω => traceExp (toC (M' (m + 1) ω))) μ := by
    have hmeas : Measurable (fun ω => traceExp (toC (M' (m + 1) ω))) := by
      rw [hf_step_eq]; exact hf_step_meas.comp hΦ_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((d : ℝ) * Real.exp (θ * (m + 1) * R)) ?_
    filter_upwards [hM'_bound (m + 1) hmN] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    simpa [Nat.cast_add, Nat.cast_one] using hω.2
  have hf_step_int : Integrable f_step ν := by
    rw [integrable_map_measure hf_step_meas.aestronglyMeasurable hΦ_meas.aemeasurable]
    rw [← hf_step_eq]; exact hf_step_Φ_int
  have hf_prev_meas : Measurable (fun b : StepBeta d m => traceExp (toC (stepM'b τ variance θ ψ b)) + (d : ℝ)) := by
    have hM'b_toC : Measurable (fun b : StepBeta d m => toC (stepM'b τ variance θ ψ b)) :=
      measurable_toC_of.comp (measurable_mat_of_entrywise (measurable_stepM'b τ variance θ ψ))
    exact (measurable_traceExp.comp hM'b_toC).add measurable_const
  have hf_prev_Φ_int : Integrable (fun ω => traceExp (toC (M' m ω))) μ := by
    have hmeas : Measurable (fun ω => traceExp (toC (M' m ω))) := by
      have : (fun ω => traceExp (toC (M' m ω))) =
          (fun b => traceExp (toC (stepM'b τ variance θ ψ b))) ∘ (Prod.fst ∘ Φ) := by
        ext ω; simp [(hmatch ω).2.2.1]
      rw [this]
      exact (measurable_traceExp.comp (measurable_toC_of.comp
        (measurable_mat_of_entrywise (measurable_stepM'b τ variance θ ψ)))).comp
        (hΦ_fst_Fm.mono (F.le m) le_rfl)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((d : ℝ) * Real.exp (θ * m * R)) ?_
    filter_upwards [hM'_bound m hmN0] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  have hf_prev_int : Integrable (fun b : StepBeta d m =>
      traceExp (toC (stepM'b τ variance θ ψ b)) + (d : ℝ)) ν₁ := by
    rw [hν₁_eq, integrable_map_measure hf_prev_meas.aestronglyMeasurable
      ((hΦ_fst_Fm.mono (F.le m) le_rfl).aemeasurable)]
    have : (fun b : StepBeta d m => traceExp (toC (stepM'b τ variance θ ψ b)) + (d : ℝ)) ∘ (Prod.fst ∘ Φ) =
        fun ω => traceExp (toC (M' m ω)) + (d : ℝ) := by
      ext ω; simp [(hmatch ω).2.2.1]
    rw [this]
    exact hf_prev_Φ_int.add (integrable_const _)
  have h_b_symm_M' : ∀ᵐ b ∂ν₁, (stepM'b τ variance θ ψ b).IsSymm := by
    have hM_ω : ∀ᵐ ω ∂μ, (M' m ω).IsSymm := by
      have hZ_all : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, (Z' i ω).IsSymm := fun i hi =>
        hZ'_symm i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hmN0)
      have hW_all : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, (W' i ω).IsSymm := fun i hi =>
        hW'_symm i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hmN0)
      filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hZ_all,
          (ae_ball_iff (Finset.countable_toSet _)).mpr hW_all] with ω hZω hWω
      have hE := matrixProcess_symm P' Z' (fun i hi1 him => hZω i (Finset.mem_Icc.mpr ⟨hi1, him⟩))
      have hV := matrixProcess_symm P' W' (fun i hi1 him => hWω i (Finset.mem_Icc.mpr ⟨hi1, him⟩))
      dsimp only [M', E', V']
      simp [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hE.eq, hV.eq]
    have hS_meas : MeasurableSet {b : StepBeta d m | (stepM'b τ variance θ ψ b).IsSymm} := by
      have heq : {b : StepBeta d m | (stepM'b τ variance θ ψ b).IsSymm} =
          ⋂ u : Fin d, ⋂ v : Fin d, {b : StepBeta d m | stepM'b τ variance θ ψ b u v =
            stepM'b τ variance θ ψ b v u} := by
        ext b
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h u v => congrFun (congrFun h.eq v) u,
          fun h => by ext u v; exact h v u⟩
      rw [heq]
      refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
      exact measurableSet_eq_fun (measurable_stepM'b τ variance θ ψ u v)
        (measurable_stepM'b τ variance θ ψ v u)
    rw [hν₁_eq, ae_map_iff (hΦ_fst_Fm.mono (F.le m) le_rfl).aemeasurable hS_meas]
    filter_upwards [hM_ω] with ω hω
    simpa [(hmatch ω).2.2.1] using hω
  have h_b_symm_W' : ∀ᵐ b ∂ν₁, (stepW'b τ variance b (m + 1)).IsSymm := by
    have hS_meas : MeasurableSet {b : StepBeta d m | (stepW'b τ variance b (m + 1)).IsSymm} := by
      have heq : {b : StepBeta d m | (stepW'b τ variance b (m + 1)).IsSymm} =
          ⋂ u : Fin d, ⋂ v : Fin d, {b : StepBeta d m | stepW'b τ variance b (m + 1) u v =
            stepW'b τ variance b (m + 1) v u} := by
        ext b
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h u v => congrFun (congrFun h.eq v) u,
          fun h => by ext u v; exact h v u⟩
      rw [heq]
      refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
      exact measurableSet_eq_fun (measurable_stepW'b τ variance (m + 1) u v)
        (measurable_stepW'b τ variance (m + 1) v u)
    rw [hν₁_eq, ae_map_iff (hΦ_fst_Fm.mono (F.le m) le_rfl).aemeasurable hS_meas]
    filter_upwards [hW'_symm (m + 1) hsucc1 hmN] with ω hω
    simpa [(hmatch ω).2.2.2.2] using hω
  have h_b_symm_W : ∀ᵐ b ∂ν₁, (Matrix.of b.2.2).IsSymm := by
    have hS_meas : MeasurableSet {b : StepBeta d m | (Matrix.of b.2.2).IsSymm} := by
      have heq : {b : StepBeta d m | (Matrix.of b.2.2).IsSymm} =
          ⋂ u : Fin d, ⋂ v : Fin d, {b : StepBeta d m | b.2.2 u v = b.2.2 v u} := by
        ext b
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h u v => congrFun (congrFun h.eq v) u,
          fun h => by ext u v; exact h v u⟩
      rw [heq]
      refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
      exact measurableSet_eq_fun
        ((measurable_mat_entry u v).comp (measurable_snd.comp measurable_snd))
        ((measurable_mat_entry v u).comp (measurable_snd.comp measurable_snd))
    rw [hν₁_eq, ae_map_iff (hΦ_fst_Fm.mono (F.le m) le_rfl).aemeasurable hS_meas]
    filter_upwards [hWs (m + 1) hsucc1 hmN] with ω hω
    exact hω
  have h_b_P'_c : ∀ᵐ b ∂ν₁, Loewner (stepP'b τ variance b (m + 1) * (stepP'b τ variance b (m + 1))ᵀ) 1 := by
    have hq : ∀ q : Fin d → ℚ, ∀ᵐ b ∂ν₁,
        (∑ u, ∑ v, (q u : ℝ) * (stepP'b τ variance b (m + 1) * (stepP'b τ variance b (m + 1))ᵀ) u v * (q v : ℝ)) ≤
        ∑ u, ∑ v, (q u : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) u v * (q v : ℝ) := by
      intro q
      let gL : StepBeta d m → ℝ := fun b =>
        ∑ u, ∑ v, (q u : ℝ) * (stepP'b τ variance b (m + 1) * (stepP'b τ variance b (m + 1))ᵀ) u v * (q v : ℝ)
      have hgL_meas : Measurable gL := by
        refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine ((Finset.measurable_sum _ fun c _ =>
          (measurable_stepP'b τ variance (m + 1) u c).mul
            (measurable_stepP'b τ variance (m + 1) v c)).const_mul _).mul_const _
      have hS_meas : MeasurableSet {b : StepBeta d m | gL b ≤
          ∑ u, ∑ v, (q u : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) u v * (q v : ℝ)} :=
        measurableSet_le hgL_meas measurable_const
      rw [hν₁_eq, ae_map_iff (hΦ_fst_Fm.mono (F.le m) le_rfl).aemeasurable hS_meas]
      filter_upwards [hP'_c (m + 1) hsucc1 hmN] with ω hω
      simpa [gL, (hmatch ω).2.2.2.1] using hω (fun u => (q u : ℝ))
    filter_upwards [ae_all_iff.mpr hq] with b hb
    exact quad_nonneg_of_rat _ _ hb
  have h_b_goodZ : ∀ᵐ b ∂ν₁, ∀ᵐ z ∂(ν.condKernel b), (Matrix.of z).IsSymm ∧ opNorm (Matrix.of z) ≤ R := by
    let goodZ : Set (Mat d) := {z | (Matrix.of z).IsSymm ∧ opNorm (Matrix.of z) ≤ R}
    have hgoodZ_meas : MeasurableSet goodZ := by
      have h1 : MeasurableSet {z : Mat d | (Matrix.of z).IsSymm} := by
        have heq : {z : Mat d | (Matrix.of z).IsSymm} = ⋂ u : Fin d, ⋂ v : Fin d, {z : Mat d | z u v = z v u} := by
          ext z
          simp only [Set.mem_setOf_eq, Set.mem_iInter]
          exact ⟨fun h u v => congrFun (congrFun h.eq v) u,
            fun h => by ext u v; exact h v u⟩
        rw [heq]
        refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
        exact measurableSet_eq_fun (measurable_mat_entry u v) (measurable_mat_entry v u)
      have h2 : MeasurableSet {z : Mat d | opNorm (Matrix.of z) ≤ R} :=
        (continuous_norm.comp continuous_mat_to_l2Op).measurable measurableSet_Iic
      exact h1.inter h2
    let ind : StepBeta d m × Mat d → ENNReal := fun p => if p.2 ∈ goodZ then 0 else 1
    have hind_meas : Measurable ind := measurable_const.ite (hgoodZ_meas.preimage measurable_snd) measurable_const
    have hlint := Measure.lintegral_condKernel hind_meas (ρ := ν)
    have hzero : (∫⁻ p, ind p ∂ν) = 0 := by
      rw [lintegral_map hind_meas hΦ_meas]
      refine (lintegral_eq_zero_iff (hind_meas.comp hΦ_meas)).mpr ?_
      filter_upwards [hZs (m + 1) hsucc1 hmN, hincrement (m + 1) hsucc1 hmN] with ω hsym hnorm
      have hmem : (Φ ω).2 ∈ goodZ := ⟨hsym, hnorm⟩
      simp [ind, hmem]
    rw [hzero] at hlint
    have hae : ∀ᵐ b ∂ν₁, (∫⁻ z, ind (b, z) ∂(ν.condKernel b)) = 0 := by
      dsimp only [ν₁]
      exact (lintegral_eq_zero_iff (Measurable.lintegral_kernel_prod_right hind_meas)).mp hlint
    filter_upwards [hae] with b hb
    have haez := (lintegral_eq_zero_iff (hind_meas.comp measurable_prodMk_left)).mp hb
    filter_upwards [haez] with z hz
    by_contra hbad
    simp [ind, goodZ, hbad] at hz
  have h_b_mean0 : ∀ᵐ b ∂ν₁, (∫ z, toC_of z ∂(ν.condKernel b)) = 0 := by
    have hentry : ∀ u v, ∀ᵐ b ∂ν₁, (∫ z, z u v ∂(ν.condKernel b)) = 0 ∧
        Integrable (fun z : Mat d => z u v) (ν.condKernel b) := fun u v => by
      let fz : StepBeta d m × Mat d → ℝ := fun p => p.2 u v
      have hfz_meas : Measurable fz := (measurable_mat_entry u v).comp measurable_snd
      have hfz_int : Integrable fz ν := by
        rw [integrable_map_measure hfz_meas.aestronglyMeasurable hΦ_meas.aemeasurable]
        refine Integrable.of_bound
          ((((hZ (m + 1) hsucc1 hmN u v).mono (F.le _) le_rfl)).aestronglyMeasurable) R ?_
        filter_upwards [hincrement (m + 1) hsucc1 hmN] with ω hω
        simpa [fz, Φ, stepPhi, Real.norm_eq_abs] using le_trans (abs_entry_le_opNorm _ u v) hω
      have hset : ∀ s : Set (StepBeta d m), MeasurableSet s →
          ∫ b in s, (∫ z, z u v ∂(ν.condKernel b)) ∂ν₁ = 0 := fun s hs => by
        rw [Measure.setIntegral_condKernel_univ_right hs hfz_int.integrableOn]
        have hs_pre : (Prod.fst ∘ Φ) ⁻¹' s = Φ ⁻¹' (s ×ˢ Set.univ) := by ext ω; simp
        rw [setIntegral_map (hs.prod MeasurableSet.univ) hfz_meas.aestronglyMeasurable hΦ_meas.aemeasurable]
        rw [← hs_pre]
        have hs_Fm : MeasurableSet[F m] ((Prod.fst ∘ Φ) ⁻¹' s) := hΦ_fst_Fm hs
        have hZ_int : Integrable (fun ω => Z (m + 1) ω u v) μ := by
          refine Integrable.of_bound
            (((hZ (m + 1) hsucc1 hmN u v).mono (F.le _) le_rfl).aestronglyMeasurable) R ?_
          filter_upwards [hincrement (m + 1) hsucc1 hmN] with ω hω
          simpa [Real.norm_eq_abs] using le_trans (abs_entry_le_opNorm _ u v) hω
        have hce := setIntegral_condExp (F.le m) hZ_int hs_Fm
        calc (∫ ω in (Prod.fst ∘ Φ) ⁻¹' s, fz (Φ ω) ∂μ)
            = ∫ ω in (Prod.fst ∘ Φ) ⁻¹' s, Z (m + 1) ω u v ∂μ := rfl
          _ = ∫ ω in (Prod.fst ∘ Φ) ⁻¹' s, μ[fun ξ => Z (m + 1) ξ u v | F m] ω ∂μ := hce.symm
          _ = ∫ ω in (Prod.fst ∘ Φ) ⁻¹' s, (0 : ℝ) ∂μ := by
              refine setIntegral_congr_ae (F.le m _ hs_Fm) ?_
              filter_upwards [hmean (m + 1) hsucc1 hmN] with ω hω _
              have := congrArg (fun M => M u v) hω
              simpa [conditionalMatrix] using this
          _ = 0 := integral_zero _ _
      have hpos := ae_nonneg_of_forall_setIntegral_nonneg hfz_int.integral_condKernel
        fun s hs _ => (hset s hs).ge
      have hneg := ae_nonneg_of_forall_setIntegral_nonneg hfz_int.integral_condKernel.neg
        fun s hs _ => by simp only [Pi.neg_apply]; rw [integral_neg, hset s hs, neg_zero]
      filter_upwards [hpos, hneg, hfz_int.condKernel_ae] with b h1 h2 hint_z
      exact ⟨le_antisymm (neg_nonneg.mp h2) h1, hint_z⟩
    have hall_uv : ∀ᵐ b ∂ν₁, ∀ u v : Fin d, (∫ z, z u v ∂(ν.condKernel b)) = 0 ∧
        Integrable (fun z : Mat d => z u v) (ν.condKernel b) :=
      ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => hentry u v
    have hcomp_int : Integrable (fun p : StepBeta d m × Mat d => toC_of p.2) ν := by
      have hmeas : Measurable (fun p : StepBeta d m × Mat d => toC_of p.2) :=
        measurable_toC_of.comp measurable_snd
      rw [integrable_map_measure hmeas.aestronglyMeasurable hΦ_meas.aemeasurable]
      let K : Set (Mat d) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R
      have hK_cpt : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      obtain ⟨C, hC_bd⟩ := hK_cpt.exists_bound_of_continuousOn continuous_toC_of.continuousOn
      refine Integrable.of_bound (hmeas.comp hΦ_meas).aestronglyMeasurable (max C 0) ?_
      filter_upwards [hincrement (m + 1) hsucc1 hmN] with ω hω
      have hmem : (Φ ω).2 ∈ K := fun u _ v _ => by
        simpa [Φ, stepPhi, abs_le] using le_trans (abs_entry_le_opNorm _ u v) hω
      exact le_trans (hC_bd _ hmem) (le_max_left _ _)
    filter_upwards [hall_uv, hcomp_int.condKernel_ae] with b hb hintb
    ext u v
    let entryL : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun A => A u v
        map_add' := fun _ _ => rfl
        map_smul' := fun c A => by simp [Complex.real_smul] }
    let entryCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
      ⟨entryL, entryL.continuous_of_finiteDimensional⟩
    have heq := (entryCLM.integral_comp_comm hintb).symm
    change (∫ z, toC_of z ∂(ν.condKernel b)) u v = 0
    rw [show (∫ z, toC_of z ∂(ν.condKernel b)) u v =
        entryCLM (∫ z, toC_of z ∂(ν.condKernel b)) from rfl, heq]
    have hint_real : Integrable (fun z : Mat d => z u v) (ν.condKernel b) := (hb u v).2
    have hco : (∫ z, ((z u v : ℝ) : ℂ) ∂(ν.condKernel b)) =
        ((∫ z, z u v ∂(ν.condKernel b) : ℝ) : ℂ) := by
      simpa using Complex.ofRealCLM.integral_comp_comm hint_real
    change ∫ z, ((z u v : ℝ) : ℂ) ∂(ν.condKernel b) = 0
    rw [hco, (hb u v).1, Complex.ofReal_zero]
  have h_b_var : ∀ᵐ b ∂ν₁,
      loewnerLE (∫ z, (toC_of z) ^ 2 ∂(ν.condKernel b)) (toC (Matrix.of b.2.2)) := by
    let sqMat (z : Mat d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of z * Matrix.of z
    let Imat (b : StepBeta d m) : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun u v => ∫ z, sqMat z u v ∂(ν.condKernel b)
    have hsq_int : ∀ u v, Integrable (fun p : StepBeta d m × Mat d => sqMat p.2 u v) ν := fun u v => by
      have hmeas : Measurable (fun p : StepBeta d m × Mat d => sqMat p.2 u v) := by
        simp only [sqMat, Matrix.mul_apply, Matrix.of_apply]
        exact Finset.measurable_sum _ fun r _ =>
          ((measurable_mat_entry u r).comp measurable_snd).mul
            ((measurable_mat_entry r v).comp measurable_snd)
      rw [integrable_map_measure hmeas.aestronglyMeasurable hΦ_meas.aemeasurable]
      have hmeasω : Measurable (fun ω => (Z (m + 1) ω * Z (m + 1) ω) u v) := by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun r _ =>
          ((hZ (m + 1) hsucc1 hmN u r).mono (F.le _) le_rfl).mul
            ((hZ (m + 1) hsucc1 hmN r v).mono (F.le _) le_rfl)
      refine Integrable.of_bound hmeasω.aestronglyMeasurable ((d : ℝ) * R ^ 2) ?_
      filter_upwards [hincrement (m + 1) hsucc1 hmN] with ω hω
      simp only [Real.norm_eq_abs, sqMat, Φ, stepPhi, Matrix.mul_apply, Matrix.of_apply]
      calc |∑ r : Fin d, Z (m + 1) ω u r * Z (m + 1) ω r v|
          ≤ ∑ r : Fin d, |Z (m + 1) ω u r * Z (m + 1) ω r v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin d, R ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul, sq]
            exact mul_le_mul (le_trans (abs_entry_le_opNorm _ _ _) hω)
              (le_trans (abs_entry_le_opNorm _ _ _) hω) (abs_nonneg _) hR.le
        _ = (d : ℝ) * R ^ 2 := by simp [Finset.sum_const]
    have hq : ∀ q : Fin d → ℚ, ∀ᵐ b ∂ν₁,
        (∑ u, ∑ v, (q u : ℝ) * Imat b u v * (q v : ℝ)) ≤
        ∑ u, ∑ v, (q u : ℝ) * (Matrix.of b.2.2) u v * (q v : ℝ) := fun q => by
      let gL : StepBeta d m × Mat d → ℝ := fun p => ∑ u, ∑ v, (q u : ℝ) * sqMat p.2 u v * (q v : ℝ)
      have hgL_int : Integrable gL ν :=
        integrable_finset_sum _ fun u _ => integrable_finset_sum _ fun v _ =>
          ((hsq_int u v).const_mul _).mul_const _
      have hgL_b_int : Integrable (fun b => ∫ z, gL (b, z) ∂(ν.condKernel b)) ν₁ :=
        hgL_int.integral_condKernel
      have hK_all : ∀ K : ℕ, ∀ᵐ b ∂ν₁, b ∈ {b : StepBeta d m | ∀ u v, |b.2.2 u v| ≤ (K : ℝ)} →
          (∫ z, gL (b, z) ∂(ν.condKernel b)) ≤
          ∑ u, ∑ v, (q u : ℝ) * (Matrix.of b.2.2) u v * (q v : ℝ) := fun K => by
        let B_K : Set (StepBeta d m) := {b | ∀ u v, |b.2.2 u v| ≤ (K : ℝ)}
        have hBK_meas : MeasurableSet B_K := by
          have heq : B_K = ⋂ u : Fin d, ⋂ v : Fin d, {b : StepBeta d m | |b.2.2 u v| ≤ (K : ℝ)} := by
            ext b; simp [B_K]
          rw [heq]
          refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
          exact (((measurable_mat_entry u v).comp (measurable_snd.comp measurable_snd)).abs) measurableSet_Iic
        let gR : StepBeta d m → ℝ := fun b => ∑ u, ∑ v, (q u : ℝ) * (Matrix.of b.2.2) u v * (q v : ℝ)
        have hgR_meas : Measurable gR := by
          refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => ?_
          exact ((((measurable_mat_entry u v).comp (measurable_snd.comp measurable_snd)).const_mul _).mul_const _)
        have hgR_int : IntegrableOn gR B_K ν₁ := by
          refine IntegrableOn.of_bound (measure_lt_top ν₁ B_K) hgR_meas.aestronglyMeasurable
            (∑ u : Fin d, ∑ v : Fin d, |(q u : ℝ)| * (K : ℝ) * |(q v : ℝ)|) ?_
          filter_upwards [ae_restrict_mem hBK_meas] with b hb
          simp only [gR, Real.norm_eq_abs]
          calc |∑ u, ∑ v, (q u : ℝ) * b.2.2 u v * (q v : ℝ)|
              ≤ ∑ u, |∑ v, (q u : ℝ) * b.2.2 u v * (q v : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u, ∑ v, |(q u : ℝ) * b.2.2 u v * (q v : ℝ)| :=
                Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u, ∑ v, |(q u : ℝ)| * (K : ℝ) * |(q v : ℝ)| := by
                refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
                rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hb u v) (abs_nonneg _)) (abs_nonneg _)
        have hdiff_int : Integrable (fun b => gR b - ∫ z, gL (b, z) ∂(ν.condKernel b)) (ν₁.restrict B_K) :=
          hgR_int.sub (hgL_b_int.restrict)
        have hnonneg : ∀ᵐ b ∂(ν₁.restrict B_K), 0 ≤ gR b - ∫ z, gL (b, z) ∂(ν.condKernel b) := by
          refine ae_nonneg_of_forall_setIntegral_nonneg hdiff_int fun s hs _ => ?_
          rw [Measure.restrict_restrict hs]
          have hsBK : MeasurableSet (s ∩ B_K) := hs.inter hBK_meas
          rw [integral_sub (hgR_int.mono_set Set.inter_subset_right) (hgL_b_int.integrableOn)]
          rw [sub_nonneg]
          rw [Measure.setIntegral_condKernel_univ_right hsBK hgL_int.integrableOn]
          have hs_pre : (Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K) = Φ ⁻¹' ((s ∩ B_K) ×ˢ Set.univ) := by
            ext ω; simp
          have hgL_meas : Measurable gL := by
            refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => ?_
            simp only [sqMat, Matrix.mul_apply, Matrix.of_apply]
            exact ((Finset.measurable_sum _ fun r _ =>
              ((measurable_mat_entry u r).comp measurable_snd).mul
                ((measurable_mat_entry r v).comp measurable_snd)).const_mul _).mul_const _
          rw [setIntegral_map (hsBK.prod MeasurableSet.univ) hgL_meas.aestronglyMeasurable hΦ_meas.aemeasurable]
          rw [hν₁_eq, setIntegral_map hsBK hgR_meas.aestronglyMeasurable
            (hΦ_fst_Fm.mono (F.le m) le_rfl).aemeasurable]
          rw [← hs_pre]
          have hs_Fm : MeasurableSet[F m] ((Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K)) := hΦ_fst_Fm hsBK
          have hzz_e : ∀ u v, Integrable (fun ω => (Z (m + 1) ω * Z (m + 1) ω) u v) μ := fun u v => by
            have := hsq_int u v
            rw [integrable_map_measure (by
              simp only [sqMat, Matrix.mul_apply, Matrix.of_apply]
              exact (Finset.measurable_sum _ fun r _ =>
                ((measurable_mat_entry u r).comp measurable_snd).mul
                  ((measurable_mat_entry r v).comp measurable_snd)).aestronglyMeasurable)
              hΦ_meas.aemeasurable] at this
            exact this
          have hZZ_int : Integrable (fun ω => ∑ u, ∑ v, (q u : ℝ) * (Z (m + 1) ω * Z (m + 1) ω) u v * (q v : ℝ)) μ :=
            integrable_finset_sum _ fun u _ => integrable_finset_sum _ fun v _ =>
              ((hzz_e u v).const_mul _).mul_const _
          have hW_intOn : IntegrableOn (fun ω => ∑ u, ∑ v, (q u : ℝ) * W (m + 1) ω u v * (q v : ℝ))
              ((Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K)) μ := by
            have hmeasW : Measurable (fun ω => ∑ u, ∑ v, (q u : ℝ) * W (m + 1) ω u v * (q v : ℝ)) := by
              refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => ?_
              exact (((((hW (m + 1) hsucc1 hmN u v).mono (F.le _) le_rfl).const_mul _).mul_const _))
            refine IntegrableOn.of_bound (measure_lt_top μ _) hmeasW.aestronglyMeasurable
              (∑ u : Fin d, ∑ v : Fin d, |(q u : ℝ)| * (K : ℝ) * |(q v : ℝ)|) ?_
            filter_upwards [ae_restrict_mem (F.le m _ (hΦ_fst_Fm hsBK))] with ω hω
            have hmemBK : (Φ ω).1 ∈ B_K := hω.2
            simp only [Real.norm_eq_abs]
            calc |∑ u, ∑ v, (q u : ℝ) * W (m + 1) ω u v * (q v : ℝ)|
                ≤ ∑ u, |∑ v, (q u : ℝ) * W (m + 1) ω u v * (q v : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ u, ∑ v, |(q u : ℝ) * W (m + 1) ω u v * (q v : ℝ)| :=
                  Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ u, ∑ v, |(q u : ℝ)| * (K : ℝ) * |(q v : ℝ)| := by
                  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
                  rw [abs_mul, abs_mul]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hmemBK u v) (abs_nonneg _)) (abs_nonneg _)
          have hce_sum := condQuadForm_ae μ (F m) (fun ξ => Z (m + 1) ξ * Z (m + 1) ξ) q hzz_e
          have hce_int := setIntegral_condExp (F.le m) hZZ_int hs_Fm
          calc (∫ ω in (Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K), gL (Φ ω) ∂μ)
              = ∫ ω in (Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K),
                  ∑ u, ∑ v, (q u : ℝ) * (Z (m + 1) ω * Z (m + 1) ω) u v * (q v : ℝ) ∂μ := rfl
            _ = ∫ ω in (Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K),
                  μ[fun ω => ∑ u, ∑ v, (q u : ℝ) * (Z (m + 1) ω * Z (m + 1) ω) u v * (q v : ℝ) | F m] ω ∂μ :=
                hce_int.symm
            _ = ∫ ω in (Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K),
                  ∑ u, ∑ v, (q u : ℝ) * conditionalMatrix μ (F m) (fun ξ => Z (m + 1) ξ * Z (m + 1) ξ) ω u v * (q v : ℝ) ∂μ :=
                setIntegral_congr_ae (F.le m _ hs_Fm) (hce_sum.symm.mono fun ω hω _ => hω)
            _ ≤ ∫ ω in (Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K),
                  ∑ u, ∑ v, (q u : ℝ) * W (m + 1) ω u v * (q v : ℝ) ∂μ := by
                refine setIntegral_mono_ae ?_ hW_intOn ?_
                · have hint_ce : Integrable (μ[fun ξ => ∑ u, ∑ v, (q u : ℝ) *
                      (Z (m + 1) ξ * Z (m + 1) ξ) u v * (q v : ℝ) | F m]) μ := integrable_condExp
                  exact (hint_ce.congr hce_sum.symm).integrableOn
                · filter_upwards [hvariance (m + 1) hsucc1 hmN] with ω hω
                  simpa using hω (fun u => (q u : ℝ))
            _ = ∫ ω in (Prod.fst ∘ Φ) ⁻¹' (s ∩ B_K), gR ((Prod.fst ∘ Φ) ω) ∂μ := rfl
        rw [ae_restrict_iff' hBK_meas] at hnonneg
        filter_upwards [hnonneg] with b hb hmem
        linarith [hb hmem]
      have h_univ : ∀ᵐ b ∂ν₁, (∫ z, gL (b, z) ∂(ν.condKernel b)) ≤
          ∑ u, ∑ v, (q u : ℝ) * (Matrix.of b.2.2) u v * (q v : ℝ) := by
        filter_upwards [ae_all_iff.mpr hK_all] with b hb
        let K : ℕ := Nat.ceil (∑ u : Fin d, ∑ v : Fin d, |b.2.2 u v|)
        refine hb K fun u v => ?_
        have hle : |b.2.2 u v| ≤ ∑ u', ∑ v', |b.2.2 u' v'| := by
          refine le_trans (Finset.single_le_sum (fun v' _ => abs_nonneg (b.2.2 u v')) (Finset.mem_univ v)) ?_
          exact Finset.single_le_sum (fun u' _ => Finset.sum_nonneg fun v' _ => abs_nonneg (b.2.2 u' v'))
            (Finset.mem_univ u)
        exact le_trans hle (Nat.le_ceil _)
      have hsq_cond_ae : ∀ u v, ∀ᵐ b ∂ν₁, Integrable (fun z => sqMat z u v) (ν.condKernel b) :=
        fun u v => (hsq_int u v).condKernel_ae
      have hall_sq : ∀ᵐ b ∂ν₁, ∀ u v, Integrable (fun z => sqMat z u v) (ν.condKernel b) :=
        ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => hsq_cond_ae u v
      filter_upwards [h_univ, hall_sq] with b hb hint_uv
      have hsplit : (∫ z, gL (b, z) ∂(ν.condKernel b)) =
          ∑ u, ∑ v, (q u : ℝ) * Imat b u v * (q v : ℝ) := by
        dsimp [gL]
        rw [integral_finset_sum _ fun u _ => integrable_finset_sum _ fun v _ =>
          ((hint_uv u v).const_mul _).mul_const _]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [integral_finset_sum _ fun v _ => ((hint_uv u v).const_mul _).mul_const _]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [integral_mul_const, integral_const_mul]
        simp [Imat, mul_assoc]
      linarith
    have hcomp_sq_int : Integrable (fun p : StepBeta d m × Mat d => (toC_of p.2) ^ 2) ν := by
      have hmeas : Measurable (fun p : StepBeta d m × Mat d => (toC_of p.2) ^ 2) :=
        (measurable_toC_of.comp measurable_snd).pow_const 2
      rw [integrable_map_measure hmeas.aestronglyMeasurable hΦ_meas.aemeasurable]
      let K : Set (Mat d) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R
      have hK_cpt : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      obtain ⟨C, hC_bd⟩ := hK_cpt.exists_bound_of_continuousOn (continuous_toC_of.pow 2).continuousOn
      refine Integrable.of_bound (hmeas.comp hΦ_meas).aestronglyMeasurable (max C 0) ?_
      filter_upwards [hincrement (m + 1) hsucc1 hmN] with ω hω
      have hmem : (Φ ω).2 ∈ K := fun u _ v _ => by
        simpa [Φ, stepPhi, abs_le] using le_trans (abs_entry_le_opNorm _ u v) hω
      exact le_trans (hC_bd _ hmem) (le_max_left _ _)
    have hq_le : ∀ᵐ b ∂ν₁, ∀ q : Fin d → ℚ,
        (∑ u, ∑ v, (q u : ℝ) * Imat b u v * (q v : ℝ)) ≤
        ∑ u, ∑ v, (q u : ℝ) * (Matrix.of b.2.2) u v * (q v : ℝ) :=
      ae_all_iff.mpr hq
    have hall_sq_b : ∀ᵐ b ∂ν₁, ∀ u v, Integrable (fun z => sqMat z u v) (ν.condKernel b) :=
      ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => (hsq_int u v).condKernel_ae
    filter_upwards [hq_le, hall_sq_b, h_b_symm_W, h_b_goodZ, hcomp_sq_int.condKernel_ae] with
        b hb hint_uv hWsymm hgoodZ hint_sq
    have hImat_eq : toC (Imat b) = ∫ z, (toC_of z) ^ 2 ∂(ν.condKernel b) := by
      ext u v
      let entryL : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℂ :=
        { toFun := fun A => A u v
          map_add' := fun _ _ => rfl
          map_smul' := fun c A => by simp [Complex.real_smul] }
      let entryCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
        ⟨entryL, entryL.continuous_of_finiteDimensional⟩
      have heq := (entryCLM.integral_comp_comm hint_sq).symm
      change (Imat b u v : ℂ) = entryCLM (∫ z, (toC_of z) ^ 2 ∂(ν.condKernel b))
      rw [heq]
      have hco : ((∫ z, sqMat z u v ∂(ν.condKernel b) : ℝ) : ℂ) =
          ∫ z, ((sqMat z u v : ℝ) : ℂ) ∂(ν.condKernel b) := by
        simpa using (Complex.ofRealCLM.integral_comp_comm (hint_uv u v)).symm
      have hImat_uv : (Imat b u v : ℂ) = ((∫ z, sqMat z u v ∂(ν.condKernel b) : ℝ) : ℂ) := rfl
      rw [hImat_uv, hco]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      change ((sqMat z u v : ℝ) : ℂ) = (toC_of z ^ 2) u v
      rw [pow_two, toC_of, ← toC_mul]
      rfl
    have hImat_symm : (Imat b).IsSymm := by
      have hsym_sq : ∀ᵐ z ∂(ν.condKernel b), (sqMat z).IsSymm := by
        filter_upwards [hgoodZ] with z hz
        simp [sqMat, Matrix.IsSymm, Matrix.transpose_mul, hz.1.eq]
      ext u v
      simp only [Imat, Matrix.transpose_apply, Matrix.of_apply]
      refine integral_congr_ae ?_
      filter_upwards [hsym_sq] with z hz
      exact congrArg (fun M => M v u) hz.eq.symm
    rw [← hImat_eq]
    exact loewner_to_loewnerLE hImat_symm hWsymm (quad_nonneg_of_rat _ _ hb)
  have hpoint_ae : ∀ᵐ b ∂ν₁,
      (∫ z, f_step (b, z) ∂(ν.condKernel b)) ≤
        traceExp (toC (stepM'b τ variance θ ψ b)) + (d : ℝ) := by
    filter_upwards [h_b_symm_M', h_b_symm_W', h_b_P'_c, h_b_goodZ, h_b_mean0, h_b_var] with
        b hMs hWs_b hPc_b hgoodZ hmean0 hvar_b
    let η := ν.condKernel b
    by_cases hact : stepNotStopped τ variance b m
    · have hW'_eq : stepW'b τ variance b (m + 1) = Matrix.of b.2.2 := by
        simp [stepW'b, stepWb, hact]
      let X : Mat d → Matrix (Fin d) (Fin d) ℂ := toC_of
      have hX_meas : Measurable X := measurable_toC_of
      have hX_herm : ∀ᵐ z ∂η, (X z).IsHermitian := by
        filter_upwards [hgoodZ] with z hz
        exact isHermitian_toC hz.1
      have hX_lmax : ∀ᵐ z ∂η, lambdaMax (X z) ≤ R := by
        filter_upwards [hgoodZ] with z hz
        exact le_trans (lambdaMax_toC_le_of_loewner hz.1 (loewner_smul_one_of_opNorm_le _ le_rfl)) hz.2
      let K : Set (Mat d) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R
      have hK_cpt : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have hmemK : ∀ᵐ z ∂η, z ∈ K := by
        filter_upwards [hgoodZ] with z hz u _ v _
        simpa [abs_le] using le_trans (abs_entry_le_opNorm (Matrix.of z) u v) hz.2
      obtain ⟨CX, hCX⟩ := hK_cpt.exists_bound_of_continuousOn continuous_toC_of.continuousOn
      have hX_memLp : MemLp X 2 η := by
        refine MemLp.of_bound hX_meas.aestronglyMeasurable (max CX 0) ?_
        filter_upwards [hmemK] with z hz
        exact le_trans (hCX z hz) (le_max_left _ _)
      have hθX_exp_int : Integrable (fun z => matrixExp (θ • X z)) η := by
        let _instQ : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
        have hcont : Continuous (fun z => matrixExp (θ • X z)) :=
          (NormedSpace.exp_continuous (𝔸 := Matrix (Fin d) (Fin d) ℂ)).comp
            (continuous_const_smul θ |>.comp continuous_toC_of)
        obtain ⟨CE, hCE⟩ := hK_cpt.exists_bound_of_continuousOn hcont.continuousOn
        refine Integrable.of_bound (measurable_matrixExp.comp (hX_meas.const_smul θ)).aestronglyMeasurable
          (max CE 0) ?_
        filter_upwards [hmemK] with z hz
        exact le_trans (hCE z hz) (le_max_left _ _)
      have hH_symm : (stepHb τ variance θ ψ b).IsSymm := by
        have hPMP : (stepP'b τ variance b (m + 1) * stepM'b τ variance θ ψ b *
            (stepP'b τ variance b (m + 1))ᵀ).IsSymm := by
          simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, hMs.eq]
        simp [stepHb, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hPMP.eq, hWs_b.eq]
      have hlieb := ch3_probabilistic_lieb η (toC (stepHb τ variance θ ψ b)) (isHermitian_toC hH_symm)
        (fun z => θ • X z) (hX_meas.const_smul θ)
        (hX_herm.mono fun z hz => by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hz.eq])
        hθX_exp_int
      have hmgf := bernstein_mgf_cgf η X R θ hR hθ_pos hθ_lt hX_meas hX_herm hX_memLp hmean0 hX_lmax
      have hlog_herm : (toC (stepHb τ variance θ ψ b) +
          matrixLog (∫ z, matrixExp (θ • X z) ∂η)).IsHermitian := by
        have h1 : (toC (stepHb τ variance θ ψ b)).IsHermitian := isHermitian_toC hH_symm
        have h2 : (matrixLog (∫ z, matrixExp (θ • X z) ∂η)).IsHermitian := IsSelfAdjoint.cfc
        exact h1.add h2
      have hP_herm : (toC (stepP'b τ variance b (m + 1)) * toC (stepM'b τ variance θ ψ b) *
          (toC (stepP'b τ variance b (m + 1)))ᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, (isHermitian_toC hMs).eq, Matrix.mul_assoc]
      have hlo_step : loewnerLE
          (toC (stepHb τ variance θ ψ b) + matrixLog (∫ z, matrixExp (θ • X z) ∂η))
          (toC (stepP'b τ variance b (m + 1)) * toC (stepM'b τ variance θ ψ b) *
            (toC (stepP'b τ variance b (m + 1)))ᴴ) := by
        have hψ_le : loewnerLE (matrixLog (∫ z, matrixExp (θ • X z) ∂η))
            (ψ • toC (stepW'b τ variance b (m + 1))) := by
          change (((ψ • toC (stepW'b τ variance b (m + 1))) -
            matrixLog (∫ z, matrixExp (θ • X z) ∂η)).PosSemidef)
          have h1 := hmgf.2
          have h2 := hvar_b
          rw [← hψ_def] at h1
          change (ψ • ∫ z, X z ^ 2 ∂η - matrixLog (∫ z, matrixExp (θ • X z) ∂η)).PosSemidef at h1
          change (toC (Matrix.of b.2.2) - ∫ z, X z ^ 2 ∂η).PosSemidef at h2
          rw [hW'_eq]
          have h3 : (ψ • (toC (Matrix.of b.2.2) - ∫ z, X z ^ 2 ∂η)).PosSemidef := by
            rw [← Complex.coe_smul]
            exact h2.smul (Complex.zero_le_real.mpr hψ_pos.le)
          have heq : ψ • toC (Matrix.of b.2.2) - matrixLog (∫ z, matrixExp (θ • X z) ∂η) =
              (ψ • (toC (Matrix.of b.2.2) - ∫ z, X z ^ 2 ∂η)) +
              (ψ • ∫ z, X z ^ 2 ∂η - matrixLog (∫ z, matrixExp (θ • X z) ∂η)) := by
            rw [smul_sub]; abel
          rw [heq]
          exact h3.add h1
        have heq_rhs : toC (stepHb τ variance θ ψ b) + ψ • toC (stepW'b τ variance b (m + 1)) =
            toC (stepP'b τ variance b (m + 1)) * toC (stepM'b τ variance θ ψ b) *
              (toC (stepP'b τ variance b (m + 1)))ᴴ := by
          simp only [stepHb, toC_sub, toC_mul, toC_smul, toC_conjTranspose]
          abel
        rw [← heq_rhs]
        change ((toC (stepHb τ variance θ ψ b) + ψ • toC (stepW'b τ variance b (m + 1))) -
          (toC (stepHb τ variance θ ψ b) + matrixLog (∫ z, matrixExp (θ • X z) ∂η))).PosSemidef
        have hdiff : (toC (stepHb τ variance θ ψ b) + ψ • toC (stepW'b τ variance b (m + 1))) -
            (toC (stepHb τ variance θ ψ b) + matrixLog (∫ z, matrixExp (θ • X z) ∂η)) =
            ψ • toC (stepW'b τ variance b (m + 1)) - matrixLog (∫ z, matrixExp (θ • X z) ∂η) := by abel
        rw [hdiff]
        exact hψ_le
      have hmono := ch8_trace_exp_monotone _ _ hlog_herm hP_herm hlo_step
      have hPc_C : loewnerLE (toC (stepP'b τ variance b (m + 1)) *
          (toC (stepP'b τ variance b (m + 1)))ᴴ) 1 := by
        rw [toC_conjTranspose, ← toC_mul, ← toC_one]
        exact loewner_to_loewnerLE (by simp [Matrix.IsSymm, Matrix.transpose_mul])
          (by simp [Matrix.IsSymm]) hPc_b
      have hconj := traceExp_conj_le (toC (stepM'b τ variance θ ψ b))
        (toC (stepP'b τ variance b (m + 1))) (isHermitian_toC hMs) hPc_C
      have hf_eq : (fun z => f_step (b, z)) =
          fun z => traceExp (toC (stepHb τ variance θ ψ b) + θ • X z) := by
        ext z
        simp only [f_step, hact, ↓reduceIte, toC_of, matrix_of_apply_eta, toC_add, toC_smul, X]
      rw [hf_eq]
      exact hlieb.trans (hmono.trans hconj)
    · have hP1 : stepP'b τ variance b (m + 1) = 1 := by simp [stepP'b, hact]
      have hW0 : stepW'b τ variance b (m + 1) = 0 := by simp [stepW'b, hact]
      have hHb_eq : stepHb τ variance θ ψ b = stepM'b τ variance θ ψ b := by
        simp [stepHb, hP1, hW0]
      have hf_eq : (fun z => f_step (b, z)) = fun _ => traceExp (toC (stepM'b τ variance θ ψ b)) := by
        ext z
        simp only [f_step, hact, ↓reduceIte, smul_zero, add_zero, toC_of, matrix_of_apply_eta, hHb_eq]
      rw [hf_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
  calc (∫ ω, traceExp (toC (M' (m + 1) ω)) ∂μ)
      = ∫ ω, f_step (Φ ω) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => congrFun hf_step_eq ω)
    _ = ∫ p, f_step p ∂ν := (integral_map hΦ_meas.aemeasurable hf_step_meas.aestronglyMeasurable).symm
    _ = ∫ b, ∫ z, f_step (b, z) ∂(ν.condKernel b) ∂ν₁ := (Measure.integral_condKernel hf_step_int).symm
    _ ≤ ∫ b, (traceExp (toC (stepM'b τ variance θ ψ b)) + (d : ℝ)) ∂ν₁ :=
        integral_mono_ae hf_step_int.integral_condKernel hf_prev_int hpoint_ae
    _ = (∫ ω, (traceExp (toC (M' m ω)) + (d : ℝ)) ∂μ) := by
        rw [hν₁_eq, integral_map (hΦ_fst_Fm.mono (F.le m) le_rfl).aemeasurable hf_prev_meas.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp [(hmatch ω).2.2.1])
    _ = (∫ ω, traceExp (toC (M' m ω)) ∂μ) + (d : ℝ) := by
        rw [integral_add hf_prev_Φ_int (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]

private lemma contractive_freedman_one_sided {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d N : ℕ) [NeZero d]
    (F : Filtration ℕ mΩ)
    (P W Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (R variance τ : ℝ) (hR : 0 < R) (hv : 0 ≤ variance) (hτ : 0 < τ)
    (hP : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => P i ω u v))
    (hW : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => W i ω u v))
    (hZ : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F i] (fun ω => Z i ω u v))
    (hWs : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (W i ω).IsSymm)
    (hZs : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hPc : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, Loewner (P i ω * (P i ω)ᵀ) 1)
    (hmean : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, conditionalMatrix μ (F (i - 1)) (Z i) ω = 0)
    (hvariance : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ,
      Loewner (conditionalMatrix μ (F (i - 1)) (fun ξ => Z i ξ * Z i ξ) ω) (W i ω))
    (hincrement : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, opNorm (Z i ω) ≤ R) :
    μ {ω | ∃ i ≤ N, τ ≤ lambdaMax (toC (matrixProcess P Z i ω)) ∧
        opNorm (matrixProcess P W i ω) ≤ variance} ≤
      ENNReal.ofReal (d * (N + 1) * freedmanFactor R variance τ) := by
  classical
  let θ : ℝ := if variance = 0 then 3 / (2 * R) else τ / (variance + R * τ / 3)
  let ψ : ℝ := (θ ^ 2 / 2) / (1 - θ * R / 3)
  have hθ_pos : 0 < θ := by
    by_cases hv0 : variance = 0
    · simp only [θ, hv0, ↓reduceIte]; positivity
    · have hv_pos : 0 < variance := lt_of_le_of_ne hv (Ne.symm hv0)
      simp only [θ, hv0, ↓reduceIte]; positivity
  have hθ_lt : θ < 3 / R := by
    by_cases hv0 : variance = 0
    · simp only [θ, hv0, ↓reduceIte]
      rw [div_lt_div_iff₀ (by positivity) hR]; nlinarith
    · have hv_pos : 0 < variance := lt_of_le_of_ne hv (Ne.symm hv0)
      simp only [θ, hv0, ↓reduceIte]
      rw [div_lt_div_iff₀ (by positivity) hR]; nlinarith
  have hden_pos : 0 < 1 - θ * R / 3 := by
    have : θ * R < 3 := (lt_div_iff₀ hR).mp hθ_lt
    linarith
  have hψ_pos : 0 < ψ := div_pos (by positivity) hden_pos
  have hexp_eq : Real.exp (-(θ * τ - ψ * variance)) = freedmanFactor R variance τ := by
    have hdenom : 2 * variance + (2 / 3 : ℝ) * R * τ ≠ 0 := by
      have : 0 < 2 * variance + (2 / 3 : ℝ) * R * τ := by positivity
      exact this.ne'
    simp only [freedmanFactor, hdenom, ↓reduceIte]
    congr 1
    by_cases hv0 : variance = 0
    · simp only [θ, ψ, hv0, ↓reduceIte, mul_zero, sub_zero]
      field_simp; ring
    · simp only [θ, ψ, hv0, ↓reduceIte]
      have hv_pos : 0 < variance := lt_of_le_of_ne hv (Ne.symm hv0)
      have h1 : variance + R * τ / 3 ≠ 0 := by positivity
      have h2 : 1 - τ / (variance + R * τ / 3) * R / 3 = variance / (variance + R * τ / 3) := by
        field_simp; ring
      rw [h2]
      field_simp; ring
  let E := matrixProcess P Z
  let V := matrixProcess P W
  let notStopped (k : ℕ) (ω : Ω) : Prop :=
    ∀ j ≤ k, ¬ (τ ≤ lambdaMaxProxy (E j ω) ∧ opNorm (V j ω) ≤ variance)
  let P' (i : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    if i = 0 then 0 else if notStopped (i - 1) ω then P i ω else 1
  let W' (i : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    if i = 0 then 0 else if notStopped (i - 1) ω then W i ω else 0
  let Z' (i : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    if i = 0 then 0 else if notStopped (i - 1) ω then Z i ω else 0
  let E' := matrixProcess P' Z'
  let V' := matrixProcess P' W'
  let M' (i : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ := θ • E' i ω - ψ • V' i ω
  have hE_symm_all : ∀ᵐ ω ∂μ, ∀ j ≤ N, (E j ω).IsSymm := by
    have hZ_all : ∀ᵐ ω ∂μ, ∀ i, 1 ≤ i → i ≤ N → (Z i ω).IsSymm := by
      have : ∀ i ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i hi =>
        hZs i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr this] with ω hω i hi1 hiN
      exact hω i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩)
    filter_upwards [hZ_all] with ω hω j hjN
    exact matrixProcess_symm P Z (fun i hi1 hij => hω i hi1 (le_trans hij hjN))
  have hW_psd_all : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, Loewner 0 (W i ω) := fun i hi1 hiN => by
    have h0 := loewner_zero_cond_sq_ae μ F Z R i (hZ i hi1 hiN) (hZs i hi1 hiN) (hincrement i hi1 hiN)
    filter_upwards [h0, hvariance i hi1 hiN] with ω h0ω hvω x
    exact le_trans (h0ω x) (hvω x)
  have hZ'_symm : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (Z' i ω).IsSymm := fun i hi1 hiN => by
    filter_upwards [hZs i hi1 hiN] with ω hω
    simp only [Z', Nat.ne_of_gt hi1, ↓reduceIte]
    split_ifs <;> [exact hω; simp [Matrix.IsSymm]]
  have hW'_symm : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (W' i ω).IsSymm := fun i hi1 hiN => by
    filter_upwards [hWs i hi1 hiN] with ω hω
    simp only [W', Nat.ne_of_gt hi1, ↓reduceIte]
    split_ifs <;> [exact hω; simp [Matrix.IsSymm]]
  have hW'_psd : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, Loewner 0 (W' i ω) := fun i hi1 hiN => by
    filter_upwards [hW_psd_all i hi1 hiN] with ω hω
    simp only [W', Nat.ne_of_gt hi1, ↓reduceIte]
    split_ifs with h
    · exact hω
    · intro x; simp
  have hP'_c : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, Loewner (P' i ω * (P' i ω)ᵀ) 1 := fun i hi1 hiN => by
    filter_upwards [hPc i hi1 hiN] with ω hω
    simp only [P', Nat.ne_of_gt hi1, ↓reduceIte]
    split_ifs
    · exact hω
    · intro x; simp
  have hZ'_norm : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, opNorm (Z' i ω) ≤ R := fun i hi1 hiN => by
    filter_upwards [hincrement i hi1 hiN] with ω hω
    simp only [Z', Nat.ne_of_gt hi1, ↓reduceIte]
    split_ifs
    · exact hω
    · simp [opNorm_eq_norm, hR.le]
  have hE'_norm_det : ∀ ω k, (∀ i ∈ Finset.Icc 1 k, Loewner (P' i ω * (P' i ω)ᵀ) 1) →
      (∀ i ∈ Finset.Icc 1 k, opNorm (Z' i ω) ≤ R) → opNorm (E' k ω) ≤ (k : ℝ) * R := by
    intro ω k hPω hZω
    induction k with
    | zero => simp [E', matrixProcess, opNorm_eq_norm]
    | succ m ih =>
      have hm := ih
        (fun i hi => hPω i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩))
        (fun i hi => hZω i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩))
      have hPnorm := opNorm_le_one_of_loewner_mul_transpose (P' (m + 1) ω)
        (hPω (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩))
      have hPt_norm : opNorm (P' (m + 1) ω)ᵀ ≤ 1 := by rw [opNorm_transpose]; exact hPnorm
      have hZm := hZω (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩)
      simp only [E', matrixProcess, opNorm_eq_norm] at hm hPnorm hPt_norm hZm ⊢
      calc ‖P' (m + 1) ω * matrixProcess P' Z' m ω * (P' (m + 1) ω)ᵀ + Z' (m + 1) ω‖
          ≤ ‖P' (m + 1) ω * matrixProcess P' Z' m ω * (P' (m + 1) ω)ᵀ‖ + ‖Z' (m + 1) ω‖ :=
            norm_add_le _ _
        _ ≤ ‖P' (m + 1) ω‖ * ‖matrixProcess P' Z' m ω‖ * ‖(P' (m + 1) ω)ᵀ‖ + ‖Z' (m + 1) ω‖ := by
            gcongr
            exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ 1 * ((m : ℝ) * R) * 1 + R := by gcongr
        _ = ((m + 1 : ℕ) : ℝ) * R := by push_cast; ring
  have hE'_norm_all : ∀ k ≤ N, ∀ᵐ ω ∂μ, opNorm (E' k ω) ≤ (k : ℝ) * R := fun k hkN => by
    have hP_all : ∀ i ∈ Finset.Icc 1 k, ∀ᵐ ω ∂μ, Loewner (P' i ω * (P' i ω)ᵀ) 1 := fun i hi =>
      hP'_c i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hkN)
    have hZ_all : ∀ i ∈ Finset.Icc 1 k, ∀ᵐ ω ∂μ, opNorm (Z' i ω) ≤ R := fun i hi =>
      hZ'_norm i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hkN)
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hP_all,
        (ae_ball_iff (Finset.countable_toSet _)).mpr hZ_all] with ω hPω hZω
    exact hE'_norm_det ω k hPω hZω
  have hM'_bound : ∀ k ≤ N, ∀ᵐ ω ∂μ,
      0 ≤ traceExp (toC (M' k ω)) ∧ traceExp (toC (M' k ω)) ≤ d * Real.exp (θ * k * R) := by
    intro k hkN
    have hV_all : ∀ i ∈ Finset.Icc 1 k, ∀ᵐ ω ∂μ, Loewner 0 (W' i ω) := fun i hi =>
      hW'_psd i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hkN)
    have hZ_all : ∀ i ∈ Finset.Icc 1 k, ∀ᵐ ω ∂μ, (Z' i ω).IsSymm := fun i hi =>
      hZ'_symm i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hkN)
    have hW_all : ∀ i ∈ Finset.Icc 1 k, ∀ᵐ ω ∂μ, (W' i ω).IsSymm := fun i hi =>
      hW'_symm i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hkN)
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hV_all,
        (ae_ball_iff (Finset.countable_toSet _)).mpr hZ_all,
        (ae_ball_iff (Finset.countable_toSet _)).mpr hW_all,
        hE'_norm_all k hkN] with ω hVω hZω hWω hEnorm
    have hE_symm : (E' k ω).IsSymm :=
      matrixProcess_symm P' Z' (fun i hi1 hik => hZω i (Finset.mem_Icc.mpr ⟨hi1, hik⟩))
    have hV_symm : (V' k ω).IsSymm :=
      matrixProcess_symm P' W' (fun i hi1 hik => hWω i (Finset.mem_Icc.mpr ⟨hi1, hik⟩))
    have hV_psd : Loewner 0 (V' k ω) :=
      matrixProcess_psd P' W' (fun i hi1 hik => hVω i (Finset.mem_Icc.mpr ⟨hi1, hik⟩))
    have hM_symm : (M' k ω).IsSymm := by
      simp [M', Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hE_symm.eq, hV_symm.eq]
    refine ⟨?_, ?_⟩
    · exact (ch3_tail_spectral_comparison (toC (M' k ω)) (isHermitian_toC hM_symm) 1).1.trans_eq
        (by simp)
    · have hlo1 : Loewner (M' k ω) ((θ * k * R) • (1 : Matrix (Fin d) (Fin d) ℝ)) := fun x => by
        have hVx : 0 ≤ ∑ u, ∑ v, x u * V' k ω u v * x v := by simpa using hV_psd x
        have hEx := loewner_smul_one_of_opNorm_le (E' k ω) hEnorm x
        have hsplit : (∑ u, ∑ v, x u * M' k ω u v * x v) =
            θ * (∑ u, ∑ v, x u * E' k ω u v * x v) -
            ψ * (∑ u, ∑ v, x u * V' k ω u v * x v) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            simp [M']; ring
        have hrhs : (∑ u, ∑ v, x u * ((θ * k * R) • (1 : Matrix (Fin d) (Fin d) ℝ)) u v * x v) =
            θ * (∑ u, ∑ v, x u * ((↑k * R) • (1 : Matrix (Fin d) (Fin d) ℝ)) u v * x v) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            by_cases huv : u = v <;> simp [huv]; ring
        rw [hsplit, hrhs]
        nlinarith [hθ_pos, hψ_pos]
      have hloC := loewner_to_loewnerLE hM_symm (by simp [Matrix.IsSymm, Matrix.transpose_smul]) hlo1
      rw [toC_smul, toC_one] at hloC
      have hmono := ch8_trace_exp_monotone (toC (M' k ω)) ((θ * k * R) • 1)
        (isHermitian_toC hM_symm) (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
            Matrix.conjTranspose_one]) hloC
      have heq0 : traceExp (((θ * k * R) • (1 : Matrix (Fin d) (Fin d) ℂ))) =
          d * Real.exp (θ * k * R) := by
        have htr := traceExp_add_smul_one (0 : Matrix (Fin d) (Fin d) ℂ) (θ * k * R)
        have htr0 : traceExp (0 : Matrix (Fin d) (Fin d) ℂ) = d := by
          simp [traceExp, matrixExp, NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_fin]
        rw [zero_add, htr0] at htr
        simpa [mul_comm, mul_assoc] using htr
      exact hmono.trans_eq heq0
  have htrace_ind : ∀ k ≤ N,
      (∫ ω, traceExp (toC (M' k ω)) ∂μ) ≤ (d : ℝ) * (k + 1) := by
    intro k hkN
    induction k with
    | zero =>
      have h0 : (fun ω => traceExp (toC (M' 0 ω))) = fun _ => (d : ℝ) := by
        ext ω
        simp [M', E', V', matrixProcess, toC_zero, traceExp, matrixExp, NormedSpace.exp_zero,
          Matrix.trace_one, Fintype.card_fin]
      rw [h0, integral_const, probReal_univ, smul_eq_mul, one_mul]
      simp
    | succ m ih =>
      have hm := ih (Nat.le_of_succ_le hkN)
      have hstep := contractive_freedman_step μ F P W Z P' W' Z' R variance τ θ ψ
        hR hθ_pos hθ_lt hψ_pos rfl m hkN notStopped (fun _ _ => Iff.rfl)
        (fun _ _ => by dsimp only [P']; split_ifs <;> simp)
        (fun _ _ => by dsimp only [W']; split_ifs <;> simp)
        (fun _ _ => by dsimp only [Z']; split_ifs <;> simp)
        hP hW hZ hWs hZs hmean hvariance hincrement hZ'_symm hW'_symm hP'_c hM'_bound
      calc (∫ ω, traceExp (toC (M' (m + 1) ω)) ∂μ)
          ≤ (∫ ω, traceExp (toC (M' m ω)) ∂μ) + (d : ℝ) := hstep
        _ ≤ (d : ℝ) * (m + 1) + (d : ℝ) := by gcongr
        _ = (d : ℝ) * (↑(m + 1) + 1) := by push_cast; ring
  -- Tail bound via Markov's inequality at k = N
  let Bad := {ω | ∃ i ≤ N, τ ≤ lambdaMax (toC (E i ω)) ∧ opNorm (V i ω) ≤ variance}
  let Good := {ω | Real.exp (θ * τ - ψ * variance) ≤ traceExp (toC (M' N ω))}
  have hM'N_int : Integrable (fun ω => traceExp (toC (M' N ω))) μ := by
    have hmeas : Measurable (fun ω => traceExp (toC (M' N ω))) := by
      have hP'm : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => P' i ω u v) := by
        intro i hi1 hiN u v
        simp only [P', Nat.ne_of_gt hi1, ↓reduceIte]
        have hns_meas : MeasurableSet[F (i - 1)] {ω | notStopped (i - 1) ω} := by
          have heq : {ω | notStopped (i - 1) ω} = ⋂ j ∈ Finset.range i,
              {ω | τ ≤ lambdaMaxProxy (E j ω) ∧ opNorm (V j ω) ≤ variance}ᶜ := by
            ext ω; simp [notStopped]; constructor <;> intro h j hj
            · exact h j (by omega)
            · exact h j (by omega)
          rw [heq]
          refine Finset.measurableSet_biInter _ fun j hj => ?_
          have hji : j ≤ i - 1 := by have := Finset.mem_range.mp hj; omega
          have hjN : j ≤ N := le_trans hji (le_trans (Nat.sub_le _ _) hiN)
          have hEj : ∀ a b, Measurable[F (i - 1)] (fun ω => E j ω a b) := fun a b =>
            (matrixProcess_measurable F P Z j
              (fun r hr1 hrj => hP r hr1 (le_trans hrj hjN))
              (fun r hr1 hrj => hZ r hr1 (le_trans hrj hjN)) a b).mono (F.mono hji) le_rfl
          have hVj : ∀ a b, Measurable[F (i - 1)] (fun ω => V j ω a b) := fun a b =>
            (matrixProcess_measurable F P W j
              (fun r hr1 hrj => hP r hr1 (le_trans hrj hjN))
              (fun r hr1 hrj a b => (hW r hr1 (le_trans hrj hjN) a b).mono (F.mono (Nat.sub_le _ _)) le_rfl)
              a b).mono (F.mono hji) le_rfl
          exact MeasurableSet.compl ((measurable_comp_entrywise hEj continuous_lambdaMaxProxy measurableSet_Ici).inter
            (measurable_comp_entrywise hVj continuous_norm measurableSet_Iic))
        have heq : (fun ω => (if notStopped (i - 1) ω then P i ω else 1) u v) =
            fun ω => if notStopped (i - 1) ω then P i ω u v else
              (1 : Matrix (Fin d) (Fin d) ℝ) u v := by
          ext ω; split_ifs <;> rfl
        rw [heq]
        exact Measurable.ite hns_meas (hP i hi1 hiN u v) measurable_const
      have hZ'm : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F i] (fun ω => Z' i ω u v) := by
        intro i hi1 hiN u v
        simp only [Z', Nat.ne_of_gt hi1, ↓reduceIte]
        have hns_meas : MeasurableSet[F i] {ω | notStopped (i - 1) ω} := by
          have heq : {ω | notStopped (i - 1) ω} = ⋂ j ∈ Finset.range i,
              {ω | τ ≤ lambdaMaxProxy (E j ω) ∧ opNorm (V j ω) ≤ variance}ᶜ := by
            ext ω; simp [notStopped]; constructor <;> intro h j hj
            · exact h j (by omega)
            · exact h j (by omega)
          rw [heq]
          refine Finset.measurableSet_biInter _ fun j hj => ?_
          have hji : j ≤ i := by have := Finset.mem_range.mp hj; omega
          have hjN : j ≤ N := le_trans (by have := Finset.mem_range.mp hj; omega) hiN
          have hEj : ∀ a b, Measurable[F i] (fun ω => E j ω a b) := fun a b =>
            (matrixProcess_measurable F P Z j
              (fun r hr1 hrj => hP r hr1 (le_trans hrj hjN))
              (fun r hr1 hrj => hZ r hr1 (le_trans hrj hjN)) a b).mono (F.mono hji) le_rfl
          have hVj : ∀ a b, Measurable[F i] (fun ω => V j ω a b) := fun a b =>
            (matrixProcess_measurable F P W j
              (fun r hr1 hrj => hP r hr1 (le_trans hrj hjN))
              (fun r hr1 hrj a b => (hW r hr1 (le_trans hrj hjN) a b).mono (F.mono (Nat.sub_le _ _)) le_rfl)
              a b).mono (F.mono hji) le_rfl
          exact MeasurableSet.compl ((measurable_comp_entrywise hEj continuous_lambdaMaxProxy measurableSet_Ici).inter
            (measurable_comp_entrywise hVj continuous_norm measurableSet_Iic))
        · have heq : (fun ω => (if notStopped (i - 1) ω then Z i ω else 0) u v) =
              fun ω => if notStopped (i - 1) ω then Z i ω u v else 0 := by
            ext ω; split_ifs <;> simp
          rw [heq]
          exact Measurable.ite hns_meas (hZ i hi1 hiN u v) measurable_const
      have hW'm : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F i] (fun ω => W' i ω u v) := by
        intro i hi1 hiN u v
        simp only [W', Nat.ne_of_gt hi1, ↓reduceIte]
        have hns_meas : MeasurableSet[F i] {ω | notStopped (i - 1) ω} := by
          have heq : {ω | notStopped (i - 1) ω} = ⋂ j ∈ Finset.range i,
              {ω | τ ≤ lambdaMaxProxy (E j ω) ∧ opNorm (V j ω) ≤ variance}ᶜ := by
            ext ω; simp [notStopped]; constructor <;> intro h j hj
            · exact h j (by omega)
            · exact h j (by omega)
          rw [heq]
          refine Finset.measurableSet_biInter _ fun j hj => ?_
          have hji : j ≤ i := by have := Finset.mem_range.mp hj; omega
          have hjN : j ≤ N := le_trans (by have := Finset.mem_range.mp hj; omega) hiN
          have hEj : ∀ a b, Measurable[F i] (fun ω => E j ω a b) := fun a b =>
            (matrixProcess_measurable F P Z j
              (fun r hr1 hrj => hP r hr1 (le_trans hrj hjN))
              (fun r hr1 hrj => hZ r hr1 (le_trans hrj hjN)) a b).mono (F.mono hji) le_rfl
          have hVj : ∀ a b, Measurable[F i] (fun ω => V j ω a b) := fun a b =>
            (matrixProcess_measurable F P W j
              (fun r hr1 hrj => hP r hr1 (le_trans hrj hjN))
              (fun r hr1 hrj a b => (hW r hr1 (le_trans hrj hjN) a b).mono (F.mono (Nat.sub_le _ _)) le_rfl)
              a b).mono (F.mono hji) le_rfl
          exact MeasurableSet.compl ((measurable_comp_entrywise hEj continuous_lambdaMaxProxy measurableSet_Ici).inter
            (measurable_comp_entrywise hVj continuous_norm measurableSet_Iic))
        · have heq : (fun ω => (if notStopped (i - 1) ω then W i ω else 0) u v) =
              fun ω => if notStopped (i - 1) ω then W i ω u v else 0 := by
            ext ω; split_ifs <;> simp
          rw [heq]
          exact Measurable.ite hns_meas ((hW i hi1 hiN u v).mono (F.mono (Nat.sub_le _ _)) le_rfl) measurable_const
      have hE'm := matrixProcess_measurable F P' Z' N hP'm hZ'm
      have hV'm := matrixProcess_measurable F P' W' N hP'm hW'm
      have hM'm : ∀ u v, Measurable (fun ω => M' N ω u v) := fun u v =>
        (((hE'm u v).mono (F.le N) le_rfl).const_mul θ).sub
          (((hV'm u v).mono (F.le N) le_rfl).const_mul ψ)
      exact measurable_traceExp.comp (measurable_toC_of.comp (measurable_mat_of_entrywise hM'm))
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((d : ℝ) * Real.exp (θ * N * R)) ?_
    filter_upwards [hM'_bound N le_rfl] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  have hBad_sub : ∀ᵐ ω ∂μ, ω ∈ Bad → ω ∈ Good := by
    have hZ'_all : ∀ i ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, (Z' i ω).IsSymm := fun i hi =>
      hZ'_symm i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    have hW'_all : ∀ i ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, (W' i ω).IsSymm := fun i hi =>
      hW'_symm i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    filter_upwards [hE_symm_all, (ae_ball_iff (Finset.countable_toSet _)).mpr hZ'_all,
        (ae_ball_iff (Finset.countable_toSet _)).mpr hW'_all] with ω hEsymm hZ's hW's hbad
    rcases hbad with ⟨i0, hi0N, hi0_lmax, hi0_var⟩
    have hproxy : ∃ i ≤ N, τ ≤ lambdaMaxProxy (E i ω) ∧ opNorm (V i ω) ≤ variance :=
      ⟨i0, hi0N, by rwa [lambdaMaxProxy_eq_lambdaMax (hEsymm i0 hi0N)], hi0_var⟩
    let k0 := Nat.find hproxy
    have hk0_spec := Nat.find_spec hproxy
    have hk0N : k0 ≤ N := hk0_spec.1
    have hk0_min : ∀ j < k0, ¬ (τ ≤ lambdaMaxProxy (E j ω) ∧ opNorm (V j ω) ≤ variance) :=
      fun j hj h => Nat.find_min hproxy hj ⟨Nat.le_of_lt (lt_of_lt_of_le hj hk0N), h⟩
    have hEV_k0 : ∀ r ≤ k0, E' r ω = E r ω ∧ V' r ω = V r ω := by
      intro r hrk0
      induction r with
      | zero => simp [E', V', E, V, matrixProcess]
      | succ s ihs =>
        have hs := ihs (Nat.le_of_succ_le hrk0)
        have hns : notStopped s ω := fun j hjs => hk0_min j (by omega)
        simp only [E', V', E, V, matrixProcess, P', Z', W', Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, hns, hs.1, hs.2, and_self]
    have hEV_freeze : ∀ r, k0 ≤ r → E' r ω = E k0 ω ∧ V' r ω = V k0 ω := by
      intro r hkr
      induction r with
      | zero =>
        have hk00 : k0 = 0 := Nat.eq_zero_of_le_zero hkr
        rw [hk00]; exact hEV_k0 0 (Nat.zero_le k0)
      | succ s ihs =>
        by_cases hks : k0 = s + 1
        · rw [hks]; exact hEV_k0 (s + 1) (Nat.le_of_eq hks.symm)
        · have hle : k0 ≤ s := by omega
          have hs := ihs hle
          have hns : ¬ notStopped s ω := fun h => h k0 (by omega) ⟨hk0_spec.2.1, hk0_spec.2.2⟩
          simp only [E', V', matrixProcess, P', Z', W', Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, hns, hs.1, hs.2]
          simp
    have hEN := (hEV_freeze N hk0N).1
    have hVN := (hEV_freeze N hk0N).2
    have hEN_symm : (E' N ω).IsSymm := by rw [hEN]; exact hEsymm k0 hk0N
    have hVN_symm : (V' N ω).IsSymm :=
      matrixProcess_symm P' W' (fun i hi1 hiN => hW's i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩))
    have hlmax_k0 : τ ≤ lambdaMax (toC (E' N ω)) := by
      rw [hEN, ← lambdaMaxProxy_eq_lambdaMax (hEsymm k0 hk0N)]
      exact hk0_spec.2.1
    have hvar_k0 : opNorm (V' N ω) ≤ variance := by rw [hVN]; exact hk0_spec.2.2
    have hV_lo : loewnerLE (toC (V' N ω)) (variance • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [← toC_one, ← toC_smul]
      exact loewner_to_loewnerLE hVN_symm (by simp [Matrix.IsSymm, Matrix.transpose_smul])
        (loewner_smul_one_of_opNorm_le (V' N ω) hvar_k0)
    have htail := (ch3_tail_spectral_comparison (toC (E' N ω)) (isHermitian_toC hEN_symm) θ).2.1 hθ_pos
    have hexp_le : Real.exp (θ * τ) ≤ traceExp (θ • toC (E' N ω)) :=
      le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlmax_k0 hθ_pos.le)) htail
    have hM_herm : (toC (M' N ω)).IsHermitian := by
      refine isHermitian_toC ?_
      simp [M', Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, hEN_symm.eq, hVN_symm.eq]
    have hshift_herm : (toC (M' N ω) + (ψ * variance) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hM_herm.eq, Matrix.conjTranspose_smul,
        star_trivial, Matrix.conjTranspose_one]
    have hlo_M : loewnerLE (θ • toC (E' N ω)) (toC (M' N ω) + (ψ * variance) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      change ((toC (M' N ω) + (ψ * variance) • 1) - θ • toC (E' N ω)).PosSemidef
      have heq : (toC (M' N ω) + (ψ * variance) • (1 : Matrix (Fin d) (Fin d) ℂ)) - θ • toC (E' N ω) =
          ψ • (variance • (1 : Matrix (Fin d) (Fin d) ℂ) - toC (V' N ω)) := by
        simp only [M', toC_sub, toC_smul]
        rw [smul_sub, smul_smul]
        abel
      rw [heq, ← Complex.coe_smul]
      exact hV_lo.smul (Complex.zero_le_real.mpr hψ_pos.le)
    have hmono := ch8_trace_exp_monotone _ _
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (isHermitian_toC hEN_symm).eq])
      hshift_herm hlo_M
    have hshift := traceExp_add_smul_one (toC (M' N ω)) (ψ * variance)
    have hcomb : Real.exp (θ * τ) ≤ Real.exp (ψ * variance) * traceExp (toC (M' N ω)) := by
      linarith
    have hdiv : Real.exp (θ * τ - ψ * variance) ≤ traceExp (toC (M' N ω)) := by
      rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
      linarith
    exact hdiv
  have hmarkov : Real.exp (θ * τ - ψ * variance) * (μ Good).toReal ≤
      ∫ ω, traceExp (toC (M' N ω)) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (by
      filter_upwards [hM'_bound N le_rfl] with ω hω; exact hω.1) hM'N_int _
  have hmeas_Bad_le_Good : μ Bad ≤ μ Good := measure_mono_ae hBad_sub
  have hGood_toReal : (μ Good).toReal ≤ (d : ℝ) * (N + 1) * freedmanFactor R variance τ := by
    have h1 : (μ Good).toReal * Real.exp (θ * τ - ψ * variance) ≤ (d : ℝ) * (N + 1) := by
      linarith [htrace_ind N le_rfl]
    calc (μ Good).toReal
        ≤ (d : ℝ) * (N + 1) / Real.exp (θ * τ - ψ * variance) :=
          (le_div_iff₀ (Real.exp_pos _)).mpr h1
      _ = (d : ℝ) * (N + 1) * Real.exp (-(θ * τ - ψ * variance)) := by
          rw [div_eq_mul_inv, Real.exp_neg]
      _ = (d : ℝ) * (N + 1) * freedmanFactor R variance τ := by rw [hexp_eq]
  have hBad_le : μ Bad ≤ ENNReal.ofReal ((d : ℝ) * (N + 1) * freedmanFactor R variance τ) := by
    calc μ Bad ≤ μ Good := hmeas_Bad_le_Good
      _ = ENNReal.ofReal (μ Good).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ Good)).symm
      _ ≤ ENNReal.ofReal ((d : ℝ) * (N + 1) * freedmanFactor R variance τ) :=
          ENNReal.ofReal_le_ofReal hGood_toReal
  exact hBad_le

end ContractiveFreedmanHelpers

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d N : ℕ) (hd : 0 < d)
    (F : Filtration ℕ mΩ)
    (P W Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (R variance τ : ℝ) (hR : 0 ≤ R) (hv : 0 ≤ variance) (hτ : 0 ≤ τ)
    (hP : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => P i ω u v))
    (hW : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i - 1)] (fun ω => W i ω u v))
    (hZ : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F i] (fun ω => Z i ω u v))
    (hWs : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (W i ω).IsSymm)
    (hZs : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hPc : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ,
      Loewner (P i ω * (P i ω).transpose) 1)
    (hmean : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ,
      conditionalMatrix μ (F (i - 1)) (Z i) ω = 0)
    (hvariance : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ,
      Loewner (conditionalMatrix μ (F (i - 1)) (fun ξ => Z i ξ * Z i ξ) ω) (W i ω))
    (hincrement : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, opNorm (Z i ω) ≤ R) :
    μ {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
      opNorm (matrixProcess P W i ω) ≤ variance} ≤
      ENNReal.ofReal (2 * d * (N + 1) * freedmanFactor R variance τ) := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hff : freedmanFactor R variance 0 = 1 := by
      by_cases h0 : 2 * variance + (2 / 3 : ℝ) * R * 0 = 0 <;> simp [freedmanFactor]
    rw [hff]
    have hge1 : (1 : ℝ) ≤ 2 * d * (N + 1) * 1 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hN1 : (1 : ℝ) ≤ N + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      nlinarith
    calc μ {ω | ∃ i ≤ N, 0 ≤ opNorm (matrixProcess P Z i ω) ∧
            opNorm (matrixProcess P W i ω) ≤ variance}
        ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (2 * d * (N + 1) * 1) := ENNReal.ofReal_le_ofReal hge1
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
    by_cases hR0 : R = 0
    · subst hR0
      have hZ0 : ∀ i ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, Z i ω = 0 := fun i hi => by
        filter_upwards [hincrement i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2] with ω hω
        ext u v
        have hab := abs_entry_le_opNorm (Z i ω) u v
        have h0 : |Z i ω u v| ≤ 0 := le_trans hab hω
        exact abs_nonpos_iff.mp h0
      have hE0 : ∀ᵐ ω ∂μ, ∀ i ≤ N, matrixProcess P Z i ω = 0 := by
        filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hZ0] with ω hω i hiN
        induction i with
        | zero => simp [matrixProcess]
        | succ m ih =>
          have hm := ih (Nat.le_of_succ_le hiN)
          have hZm := hω (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hiN⟩)
          simp [matrixProcess, hm, hZm]
      have hnull : μ {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
          opNorm (matrixProcess P W i ω) ≤ variance} = 0 := by
        refine le_antisymm ?_ bot_le
        calc μ {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
                opNorm (matrixProcess P W i ω) ≤ variance}
            ≤ μ {ω | ¬ ∀ i ≤ N, matrixProcess P Z i ω = 0} := by
              refine measure_mono fun ω ⟨i, hiN, hτi, _⟩ h_all => ?_
              have hzero : opNorm (matrixProcess P Z i ω) = 0 := by
                rw [h_all i hiN]; simp [opNorm_eq_norm]
              linarith
          _ = 0 := by rwa [ae_iff] at hE0
      rw [hnull]
      exact bot_le
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      let S_pos := {ω | ∃ i ≤ N, τ ≤ TroppMatrixConcentration.lambdaMax
        (toC (matrixProcess P Z i ω)) ∧ opNorm (matrixProcess P W i ω) ≤ variance}
      let S_neg := {ω | ∃ i ≤ N, τ ≤ TroppMatrixConcentration.lambdaMax
        (toC (matrixProcess P (fun i ξ => -Z i ξ) i ω)) ∧ opNorm (matrixProcess P W i ω) ≤ variance}
      have h_pos := contractive_freedman_one_sided μ d N F P W Z R variance τ
        hR_pos hv hτ_pos hP hW hZ hWs hZs hPc hmean hvariance hincrement
      have h_neg := contractive_freedman_one_sided μ d N F P W (fun i ξ => -Z i ξ) R variance τ
        hR_pos hv hτ_pos hP hW
        (fun i hi1 hiN u v => (hZ i hi1 hiN u v).neg)
        hWs
        (fun i hi1 hiN => by
          filter_upwards [hZs i hi1 hiN] with ω hω
          simpa [Matrix.IsSymm, Matrix.transpose_neg] using congrArg Neg.neg hω.eq)
        hPc
        (fun i hi1 hiN => by
          have hce : ∀ u v, μ[fun ξ => -Z i ξ u v | F (i - 1)] =ᵐ[μ]
              -μ[fun ξ => Z i ξ u v | F (i - 1)] := fun u v =>
            condExp_neg (fun ξ => Z i ξ u v) (F (i - 1))
          have hall : ∀ᵐ ω ∂μ, ∀ u v,
              μ[fun ξ => -Z i ξ u v | F (i - 1)] ω = -μ[fun ξ => Z i ξ u v | F (i - 1)] ω :=
            ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => hce u v
          filter_upwards [hall, hmean i hi1 hiN] with ω hω hm
          ext u v
          have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M u v) hm
          simp only [conditionalMatrix, Matrix.neg_apply, Matrix.zero_apply] at h0 ⊢
          rw [hω u v, h0, neg_zero])
        (fun i hi1 hiN => by
          simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hvariance i hi1 hiN)
        (fun i hi1 hiN => by
          filter_upwards [hincrement i hi1 hiN] with ω hω
          simpa [opNorm_eq_norm, norm_neg] using hω)
      have hZ_all : ∀ᵐ ω ∂μ, ∀ i, 1 ≤ i → i ≤ N → (Z i ω).IsSymm := by
        have : ∀ i ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i hi =>
          hZs i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
        filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr this] with ω hω i hi1 hiN
        exact hω i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩)
      have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
          opNorm (matrixProcess P W i ω) ≤ variance} → ω ∈ S_pos ∪ S_neg := by
        filter_upwards [hZ_all] with ω hω ⟨i, hiN, hτi, hvi⟩
        have hEsymm : (matrixProcess P Z i ω).IsSymm :=
          matrixProcess_symm P Z (fun r hr1 hri => hω r hr1 (le_trans hri hiN))
        have hmax := le_trans hτi (opNorm_le_max_lambdaMax hEsymm)
        rcases le_max_iff.mp hmax with hl | hr
        · exact Or.inl ⟨i, hiN, hl, hvi⟩
        · refine Or.inr ⟨i, hiN, ?_, hvi⟩
          rw [matrixProcess_neg]
          exact hr
      have hff_nonneg : 0 ≤ (d : ℝ) * (N + 1) * freedmanFactor R variance τ := by
        have : 0 ≤ freedmanFactor R variance τ := by
          unfold freedmanFactor
          split_ifs <;> positivity
        positivity
      calc μ {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
              opNorm (matrixProcess P W i ω) ≤ variance}
          ≤ μ (S_pos ∪ S_neg) := measure_mono_ae hsub
        _ ≤ μ S_pos + μ S_neg := measure_union_le S_pos S_neg
        _ ≤ ENNReal.ofReal (d * (N + 1) * freedmanFactor R variance τ) +
            ENNReal.ofReal (d * (N + 1) * freedmanFactor R variance τ) := add_le_add h_pos h_neg
        _ = ENNReal.ofReal ((d * (N + 1) * freedmanFactor R variance τ) +
            (d * (N + 1) * freedmanFactor R variance τ)) :=
            (ENNReal.ofReal_add hff_nonneg hff_nonneg).symm
        _ = ENNReal.ofReal (2 * d * (N + 1) * freedmanFactor R variance τ) := by
            congr 1; ring
