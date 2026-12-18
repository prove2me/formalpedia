-- Prove2me | solution 1 for LossyGBS.eq_S13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:58:49.771989+00:00
-- url     : https://prove2.me/submissions/9d5cabcd-098f-4fe7-ad67-1f9aa53f24be

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair

set_option autoImplicit false

open scoped Matrix
open LossyGBS


open scoped Matrix
open LossyGBS

namespace S13A

variable {M N : ℕ}

lemma isom_re' (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (j k : Fin N) :
    (∑ l, (V l j).re * (V l k).re) + (∑ l, (V l j).im * (V l k).im) =
      if j = k then 1 else 0 := by
  have h := congrArg Complex.re (congrFun (congrFun hV j) k)
  have hl : ((Vᴴ * V) j k).re =
      (∑ l, (V l j).re * (V l k).re) + (∑ l, (V l j).im * (V l k).im) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hr : ((1 : Matrix (Fin N) (Fin N) ℂ) j k).re = if j = k then 1 else 0 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [← hl, ← hr]; exact h

lemma isom_im' (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (j k : Fin N) :
    (∑ l, (V l j).re * (V l k).im) - (∑ l, (V l j).im * (V l k).re) = 0 := by
  have h := congrArg Complex.im (congrFun (congrFun hV j) k)
  have hl : ((Vᴴ * V) j k).im =
      (∑ l, (V l j).re * (V l k).im) - (∑ l, (V l j).im * (V l k).re) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hr : ((1 : Matrix (Fin N) (Fin N) ℂ) j k).im = 0 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [← hl, ← hr]; exact h

lemma OtO (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) :
    (realify V)ᵀ * realify V = 1 := by
  ext a b
  have hre := isom_re' V hV
  have him := isom_im' V hV
  rcases a with j | j <;> rcases b with k | k
  · simp [realify, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    exact hre j k
  · simp [realify, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    linarith [him j k]
  · simp [realify, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    linarith [him j k]
  · simp [realify, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [add_comm]; exact hre j k

lemma P_sq (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) :
    occProj V * occProj V = occProj V := by
  unfold occProj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (realify V)ᵀ, OtO V hV, Matrix.one_mul]

lemma P_transpose (V : Matrix (Fin M) (Fin N) ℂ) : (occProj V)ᵀ = occProj V := by
  unfold occProj; rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma modeProj_sum (M : ℕ) : ∑ i : Fin M, modeProj i = (1 : Cov M) := by
  ext a b
  simp only [modeProj, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hab
  · subst hab
    rcases a with y | y
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
  · simp

lemma modeProj_transpose (i : Fin M) : (modeProj i)ᵀ = modeProj i := by
  unfold modeProj; exact Matrix.diagonal_transpose _

lemma modeProj_sq (i : Fin M) : modeProj i * modeProj i = modeProj i := by
  unfold modeProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext a; split_ifs <;> simp

/-- `ℓ_i = Σ_k |V_ik|²`. -/
noncomputable def ell (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) : ℝ :=
  ∑ k, ((V i k).re ^ 2 + (V i k).im ^ 2)

lemma ell_nonneg (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) : 0 ≤ ell V i :=
  Finset.sum_nonneg fun k _ => by positivity

/-- The two-block diagonal matrix `diag(a I_N, b I_N)`. -/
noncomputable def D2 (N : ℕ) (a b : ℝ) : Cov N := Matrix.diagonal (Sum.elim (fun _ => a) (fun _ => b))

lemma trace_A_D2 (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) (a b : ℝ) :
    ((realify V)ᵀ * modeProj i * realify V * D2 N a b).trace = (a + b) * ell V i := by
  simp only [Matrix.trace, Matrix.diag, D2, Matrix.mul_diagonal]
  rw [Fintype.sum_sum_type]
  simp [realify, modeProj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, ell]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma trace_Pi_OEOt (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) (E : Cov N) :
    (modeProj i * (realify V * E * (realify V)ᵀ)).trace =
      ((realify V)ᵀ * modeProj i * realify V * E).trace := by
  rw [show modeProj i * (realify V * E * (realify V)ᵀ) =
      (modeProj i * realify V * E) * (realify V)ᵀ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma trace_Pi_P (V : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) :
    (modeProj i * occProj V).trace = 2 * ell V i := by
  have h1 : occProj V = realify V * D2 N 1 1 * (realify V)ᵀ := by
    unfold occProj D2
    rw [show (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) : Quad N → ℝ) = fun _ => 1 by
      funext x; cases x <;> rfl, Matrix.diagonal_one, Matrix.mul_one]
  rw [h1, trace_Pi_OEOt, trace_A_D2]; ring

end S13A


namespace S13B

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cont_spec (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

lemma hcfc_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun x => f x * g x) := by
  rw [← hA.cfc_eq, ← hA.cfc_eq, ← hA.cfc_eq, cfc_mul f g A (cont_spec A f) (cont_spec A g)]

lemma hcfc_id {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : hA.cfc (fun x => x) = A := by
  rw [← hA.cfc_eq]; exact cfc_id' ℝ A hA.isSelfAdjoint

lemma hcfc_const {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    hA.cfc (fun _ => c) = c • (1 : Matrix ι ι ℝ) := by
  rw [← hA.cfc_eq, cfc_const c A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

lemma hcfc_herm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [← hA.cfc_eq]; exact cfc_predicate f A

lemma hcfc_psd {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) : (hA.cfc f).PosSemidef := by
  rw [← hA.cfc_eq, ← Matrix.nonneg_iff_posSemidef]; exact cfc_nonneg hf

lemma hcfc_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x - g x) = hA.cfc f - hA.cfc g := by
  rw [← hA.cfc_eq, ← hA.cfc_eq, ← hA.cfc_eq, cfc_sub f g A (cont_spec A f) (cont_spec A g)]

lemma hcfc_congr {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ)
    (h : ∀ x ∈ spectrum ℝ A, f x = g x) : hA.cfc f = hA.cfc g := by
  rw [← hA.cfc_eq, ← hA.cfc_eq]; exact cfc_congr h

lemma herm_transpose {R : Matrix ι ι ℝ} (hR : R.IsHermitian) : Rᵀ = R := by
  have := hR.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma herm_of_transpose {R : Matrix ι ι ℝ} (hR : Rᵀ = R) : R.IsHermitian := by
  unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hR

lemma symm_dot {R : Matrix ι ι ℝ} (hR : R.IsHermitian) (x y : ι → ℝ) :
    (R *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (R *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, herm_transpose hR]

lemma psd_qf {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have := hM.dotProduct_mulVec_nonneg x
  simpa using this

lemma pd_qf {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (M *ᵥ x) := by
  have := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx
  simpa using this

lemma psd_of_qf {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (h : ∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm_of_transpose hM) fun x => by
    simpa using h x

lemma spec_nonneg_of_psd {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∀ x ∈ spectrum ℝ M, 0 ≤ x := by
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hM.eigenvalues_nonneg j

lemma spec_pos_of_pd {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∀ x ∈ spectrum ℝ M, 0 < x := by
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hM.eigenvalues_pos j

lemma dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma eigvec_ne_zero {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (j : ι) :
    (⇑(hM.eigenvectorBasis j) : ι → ℝ) ≠ 0 := by
  intro h
  have hn := (hM.eigenvectorBasis).orthonormal.1 j
  have : hM.eigenvectorBasis j = 0 := by
    ext i; exact congrFun h i
  rw [this, norm_zero] at hn
  exact zero_ne_one hn

/-- Eigenvalues of a symmetric matrix are bounded by its quadratic-form bounds. -/
lemma spec_le_of_qf {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ)
    (h : ∀ x, x ⬝ᵥ (M *ᵥ x) ≤ c * (x ⬝ᵥ x)) : ∀ μ ∈ spectrum ℝ M, μ ≤ c := by
  intro μ hμ
  rw [hM.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨j, rfl⟩ := hμ
  set w : ι → ℝ := ⇑(hM.eigenvectorBasis j)
  have hw : M *ᵥ w = hM.eigenvalues j • w := hM.mulVec_eigenvectorBasis j
  have hww : 0 < w ⬝ᵥ w := by
    rcases (dot_self_nonneg w).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (dotProduct_self_eq_zero.mp h1.symm) (eigvec_ne_zero hM j)
  have := h w
  rw [hw, dotProduct_smul, smul_eq_mul] at this
  nlinarith

/-- Antitonicity of the inverse on positive definite matrices. -/
lemma inv_antitone (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (A - B).PosSemidef) : (B⁻¹ - A⁻¹).PosSemidef := by
  have hAh := hA.1
  have hpos := spec_pos_of_pd hA
  set R := hAh.cfc (fun x => (Real.sqrt x)⁻¹) with hRdef
  set R' := hAh.cfc Real.sqrt with hR'def
  have hRR' : R * R' = 1 := by
    rw [hRdef, hR'def, hcfc_mul]
    refine (hcfc_congr hAh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hAh 1).trans (one_smul _ _))
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hR'R : R' * R = 1 := by
    rw [hRdef, hR'def, hcfc_mul]
    refine (hcfc_congr hAh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hAh 1).trans (one_smul _ _))
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hR'R' : R' * R' = A := by
    rw [hR'def, hcfc_mul]
    refine (hcfc_congr hAh _ (fun x => x) fun x hx => ?_).trans (hcfc_id hAh)
    exact Real.mul_self_sqrt (hpos x hx).le
  have hRR : R * R = A⁻¹ := by
    have h1 : A * (R * R) = 1 := by
      rw [← hR'R', Matrix.mul_assoc, ← Matrix.mul_assoc R' R R, hR'R, Matrix.one_mul, hR'R]
    exact (Matrix.inv_eq_right_inv h1).symm
  have hRh : R.IsHermitian := hcfc_herm hAh _
  have hR'h : R'.IsHermitian := hcfc_herm hAh _
  have hRt := herm_transpose hRh
  have hR't := herm_transpose hR'h
  set C := R * B * R with hCdef
  have hCpd : C.PosDef := by
    have := hB.conjTranspose_mul_mul_same (B := R) (by
      intro x y hxy
      have : R' *ᵥ (R *ᵥ x) = R' *ᵥ (R *ᵥ y) := by rw [hxy]
      simpa [Matrix.mulVec_mulVec, hR'R] using this)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] at this
  have hCh := hCpd.1
  -- `1 - C ⪰ 0`
  have h1C : (1 - C).PosSemidef := by
    have := hAB.conjTranspose_mul_mul_same R
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hRt, Matrix.mul_sub, Matrix.sub_mul] at this
    have e : R * A * R = 1 := by
      rw [← hR'R', ← Matrix.mul_assoc, hRR', Matrix.one_mul, hR'R]
    rwa [e] at this
  have hspec1 : ∀ μ ∈ spectrum ℝ C, μ ≤ 1 := by
    refine spec_le_of_qf hCh 1 fun x => ?_
    have := psd_qf h1C x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at this
    linarith
  have hspec0 := spec_pos_of_pd hCpd
  -- `C⁻¹ - 1 ⪰ 0`
  have hCinv : C⁻¹ = hCh.cfc (fun x => x⁻¹) := by
    have h1 : C * hCh.cfc (fun x => x⁻¹) = 1 := by
      have h2 := hcfc_mul hCh (fun x => x) (fun x => x⁻¹)
      rw [hcfc_id hCh] at h2
      rw [h2]
      refine (hcfc_congr hCh _ (fun _ => 1) fun x hx => ?_).trans
        ((hcfc_const hCh 1).trans (one_smul _ _))
      exact mul_inv_cancel₀ (hspec0 x hx).ne'
    exact Matrix.inv_eq_right_inv h1
  have hC1 : (C⁻¹ - 1).PosSemidef := by
    rw [hCinv]
    have e : hCh.cfc (fun x => x⁻¹) - 1 = hCh.cfc (fun x => x⁻¹ - 1) := by
      rw [hcfc_sub hCh (fun x => x⁻¹) (fun _ => 1), hcfc_const, one_smul]
    rw [e]
    refine hcfc_psd hCh _ fun x hx => ?_
    have h0 := hspec0 x hx
    have h1 := hspec1 x hx
    rw [sub_nonneg]
    exact one_le_inv₀ h0 |>.mpr h1
  -- `C⁻¹ = R' B⁻¹ R'`
  have hBunit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hCinv2 : C⁻¹ = R' * B⁻¹ * R' := by
    apply Matrix.inv_eq_right_inv
    rw [hCdef]
    calc R * B * R * (R' * B⁻¹ * R') = R * B * (R * R') * B⁻¹ * R' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hRR', Matrix.mul_one, Matrix.mul_assoc R B, Matrix.mul_nonsing_inv _ hBunit,
            Matrix.mul_one, hRR']
  rw [hCinv2] at hC1
  have := hC1.conjTranspose_mul_mul_same R
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hRt, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one] at this
  have e1 : R * (R' * B⁻¹ * R') * R = B⁻¹ := by
    rw [show R * (R' * B⁻¹ * R') * R = (R * R') * B⁻¹ * (R' * R) by simp only [Matrix.mul_assoc],
      hRR', hR'R, Matrix.one_mul, Matrix.mul_one]
  rwa [e1, hRR] at this

/-- A PSD matrix with trace at most `c` is below `c • 1`. -/
lemma psd_le_trace (M : Matrix ι ι ℝ) (hM : M.PosSemidef) (c : ℝ) (htr : M.trace ≤ c) :
    (c • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
  have hMh := hM.1
  have hsum : M.trace = ∑ j, hMh.eigenvalues j := by
    rw [hMh.trace_eq_sum_eigenvalues]; simp
  have hle : ∀ j, hMh.eigenvalues j ≤ c := by
    intro j
    have h0 : ∀ k, 0 ≤ hMh.eigenvalues k := fun k => hM.eigenvalues_nonneg k
    have := Finset.single_le_sum (f := fun k => hMh.eigenvalues k) (fun k _ => h0 k)
      (Finset.mem_univ j)
    linarith
  have e : c • (1 : Matrix ι ι ℝ) - M = hMh.cfc (fun x => c - x) := by
    rw [hcfc_sub hMh (fun _ => c) (fun x => x), hcfc_id, hcfc_const]
  rw [e]
  refine hcfc_psd hMh _ fun x hx => ?_
  rw [hMh.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  linarith [hle j]

/-- The trace of a product of PSD matrices is nonnegative. -/
lemma trace_mul_psd_nonneg (A B : Matrix ι ι ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have hBh := hB.1
  set S := hBh.cfc Real.sqrt
  have hSS : S * S = B := by
    rw [hcfc_mul]
    refine (hcfc_congr hBh _ (fun x => x) fun x hx => ?_).trans (hcfc_id hBh)
    exact Real.mul_self_sqrt (spec_nonneg_of_psd hB x hx)
  have hSt : Sᵀ = S := herm_transpose (hcfc_herm hBh _)
  have h := hA.conjTranspose_mul_mul_same S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSt] at h
  rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  -- trace of a PSD matrix is nonnegative
  rw [h.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.sum_nonneg fun j _ => h.eigenvalues_nonneg j

end S13B


namespace S13C

open S13A S13B

variable {M N : ℕ}

section
variable (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V)
include hV

lemma OEO_mul (E F : Cov N) :
    (realify V * E * (realify V)ᵀ) * (realify V * F * (realify V)ᵀ) =
      realify V * (E * F) * (realify V)ᵀ := by
  calc (realify V * E * (realify V)ᵀ) * (realify V * F * (realify V)ᵀ)
      = realify V * E * ((realify V)ᵀ * realify V) * F * (realify V)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [OtO V hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma OEO_mul_compl (E : Cov N) :
    (realify V * E * (realify V)ᵀ) * (1 - occProj V) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, occProj]
  rw [show realify V * E * (realify V)ᵀ * (realify V * (realify V)ᵀ) =
    realify V * E * ((realify V)ᵀ * realify V) * (realify V)ᵀ by simp only [Matrix.mul_assoc],
    OtO V hV, Matrix.mul_one, sub_self]

lemma compl_mul_OEO (E : Cov N) :
    (1 - occProj V) * (realify V * E * (realify V)ᵀ) = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, occProj]
  rw [show realify V * (realify V)ᵀ * (realify V * E * (realify V)ᵀ) =
    realify V * ((realify V)ᵀ * realify V) * E * (realify V)ᵀ by simp only [Matrix.mul_assoc],
    OtO V hV, Matrix.mul_one, sub_self]

lemma compl_sq : (1 - occProj V) * (1 - occProj V) = 1 - occProj V := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, P_sq V hV]; abel

lemma P_eq_OEO : occProj V = realify V * (1 : Cov N) * (realify V)ᵀ := by
  rw [occProj, Matrix.mul_one]

lemma inv_OEO_compl (E Einv : Cov N) (hE : E * Einv = 1) :
    (realify V * E * (realify V)ᵀ + (1 - occProj V))⁻¹ =
      realify V * Einv * (realify V)ᵀ + (1 - occProj V) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, OEO_mul V hV, hE, OEO_mul_compl V hV,
    compl_mul_OEO V hV, compl_sq V hV, ← P_eq_OEO V hV]
  abel

lemma one_add_OEO (c : ℝ) (D : Cov N) :
    (1 : Cov M) + c • (realify V * D * (realify V)ᵀ) =
      realify V * (1 + c • D) * (realify V)ᵀ + (1 - occProj V) := by
  rw [Matrix.mul_add, Matrix.add_mul, ← P_eq_OEO V hV, Matrix.mul_smul, Matrix.smul_mul]
  abel

lemma flow_OEO (τ : ℝ) (D Dinv : Cov N)
    (hD : (1 + (1 - Real.exp (-τ)) • D) * Dinv = 1) :
    flow τ (realify V * D * (realify V)ᵀ) =
      realify V * (Real.exp (-τ) • (D * Dinv)) * (realify V)ᵀ := by
  unfold flow
  rw [one_add_OEO V hV, inv_OEO_compl V hV _ _ hD, Matrix.mul_add, OEO_mul V hV,
    OEO_mul_compl V hV, add_zero, Matrix.mul_smul, Matrix.smul_mul]

lemma OEO_psd (E : Cov N) (hE : E.PosSemidef) : (realify V * E * (realify V)ᵀ).PosSemidef := by
  have := hE.mul_mul_conjTranspose_same (realify V)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

end

lemma D2_mul (a b a' b' : ℝ) : D2 N a b * D2 N a' b' = D2 N (a * a') (b * b') := by
  unfold D2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext x; cases x <;> rfl

lemma D2_add (a b a' b' : ℝ) : D2 N a b + D2 N a' b' = D2 N (a + a') (b + b') := by
  unfold D2; rw [Matrix.diagonal_add]; congr 1; funext x; cases x <;> rfl

lemma D2_smul (c a b : ℝ) : c • D2 N a b = D2 N (c * a) (c * b) := by
  unfold D2; rw [← Matrix.diagonal_smul]; congr 1; funext x; cases x <;> rfl

lemma D2_one : D2 N 1 1 = 1 := by
  unfold D2; rw [← Matrix.diagonal_one]; congr 1; funext x; cases x <;> rfl

lemma D2_sub (a b a' b' : ℝ) : D2 N a b - D2 N a' b' = D2 N (a - a') (b - b') := by
  unfold D2; rw [Matrix.diagonal_sub]; congr 1; funext x; cases x <;> rfl

lemma one_add_D2 (c a b : ℝ) : (1 : Cov N) + c • D2 N a b = D2 N (1 + c * a) (1 + c * b) := by
  rw [← D2_one, D2_smul, D2_add]

lemma D2_inv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : D2 N a b * D2 N a⁻¹ b⁻¹ = 1 := by
  rw [D2_mul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, D2_one]

lemma D2_psd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (D2 N a b).PosSemidef := by
  unfold D2
  apply Matrix.PosSemidef.diagonal
  intro x; cases x
  · exact ha
  · exact hb

lemma D2_transpose (a b : ℝ) : (D2 N a b)ᵀ = D2 N a b := by
  unfold D2; exact Matrix.diagonal_transpose _

/-- The scalar no-click flow. -/
noncomputable def Fsc (t x : ℝ) : ℝ := Real.exp (-t) * x / (1 + (1 - Real.exp (-t)) * x)

lemma Fsc_zero (x : ℝ) : Fsc 0 x = x := by simp [Fsc]

lemma Fsc_comp (t τ x : ℝ) (h1 : 1 + (1 - Real.exp (-t)) * x ≠ 0)
    (h2 : 1 + (1 - Real.exp (-(t + τ))) * x ≠ 0) :
    Fsc τ (Fsc t x) = Fsc (t + τ) x := by
  unfold Fsc
  have e : Real.exp (-(t + τ)) = Real.exp (-t) * Real.exp (-τ) := by
    rw [← Real.exp_add]; ring_nf
  rw [e] at h2 ⊢
  set a := Real.exp (-t)
  set b := Real.exp (-τ)
  have h3 : 1 + (1 - b) * (a * x / (1 + (1 - a) * x)) =
      (1 + (1 - a * b) * x) / (1 + (1 - a) * x) := by
    rw [eq_div_iff h1, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
  rw [h3, mul_div_assoc', div_div_div_cancel_right₀ h1]
  ring

lemma flow_D2 (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (τ a b : ℝ)
    (ha : 1 + (1 - Real.exp (-τ)) * a ≠ 0) (hb : 1 + (1 - Real.exp (-τ)) * b ≠ 0) :
    flow τ (realify V * D2 N a b * (realify V)ᵀ) =
      realify V * D2 N (Fsc τ a) (Fsc τ b) * (realify V)ᵀ := by
  rw [flow_OEO V hV τ (D2 N a b) (D2 N (1 + (1 - Real.exp (-τ)) * a)⁻¹
    (1 + (1 - Real.exp (-τ)) * b)⁻¹) (by rw [one_add_D2]; exact D2_inv _ _ ha hb)]
  rw [D2_mul, D2_smul]
  unfold Fsc
  congr 3 <;> field_simp

end S13C


namespace S13D

open S13A S13B S13C

lemma n0_pos (r : ℝ) (hr : 0 < r) : 0 < n0 r := by
  unfold n0; have := Real.sinh_pos_iff.mpr hr; positivity

lemma pr_dr (r : ℝ) : pr r * dr r = n0 r := by
  unfold pr dr n0 m0
  have := Real.cosh_sq_sub_sinh_sq r
  nlinarith [this]

lemma dr_eq (r : ℝ) : dr r = (1 - Real.exp (-r) ^ 2) / 2 := by
  unfold dr m0 n0
  have h1 : Real.sinh r * Real.cosh r - Real.sinh r ^ 2 =
      Real.sinh r * (Real.cosh r - Real.sinh r) := by ring
  rw [h1, Real.cosh_sub_sinh, Real.sinh_eq]
  have : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [this]

lemma dr_pos (r : ℝ) (hr : 0 < r) : 0 < dr r := by
  rw [dr_eq]
  have h1 : Real.exp (-r) < 1 := by
    have := Real.exp_lt_exp.mpr (show -r < 0 by linarith); rwa [Real.exp_zero] at this
  have h0 : 0 < Real.exp (-r) := Real.exp_pos _
  nlinarith

lemma dr_lt_half (r : ℝ) : dr r < 1 / 2 := by
  rw [dr_eq]; have := Real.exp_pos (-r); nlinarith

lemma pr_pos (r : ℝ) (hr : 0 < r) : 0 < pr r := by
  have h := pr_dr r
  have := n0_pos r hr
  have := dr_pos r hr
  by_contra hc; push Not at hc
  nlinarith

lemma inv_dr_sub_inv_pr (r : ℝ) (hr : 0 < r) : 1 / dr r - 1 / pr r = 2 := by
  have hp := pr_pos r hr
  have hd := dr_pos r hr
  have h1 := pr_dr r
  have h2 : pr r - dr r = 2 * n0 r := by unfold pr dr; ring
  rw [div_sub_div _ _ hd.ne' hp.ne', mul_comm (dr r) (pr r), h1]
  rw [show 1 * pr r - dr r * 1 = pr r - dr r by ring, h2]
  field_simp [(n0_pos r hr).ne']

/-- The scalar facts about the diagonal base trajectory. -/
lemma key_scalar (r η t : ℝ) (hr : 0 < r) (hη0 : 0 < η) (hη1 : η < 1) (ht : 0 ≤ t) :
    0 < Fsc t (η * pr r) ∧ 0 < -Fsc t (-(η * dr r)) ∧
    -Fsc t (-(η * dr r)) < 1 ∧
    2 * (-Fsc t (-(η * dr r))) < shiftB η * Real.exp (-t) ∧
    2 * Fsc t (η * pr r) * (-Fsc t (-(η * dr r))) ≤
      shiftB η * Real.exp (-t) * (Fsc t (η * pr r) - (-Fsc t (-(η * dr r)))) ∧
    0 < 1 + (1 - Real.exp (-t)) * (η * pr r) ∧ 0 < 1 + (1 - Real.exp (-t)) * (-(η * dr r)) := by
  have hp := pr_pos r hr
  have hd := dr_pos r hr
  have hd2 := dr_lt_half r
  have hid := inv_dr_sub_inv_pr r hr
  set v := Real.exp (-t) with hv
  have hv0 : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hA : 0 < 1 + (1 - v) * (η * pr r) := by
    have : 0 ≤ (1 - v) * (η * pr r) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hB : 0 < 1 + (1 - v) * (-(η * dr r)) := by
    have : (1 - v) * (η * dr r) ≤ 1 * (1 / 2) := by
      apply mul_le_mul (by linarith) _ (by positivity) zero_le_one
      nlinarith
    nlinarith
  set β₁ := Fsc t (η * pr r) with hβ₁
  set β₂ := -Fsc t (-(η * dr r)) with hβ₂
  have eβ₁ : β₁ = v * (η * pr r) / (1 + (1 - v) * (η * pr r)) := rfl
  have eβ₂ : β₂ = v * (η * dr r) / (1 + (1 - v) * (-(η * dr r))) := by
    rw [hβ₂, Fsc]; ring
  have hb1 : 0 < β₁ := by rw [eβ₁]; positivity
  have hb2 : 0 < β₂ := by rw [eβ₂]; positivity
  have hb21 : β₂ < 1 := by
    rw [eβ₂, div_lt_one hB]
    have : v * (η * dr r) ≤ 1 * (η * dr r) := mul_le_mul_of_nonneg_right hv1 (by positivity)
    nlinarith
  -- reciprocal identities
  have r1 : 1 / β₁ = 1 / (v * η) * (1 / pr r) + (1 - v) / v := by
    rw [eβ₁]; field_simp
  have r2 : 1 / β₂ = 1 / (v * η) * (1 / dr r) - (1 - v) / v := by
    rw [eβ₂]; field_simp; ring
  set s := shiftB η * v with hs
  have hs0 : 0 < s := by rw [hs, shiftB]; exact mul_pos (div_pos hη0 (by linarith)) hv0
  have r3 : 2 / s = 2 / (v * η) - 2 / v := by
    rw [hs, shiftB]; field_simp [(show (1 : ℝ) - η ≠ 0 by linarith)]
  have hkey : 1 / β₂ - 1 / β₁ = 2 / s + 2 := by
    rw [r1, r2, r3]
    have : 1 / (v * η) * (1 / dr r) - 1 / (v * η) * (1 / pr r) = 2 / (v * η) := by
      rw [← mul_sub, hid]; ring
    field_simp at this ⊢
    nlinarith [this]
  have hmain : 2 / s ≤ 1 / β₂ - 1 / β₁ := by linarith
  refine ⟨hb1, hb2, hb21, ?_, ?_, hA, hB⟩
  · have : 2 / s < 1 / β₂ := by
      have : 0 < 1 / β₁ := by positivity
      linarith
    rw [div_lt_div_iff₀ hs0 hb2] at this
    linarith
  · rw [div_sub_div _ _ hb2.ne' hb1.ne', div_le_div_iff₀ hs0 (by positivity)] at hmain
    nlinarith

end S13D


namespace S13E

open S13A S13B S13C S13D

variable {M N : ℕ}

/-- The base trajectory `F_t(K₀)`. -/
noncomputable def Kb (r η : ℝ) (V : Matrix (Fin M) (Fin N) ℂ) (t : ℝ) : Cov M :=
  realify V * D2 N (Fsc t (η * pr r)) (Fsc t (-(η * dr r))) * (realify V)ᵀ

lemma initialCov_eq (r η : ℝ) (V : Matrix (Fin M) (Fin N) ℂ) :
    initialCov r η V = Kb r η V 0 := by
  unfold initialCov Kb
  rw [Fsc_zero, Fsc_zero, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  unfold squeezeDiag D2
  rw [← Matrix.diagonal_smul]
  congr 1; funext x; cases x <;> simp

lemma OEO_transpose (V : Matrix (Fin M) (Fin N) ℂ) (E : Cov N) (hE : Eᵀ = E) :
    (realify V * E * (realify V)ᵀ)ᵀ = realify V * E * (realify V)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hE,
    Matrix.mul_assoc]

lemma pd_OEO_compl (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V) (e1 e2 : ℝ)
    (h1 : 0 < e1) (h2 : 0 < e2) :
    (realify V * D2 N e1 e2 * (realify V)ᵀ + (1 - occProj V)).PosDef := by
  set G := realify V * D2 N (Real.sqrt e1) (Real.sqrt e2) * (realify V)ᵀ + (1 - occProj V)
  set Gi := realify V * D2 N (Real.sqrt e1)⁻¹ (Real.sqrt e2)⁻¹ * (realify V)ᵀ + (1 - occProj V)
  have hs1 : 0 < Real.sqrt e1 := Real.sqrt_pos.mpr h1
  have hs2 : 0 < Real.sqrt e2 := Real.sqrt_pos.mpr h2
  have hGG : G * G = realify V * D2 N e1 e2 * (realify V)ᵀ + (1 - occProj V) := by
    simp only [G]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, OEO_mul V hV, OEO_mul_compl V hV,
      compl_mul_OEO V hV, compl_sq V hV, D2_mul, Real.mul_self_sqrt h1.le,
      Real.mul_self_sqrt h2.le]
    abel
  have hGiG : Gi * G = 1 := by
    simp only [G, Gi]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, OEO_mul V hV, OEO_mul_compl V hV,
      compl_mul_OEO V hV, compl_sq V hV, D2_mul, inv_mul_cancel₀ hs1.ne', inv_mul_cancel₀ hs2.ne',
      D2_one, ← P_eq_OEO V hV]
    abel
  have hGt : Gᵀ = G := by
    simp only [G]
    rw [Matrix.transpose_add, OEO_transpose V _ (D2_transpose _ _), Matrix.transpose_sub,
      Matrix.transpose_one, P_transpose]
  have hsym : (realify V * D2 N e1 e2 * (realify V)ᵀ + (1 - occProj V))ᵀ =
      realify V * D2 N e1 e2 * (realify V)ᵀ + (1 - occProj V) := by
    rw [Matrix.transpose_add, OEO_transpose V _ (D2_transpose _ _), Matrix.transpose_sub,
      Matrix.transpose_one, P_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (herm_of_transpose hsym) fun x hx => ?_
  simp only [star_trivial]
  rw [← hGG, ← Matrix.mulVec_mulVec, ← symm_dot (herm_of_transpose hGt)]
  have hGx : G *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have : Gi *ᵥ (G *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hGiG, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this
    exact this.symm
  rcases (dot_self_nonneg (G *ᵥ x)).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hGx

lemma flow_formula (X : Cov M) (c : ℝ) (hc : c ≠ 0) (hu : IsUnit (1 + c • X).det) :
    X * (1 + c • X)⁻¹ = c⁻¹ • (1 - (1 + c • X)⁻¹) := by
  have h := Matrix.mul_nonsing_inv (1 + c • X) hu
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h
  have : c • (X * (1 + c • X)⁻¹) = 1 - (1 + c • X)⁻¹ := by
    rw [eq_sub_iff_add_eq, add_comm]; exact h
  rw [← this, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma inv_comm_of_comm (A P : Cov M) (hAP : A * P = P * A) (hu : IsUnit A.det) :
    A⁻¹ * P = P * A⁻¹ := by
  calc A⁻¹ * P = A⁻¹ * P * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = A⁻¹ * (A * P) * A⁻¹ := by rw [hAP]; simp only [Matrix.mul_assoc]
    _ = P * A⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

lemma modeProj_psd (i : Fin M) : (modeProj i).PosSemidef := by
  unfold modeProj
  apply Matrix.PosSemidef.diagonal
  intro a; simp only [Pi.zero_apply]; split_ifs <;> norm_num

lemma jump_psd (K : Cov M) (hK : Kᵀ = K) (i : Fin M) (hr : 0 ≤ rate K i) :
    (jump K i).PosSemidef := by
  unfold jump
  have h := (modeProj_psd i).conjTranspose_mul_mul_same K
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hK] at h
  exact h.smul (inv_nonneg.mpr hr)

end S13E


namespace S13F

open S13A S13B S13C S13D S13E

variable {M N : ℕ}

lemma invariant (r : ℝ) (hr : 0 < r) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (K : Cov M) (t : ℝ)
    (hK : Reachable (initialCov r η V) K t) :
    0 ≤ t ∧ Kᵀ = K ∧ occProj V * K = K ∧ K * occProj V = K ∧
      (K - Kb r η V t).PosSemidef := by
  induction hK with
  | init =>
    rw [initialCov_eq]
    refine ⟨le_rfl, OEO_transpose V _ (D2_transpose _ _), ?_, ?_, ?_⟩
    · unfold Kb; rw [P_eq_OEO V hV, OEO_mul V hV, Matrix.one_mul]
    · unfold Kb; rw [P_eq_OEO V hV, OEO_mul V hV, Matrix.mul_one]
    · rw [sub_self]; exact Matrix.PosSemidef.zero
  | @flow K t τ hK hτ ih =>
    obtain ⟨ht, hKt, hPK, hKP, hKb⟩ := ih
    rcases hτ.eq_or_lt with h0 | hτpos
    · subst h0
      have hf : LossyGBS.flow 0 K = K := by simp [LossyGBS.flow]
      rw [hf, add_zero]
      exact ⟨ht, hKt, hPK, hKP, hKb⟩
    set c := 1 - Real.exp (-τ) with hc
    have hc0 : 0 < c := by
      rw [hc, sub_pos]
      have := Real.exp_lt_exp.mpr (show -τ < 0 by linarith); rwa [Real.exp_zero] at this
    have hc1 : c < 1 := by rw [hc]; have := Real.exp_pos (-τ); linarith
    obtain ⟨hb1, hb2, hb21, -, -, hA, hB⟩ := key_scalar r η t hr hη0 hη1 ht
    obtain ⟨-, -, -, -, -, hA', hB'⟩ := key_scalar r η (t + τ) hr hη0 hη1 (by linarith)
    set β₁ := Fsc t (η * pr r) with hβ₁
    set β₂ := -Fsc t (-(η * dr r)) with hβ₂
    have hKbt : Kb r η V t = realify V * D2 N β₁ (-β₂) * (realify V)ᵀ := by
      unfold Kb; rw [hβ₂, neg_neg]
    -- `1 + c Kb` is positive definite
    have hpdb : ((1 : Cov M) + c • Kb r η V t).PosDef := by
      rw [hKbt, one_add_OEO V hV, one_add_D2]
      refine pd_OEO_compl V hV _ _ (by nlinarith) ?_
      have : c * β₂ < 1 := by nlinarith
      linarith
    have hpdK : ((1 : Cov M) + c • K).PosDef := by
      have e : (1 : Cov M) + c • K = (1 + c • Kb r η V t) + c • (K - Kb r η V t) := by
        rw [smul_sub]; abel
      rw [e]
      exact hpdb.add_posSemidef (hKb.smul hc0.le)
    have huK : IsUnit ((1 : Cov M) + c • K).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpdK.isUnit
    have hub : IsUnit ((1 : Cov M) + c • Kb r η V t).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpdb.isUnit
    -- the base trajectory is mapped to itself
    have hflowb : LossyGBS.flow τ (Kb r η V t) = Kb r η V (t + τ) := by
      rw [hKbt, flow_D2 V hV τ β₁ (-β₂) (by nlinarith) (by
        have : c * β₂ < 1 := by nlinarith
        intro h; nlinarith)]
      unfold Kb
      rw [hβ₁, hβ₂, neg_neg, Fsc_comp t τ _ hA.ne' hA'.ne', Fsc_comp t τ _ hB.ne' hB'.ne']
    have hfK : LossyGBS.flow τ K = (Real.exp (-τ) * c⁻¹) • (1 - (1 + c • K)⁻¹) := by
      unfold LossyGBS.flow
      rw [← hc, flow_formula K c hc0.ne' huK, smul_smul]
    have hfb : LossyGBS.flow τ (Kb r η V t) =
        (Real.exp (-τ) * c⁻¹) • (1 - (1 + c • Kb r η V t)⁻¹) := by
      unfold LossyGBS.flow
      rw [← hc, flow_formula _ c hc0.ne' hub, smul_smul]
    refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
    · -- symmetry
      rw [hfK, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_smul, hKt]
    · unfold LossyGBS.flow
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hPK]
    · unfold LossyGBS.flow
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← hc]
      have hcomm : (1 + c • K) * occProj V = occProj V * (1 + c • K) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hKP, hPK]
      rw [inv_comm_of_comm _ _ hcomm huK, ← Matrix.mul_assoc, hKP]
    · rw [← hflowb, hfK, hfb, ← smul_sub]
      have hinv := inv_antitone ((1 : Cov M) + c • K) (1 + c • Kb r η V t) hpdK hpdb (by
        have e : (1 + c • K) - (1 + c • Kb r η V t) = c • (K - Kb r η V t) := by
          rw [smul_sub]; abel
        rw [e]; exact hKb.smul hc0.le)
      have e2 : (1 - (1 + c • K)⁻¹) - (1 - (1 + c • Kb r η V t)⁻¹) =
          (1 + c • Kb r η V t)⁻¹ - (1 + c • K)⁻¹ := by abel
      rw [e2]
      exact hinv.smul (by positivity)
  | @click K t i hK hrate ih =>
    obtain ⟨ht, hKt, hPK, hKP, hKb⟩ := ih
    have hj := jump_psd K hKt i hrate.le
    refine ⟨ht, ?_, ?_, ?_, ?_⟩
    · unfold reset jump
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        hKt, modeProj_transpose, Matrix.mul_assoc]
    · unfold reset jump
      rw [Matrix.mul_add, Matrix.mul_smul, hPK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPK]
    · unfold reset jump
      rw [Matrix.add_mul, Matrix.smul_mul, hKP, Matrix.mul_assoc, hKP]
    · unfold reset
      rw [add_sub_right_comm]
      exact hKb.add hj

end S13F


namespace S13G

open S13A S13B S13C S13D S13E

variable {M N : ℕ}

/-- Square roots of a positive definite matrix. -/
lemma sqrt_pd (A : Cov M) (hA : A.PosDef) : ∃ R R' : Cov M, Rᵀ = R ∧ R'ᵀ = R' ∧
    R * R' = 1 ∧ R' * R = 1 ∧ R' * R' = A ∧ R * R = A⁻¹ := by
  have hAh := hA.1
  have hpos := spec_pos_of_pd hA
  refine ⟨hAh.cfc (fun x => (Real.sqrt x)⁻¹), hAh.cfc Real.sqrt,
    herm_transpose (hcfc_herm hAh _), herm_transpose (hcfc_herm hAh _), ?_, ?_, ?_, ?_⟩
  · rw [hcfc_mul]
    refine (hcfc_congr hAh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hAh 1).trans (one_smul _ _))
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos x hx)).ne'
  · rw [hcfc_mul]
    refine (hcfc_congr hAh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hAh 1).trans (one_smul _ _))
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos x hx)).ne'
  · rw [hcfc_mul]
    refine (hcfc_congr hAh _ (fun x => x) fun x hx => ?_).trans (hcfc_id hAh)
    exact Real.mul_self_sqrt (hpos x hx).le
  · apply (Matrix.inv_eq_right_inv _).symm
    have h1 : hAh.cfc (fun x => (Real.sqrt x)⁻¹) * hAh.cfc (fun x => (Real.sqrt x)⁻¹) =
        hAh.cfc (fun x => x⁻¹) := by
      rw [hcfc_mul]
      refine hcfc_congr hAh _ _ fun x hx => ?_
      rw [← mul_inv, Real.mul_self_sqrt (hpos x hx).le]
    rw [h1]
    have h2 := hcfc_mul hAh (fun x => x) (fun x => x⁻¹)
    rw [hcfc_id hAh] at h2
    rw [h2]
    refine (hcfc_congr hAh _ (fun _ => 1) fun x hx => ?_).trans
      ((hcfc_const hAh 1).trans (one_smul _ _))
    exact mul_inv_cancel₀ (hpos x hx).ne'

/-- `Tr(Wᵀ Z W) = 0` with `Z ≻ 0` forces `W = 0`. -/
lemma trace_sandwich_zero (Z W : Cov M) (hZ : Z.PosDef) (h : (Wᵀ * Z * W).trace ≤ 0) :
    W = 0 := by
  have hterm : ∀ j, 0 ≤ (Wᵀ * Z * W) j j := by
    intro j
    have : (Wᵀ * Z * W) j j = (fun k => W k j) ⬝ᵥ (Z *ᵥ fun k => W k j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this]; exact psd_qf hZ.posSemidef _
  have hzero : ∀ j, (Wᵀ * Z * W) j j = 0 := by
    intro j
    have hs : (Wᵀ * Z * W).trace = ∑ k, (Wᵀ * Z * W) k k := rfl
    have := Finset.single_le_sum (f := fun k => (Wᵀ * Z * W) k k) (fun k _ => hterm k)
      (Finset.mem_univ j)
    linarith [hterm j]
  ext a j
  by_contra hne
  have hcol : (fun k => W k j) ≠ 0 := fun h0 => hne (by simpa using congrFun h0 a)
  have hpos := pd_qf hZ _ hcol
  have : (Wᵀ * Z * W) j j = (fun k => W k j) ⬝ᵥ (Z *ᵥ fun k => W k j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [← this, hzero j] at hpos
  exact lt_irrefl _ hpos

end S13G


namespace S13H

open S13A S13B S13C S13D S13E S13F S13G

variable {M N : ℕ}

lemma OEO_add (V : Matrix (Fin M) (Fin N) ℂ) (E F : Cov N) :
    realify V * E * (realify V)ᵀ + realify V * F * (realify V)ᵀ =
      realify V * (E + F) * (realify V)ᵀ := by
  rw [Matrix.mul_add, Matrix.add_mul]

lemma main_state (r : ℝ) (hr : 0 < r) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (K : Cov M) (t : ℝ)
    (ht : 0 ≤ t) (hKt : Kᵀ = K) (hPK : occProj V * K = K) (hKP : K * occProj V = K)
    (hKb : (K - Kb r η V t).PosSemidef) :
    (K + (shiftB η * Real.exp (-t)) • occProj V + (1 - occProj V)).PosDef ∧
    (K + (shiftB η * Real.exp (-t)) • occProj V).PosSemidef ∧
    ∀ i, (modeProj i * K * (K + (shiftB η * Real.exp (-t)) • occProj V +
      (1 - occProj V))⁻¹ * K).trace ≤ 2 * rate K i := by
  set s := shiftB η * Real.exp (-t) with hs
  set P := occProj V with hP
  set Yh := K + s • P + (1 - P) with hYh
  obtain ⟨hb1, hb2, hb21, hs2, hkey, hA, hB⟩ := key_scalar r η t hr hη0 hη1 ht
  set β₁ := Fsc t (η * pr r) with hβ₁
  set β₂ := -Fsc t (-(η * dr r)) with hβ₂
  have hs0 : 0 < s := by linarith
  have hKbt : Kb r η V t = realify V * D2 N β₁ (-β₂) * (realify V)ᵀ := by
    unfold Kb; rw [hβ₂, neg_neg]
  have hsP : s • P = realify V * D2 N s s * (realify V)ᵀ := by
    rw [hP, P_eq_OEO V hV, ← Matrix.smul_mul, ← Matrix.mul_smul, ← D2_one, D2_smul, mul_one]
  have hYb : Kb r η V t + s • P = realify V * D2 N (β₁ + s) (-β₂ + s) * (realify V)ᵀ := by
    rw [hKbt, hsP, OEO_add, D2_add]
  have hYbpsd : (Kb r η V t + s • P).PosSemidef := by
    rw [hYb]; exact OEO_psd V hV _ (D2_psd _ _ (by linarith) (by linarith))
  have hYpsd : (K + s • P).PosSemidef := by
    have e : K + s • P = (K - Kb r η V t) + (Kb r η V t + s • P) := by abel
    rw [e]; exact hKb.add hYbpsd
  set Ybh := Kb r η V t + s • P + (1 - P) with hYbh
  have hYbhpd : Ybh.PosDef := by
    rw [hYbh, hYb]; exact pd_OEO_compl V hV _ _ (by linarith) (by linarith)
  have hYhpd : Yh.PosDef := by
    have e : Yh = Ybh + (K - Kb r η V t) := by rw [hYh, hYbh]; abel
    rw [e]; exact hYbhpd.add_posSemidef hKb
  refine ⟨hYhpd, hYpsd, fun i => ?_⟩
  -- algebra of `Yh`
  have hPP : P * P = P := P_sq V hV
  have hu : IsUnit Yh.det := (Matrix.isUnit_iff_isUnit_det _).mp hYhpd.isUnit
  have hYP : Yh * P = P * Yh := by
    rw [hYh, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, hKP, hPK, hPP, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hPP]
  have hinvP : Yh⁻¹ * P = P * Yh⁻¹ := inv_comm_of_comm _ _ hYP hu
  have hYQ : Yh * (1 - P) = 1 - P := by
    rw [hYh, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_one, hKP, hPP, sub_self, sub_self, smul_zero, zero_add,
      zero_add, compl_sq V hV]
  have hinvQ : Yh⁻¹ * (1 - P) = 1 - P := by
    have : Yh⁻¹ * (Yh * (1 - P)) = Yh⁻¹ * (1 - P) := by rw [hYQ]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at this
    exact this.symm
  have hQinv : (1 - P) * Yh⁻¹ = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← hinvP, ← Matrix.mul_one Yh⁻¹, Matrix.mul_assoc,
      Matrix.one_mul, ← Matrix.mul_sub, hinvQ]
  have hKeq : K = Yh - s • P - (1 - P) := by rw [hYh]; abel
  have h1 : Yh⁻¹ * K = P - s • (Yh⁻¹ * P) := by
    conv_lhs => rw [hKeq]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hu, Matrix.mul_smul, hinvQ]
    abel
  have h2 : K * Yh⁻¹ = P - s • (P * Yh⁻¹) := by
    conv_lhs => rw [hKeq]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu, Matrix.smul_mul, hQinv]
    abel
  have hres : K * Yh⁻¹ * K = K - s • P + (s ^ 2) • (P * Yh⁻¹ * P) := by
    rw [h2, Matrix.sub_mul, hPK, Matrix.smul_mul, Matrix.mul_assoc, h1, Matrix.mul_sub,
      Matrix.mul_smul, hPP, ← Matrix.mul_assoc, smul_sub, smul_smul, sq]
    abel
  -- trace identity
  have htr : (modeProj i * K * Yh⁻¹ * K).trace =
      2 * rate K i - s * (2 * ell V i) + s ^ 2 * (modeProj i * (P * Yh⁻¹ * P)).trace := by
    rw [show modeProj i * K * Yh⁻¹ * K = modeProj i * (K * Yh⁻¹ * K) by
      simp only [Matrix.mul_assoc], hres, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      hP, trace_Pi_P, smul_eq_mul, smul_eq_mul]
    unfold rate; ring
  -- comparison with the base
  have hYbinv : Ybh⁻¹ = realify V * D2 N (β₁ + s)⁻¹ (-β₂ + s)⁻¹ * (realify V)ᵀ + (1 - P) := by
    rw [hYbh, hYb, hP]
    exact inv_OEO_compl V hV _ _ (D2_inv _ _ (by linarith) (by linarith))
  have hPYbP : P * Ybh⁻¹ * P = realify V * D2 N (β₁ + s)⁻¹ (-β₂ + s)⁻¹ * (realify V)ᵀ := by
    rw [hYbinv, Matrix.mul_add, Matrix.add_mul]
    have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    rw [hP1, Matrix.zero_mul, add_zero,
      show P = realify V * (1 : Cov N) * (realify V)ᵀ from P_eq_OEO V hV,
      OEO_mul V hV, OEO_mul V hV, Matrix.one_mul, Matrix.mul_one]
  have hanti := inv_antitone Yh Ybh hYhpd hYbhpd (by
    have e : Yh - Ybh = K - Kb r η V t := by rw [hYh, hYbh]; abel
    rw [e]; exact hKb)
  have hcmp : (modeProj i * (P * Yh⁻¹ * P)).trace ≤ (modeProj i * (P * Ybh⁻¹ * P)).trace := by
    have hPiP : (P * modeProj i * P).PosSemidef := by
      have := (modeProj_psd i).conjTranspose_mul_mul_same P
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hP, P_transpose] at this
    have := trace_mul_psd_nonneg _ _ hPiP hanti
    have key : ∀ X : Cov M, (P * modeProj i * P * X).trace = (modeProj i * (P * X * P)).trace := by
      intro X
      rw [show P * modeProj i * P * X = P * (modeProj i * P * X) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [key, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub] at this
    linarith
  have hbase : (modeProj i * (P * Ybh⁻¹ * P)).trace = ((β₁ + s)⁻¹ + (-β₂ + s)⁻¹) * ell V i := by
    rw [hPYbP, trace_Pi_OEOt, trace_A_D2]
  have hQ : -2 * s + s ^ 2 * ((β₁ + s)⁻¹ + (-β₂ + s)⁻¹) ≤ 0 := by
    have e : -2 * s + s ^ 2 * ((β₁ + s)⁻¹ + (-β₂ + s)⁻¹) =
        s * (2 * β₁ * β₂ - s * (β₁ - β₂)) / ((β₁ + s) * (-β₂ + s)) := by
      have h1 : β₁ + s ≠ 0 := by linarith
      have h2 : -β₂ + s ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    apply div_nonpos_of_nonpos_of_nonneg _ (by nlinarith)
    exact mul_nonpos_of_nonneg_of_nonpos hs0.le (by linarith)
  have hell := ell_nonneg V i
  rw [htr]
  have : s ^ 2 * (modeProj i * (P * Yh⁻¹ * P)).trace ≤
      s ^ 2 * (((β₁ + s)⁻¹ + (-β₂ + s)⁻¹) * ell V i) := by
    rw [← hbase]; exact mul_le_mul_of_nonneg_left hcmp (by positivity)
  nlinarith

end S13H


open S13A S13B S13C S13D S13E S13F S13G S13H in
/-- **Eq. (S13)** (relative jump bound; arXiv:2610.06526v1, SM p. 3, PDF 9; also Eq. (12), p. 3).
Let `r > 0`, `N ≤ M`, `V` an isometry, `0 < η < 1`, `b = η/(1 − η)`.  For every covariance
perturbation `K` reached by the sampler from `K₀` (finitely many no-click flow segments and resets)
at cumulative time `t`, with `Y = K + b e^{−t} P`: `Y ⪰ 0`, and for every output `i` with
`λ_i > 0`, `Tr(Y⁻¹∆_i) ≤ 2` (inverse on `ran P`) and `0 ⪯ ∆_i ⪯ 2Y`; moreover
`∑ᵢ λᵢ ∆ᵢ = K²`. -/
theorem solution (r : ℝ) (hr : 0 < r) (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ)
    (hV : IsIsometry V) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (K : Cov M) (t : ℝ)
    (hK : Reachable (initialCov r η V) K t) :
    let Y := shiftY V (shiftB η * Real.exp (-t)) K
    Y.PosSemidef ∧
    (∀ i : Fin M, 0 < rate K i →
      (restrictedInv (occProj V) Y * jump K i).trace ≤ 2 ∧
      (jump K i).PosSemidef ∧ ((2 : ℝ) • Y - jump K i).PosSemidef) ∧
    ∑ i, rate K i • jump K i = K * K := by
  intro Y
  obtain ⟨ht, hKt, hPK, hKP, hKb⟩ := invariant r hr V hV η hη0 hη1 K t hK
  obtain ⟨hYhpd, hYpsd, htr⟩ := main_state r hr V hV η hη0 hη1 K t ht hKt hPK hKP hKb
  set s := shiftB η * Real.exp (-t) with hs
  set P := occProj V with hP
  set Yh := K + s • P + (1 - P) with hYh
  have hYdef : Y = K + s • P := rfl
  have hYYh : Y + (1 - P) = Yh := rfl
  have hPP : P * P = P := P_sq V hV
  have hPt : Pᵀ = P := P_transpose V
  refine ⟨hYpsd, fun i hi => ?_, ?_⟩
  · have hjump := jump_psd K hKt i hi.le
    have hQJ : (1 - P) * jump K i = 0 := by
      unfold jump
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul,
        Matrix.one_mul, hPK, sub_self, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    have htrJ : (Yh⁻¹ * jump K i).trace =
        (rate K i)⁻¹ * (modeProj i * K * Yh⁻¹ * K).trace := by
      unfold jump
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [show Yh⁻¹ * (K * modeProj i * K) = (Yh⁻¹ * K) * (modeProj i * K) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hle : (Yh⁻¹ * jump K i).trace ≤ 2 := by
      rw [htrJ, inv_mul_le_iff₀ hi]
      linarith [htr i]
    refine ⟨?_, hjump, ?_⟩
    · unfold restrictedInv
      rw [hYYh, Matrix.sub_mul, Matrix.trace_sub, hQJ, Matrix.trace_zero, sub_zero]
      exact hle
    · obtain ⟨R, R', hRt, hR't, hRR', hR'R, hR'R', hRR⟩ := sqrt_pd Yh hYhpd
      set Δ := jump K i with hΔ
      have hMpsd : (R * Δ * R).PosSemidef := by
        have := hjump.conjTranspose_mul_mul_same R
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] at this
      have hMtr : (R * Δ * R).trace ≤ 2 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRR]; exact hle
      have h2M := psd_le_trace _ hMpsd 2 hMtr
      have h3 := h2M.conjTranspose_mul_mul_same R'
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hR't, Matrix.mul_sub,
        Matrix.sub_mul] at h3
      have e1 : R' * ((2 : ℝ) • (1 : Cov M)) * R' = (2 : ℝ) • Yh := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hR'R']
      have e2 : R' * (R * Δ * R) * R' = Δ := by
        rw [show R' * (R * Δ * R) * R' = (R' * R) * Δ * (R * R') by
          simp only [Matrix.mul_assoc], hR'R, hRR', Matrix.one_mul, Matrix.mul_one]
      rw [e1, e2] at h3
      have hPD : P * Δ = Δ := by
        rw [hΔ]; unfold jump
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPK]
      have hDP : Δ * P = Δ := by
        rw [hΔ]; unfold jump
        rw [Matrix.smul_mul, Matrix.mul_assoc, hKP]
      have hPYhP : P * Yh * P = Y := by
        rw [hYh, hYdef, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
          hPK, hKP, Matrix.mul_smul, Matrix.smul_mul, hPP, hPP, Matrix.mul_sub, Matrix.mul_one,
          hPP, sub_self, Matrix.zero_mul, add_zero]
      have e3 : (2 : ℝ) • Y - Δ = P * ((2 : ℝ) • Yh - Δ) * P := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hPYhP, hPD, hDP]
      rw [e3]
      have := h3.conjTranspose_mul_mul_same P
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hPt] at this
  · have hterm : ∀ i, rate K i • jump K i = K * modeProj i * K := by
      intro i
      by_cases h0 : rate K i = 0
      · rw [h0, zero_smul]
        have htr0 := htr i
        rw [h0, mul_zero] at htr0
        have hYinv : Yh⁻¹.PosDef := hYhpd.inv
        have heq : ((K * modeProj i)ᵀ * Yh⁻¹ * (K * modeProj i)).trace =
            (modeProj i * K * Yh⁻¹ * K).trace := by
          rw [Matrix.transpose_mul, hKt, modeProj_transpose]
          rw [show modeProj i * K * Yh⁻¹ * (K * modeProj i) =
            (modeProj i * K * Yh⁻¹ * K) * modeProj i by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            modeProj_sq]
        have hW := trace_sandwich_zero Yh⁻¹ (K * modeProj i) hYinv (by rw [heq]; exact htr0)
        rw [hW, Matrix.zero_mul]
      · unfold jump; rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp only [Matrix.mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul, modeProj_sum, Matrix.one_mul]
