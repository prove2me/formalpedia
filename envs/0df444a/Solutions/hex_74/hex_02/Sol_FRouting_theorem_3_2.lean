-- Prove2me | solution 1 for FRouting.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:57:56.754863+00:00
-- url     : https://prove2.me/submissions/5712f4b2-6a5c-42f0-bd2c-e14484760710

import Definitions.hex_b4.hex_b4.Def_PeresTerno_kraus_basics
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity

set_option autoImplicit false

open Matrix WildeQIT
open scoped ComplexOrder MatrixOrder

section FRoutingFidelityProof

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- The orthonormal completion argument follows OAI.GAD.exists_unitary_singular_decomposition.
/-- Singular-value decomposition in the same finite coordinate type, including
singular matrices. The zero singular directions are completed orthonormally. -/
private theorem matrixSVD (A : Matrix ι ι ℂ) :
    ∃ (U V : Matrix.unitaryGroup ι ℂ) (s : ι → ℝ),
      (∀ i, 0 ≤ s i) ∧ A = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (s i : ℂ)) * star V := by
  let hP := Matrix.posSemidef_conjTranspose_mul_self A
  let V := hP.isHermitian.eigenvectorUnitary
  let l := hP.isHermitian.eigenvalues
  let B := A * (V : Matrix ι ι ℂ)
  have hGram : Bᴴ * B = Matrix.diagonal (fun i ↦ (l i : ℂ)) := by
    simpa only [B, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.star_eq_conjTranspose, V, l, Unitary.conjStarAlgAut_star_apply,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hP.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  let w (i : ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun k ↦ B k i)
  have hw (i j : ι) : inner ℂ (w i) (w j) = (Matrix.diagonal (fun i ↦ (l i : ℂ))) i j := by
    rw [← hGram]
    simp [w, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, dotProduct, mul_comm]
  let s (i : ι) := Real.sqrt (l i)
  have hs (i : ι) : 0 ≤ s i := Real.sqrt_nonneg _
  have hsq (i : ι) : s i * s i = l i := Real.mul_self_sqrt (hP.eigenvalues_nonneg i)
  let v (i : ι) : EuclideanSpace ℂ ι := ((s i : ℂ)⁻¹) • w i
  have hv : Orthonormal ℂ (Set.domRestrict {i | s i ≠ 0} v) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [Set.domRestrict_apply, v, inner_smul_left, inner_smul_right, hw,
      map_inv₀, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, Matrix.diagonal_apply_eq]
      have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i.property
      have hsq' : (s i : ℂ) * (s i : ℂ) = (l i : ℂ) := by exact_mod_cast hsq i
      rw [← hsq']
      field_simp
    · have hij' : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
      simp [Matrix.diagonal_apply_ne _ hij', hij]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι)
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hU (i j : ι) : U i j = b j i := rfl
  have hcol (i : ι) : w i = (s i : ℂ) • b i := by
    by_cases hi : s i = 0
    · have hwi : inner ℂ (w i) (w i) = 0 := by
        rw [hw, Matrix.diagonal_apply_eq, ← hsq]
        simp [hi]
      rw [inner_self_eq_zero] at hwi
      simp [hi, hwi]
    · rw [hb i hi]
      simp only [v, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hi), one_smul]
  have hB : B = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (s i : ℂ)) := by
    ext k i
    have h := congrArg (fun x : EuclideanSpace ℂ ι ↦ x k) (hcol i)
    simpa [w, Matrix.mul_diagonal, hU, mul_comm] using h
  refine ⟨U, V, s, hs, ?_⟩
  rw [← hB]
  simp only [B, Matrix.mul_assoc, Unitary.coe_mul_star_self, Matrix.mul_one]

private theorem diagonal_re_le_one (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    (U i i).re ≤ 1 := by
  have hunit := congrArg (fun M : Matrix ι ι ℂ ↦ (M i i).re) (Unitary.coe_star_mul_self U)
  have hsum : ∑ k, Complex.normSq (U k i) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.one_re, Matrix.one_apply_eq]
      using hunit
  have hle : Complex.normSq (U i i) ≤ 1 := hsum ▸
    Finset.single_le_sum (f := fun k ↦ Complex.normSq (U k i))
      (fun k _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [← Complex.sq_norm] at hle
  exact (Complex.re_le_norm _).trans (by nlinarith [norm_nonneg (U i i)])

/-- The trace norm is the maximum of the real trace over right unitary multipliers. -/
private theorem traceNorm_max (M : Matrix ι ι ℂ) :
    (∃ W : Matrix.unitaryGroup ι ℂ, (trace (M * (W : Matrix ι ι ℂ))).re = traceNorm M) ∧
    ∀ W : Matrix.unitaryGroup ι ℂ, (trace (M * (W : Matrix ι ι ℂ))).re ≤ traceNorm M := by
  obtain ⟨U, V, s, hs, rfl⟩ := matrixSVD M
  let D : Matrix ι ι ℂ := diagonal (fun i ↦ (s i : ℂ))
  change (∃ W : Matrix.unitaryGroup ι ℂ,
      (trace (((U : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ)) * (W : Matrix ι ι ℂ))).re =
        traceNorm ((U : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ))) ∧ _
  let P : Matrix ι ι ℂ := (V : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ)
  have hD : D.PosSemidef := PosSemidef.diagonal (fun i ↦ Complex.zero_le_real.mpr (hs i))
  have hP : 0 ≤ P := (hD.mul_mul_conjTranspose_same (V : Matrix ι ι ℂ)).nonneg
  have hSq : P * P = ((U : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ))ᴴ *
      ((U : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ)) := by
    rw [← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star]
    have hDs : star D = D := hD.isHermitian
    rw [hDs]
    simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc (star (V : Matrix ι ι ℂ)),
      ← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)), Unitary.coe_star_mul_self, Matrix.one_mul]
  have htrace : traceNorm ((U : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ)) = ∑ i, s i := by
    rw [traceNorm, CFC.sqrt_unique hSq hP]
    simp only [P, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, D, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  have hrotate (W : Matrix.unitaryGroup ι ℂ) :
      trace (((U : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ)) * (W : Matrix ι ι ℂ)) =
        trace (D * ((star V * W * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) := by
    simpa only [Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc] using
      trace_mul_comm (↑U : Matrix ι ι ℂ) (D * (star (V : Matrix ι ι ℂ) * (W : Matrix ι ι ℂ)))
  constructor
  · refine ⟨V * star U, ?_⟩
    rw [hrotate, htrace]
    simp only [mul_assoc, Unitary.star_mul_self, mul_one, Submonoid.coe_one,
      D, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  · intro W
    change (trace (((U : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ)) * (W : Matrix ι ι ℂ))).re ≤
      traceNorm ((U : Matrix ι ι ℂ) * D * star (V : Matrix ι ι ℂ))
    rw [hrotate, htrace]
    simp only [trace, D, diag_apply, diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (diagonal_re_le_one (star V * W * U) i) (hs i)

open scoped InnerProductSpace

/-- Resolve the two unit vectors into components parallel and perpendicular to the middle one. -/
private theorem inner_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ⟪x, y⟫_ℝ * ⟪y, z⟫_ℝ - Real.sqrt (1 - ⟪x, y⟫_ℝ ^ 2) *
      Real.sqrt (1 - ⟪y, z⟫_ℝ ^ 2) ≤ ⟪x, z⟫_ℝ := by
  let a := ⟪x, y⟫_ℝ
  let b := ⟪y, z⟫_ℝ
  let p := x - a • y
  let q := z - b • y
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hx, mul_one]
  have hyy : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hy, mul_one]
  have hzz : ⟪z, z⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hz, mul_one]
  have hyx : ⟪y, x⟫_ℝ = a := real_inner_comm _ _
  have hzy : ⟪z, y⟫_ℝ = b := real_inner_comm _ _
  have hp_sq : ‖p‖ ^ 2 = 1 - a ^ 2 := by
    rw [pow_two, ← real_inner_self_eq_norm_mul_norm]
    simp only [p, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hxx, hyy, hyx, mul_one]
    change 1 - a * a - (a * a - a * a) = 1 - a ^ 2
    ring
  have hq_sq : ‖q‖ ^ 2 = 1 - b ^ 2 := by
    rw [pow_two, ← real_inner_self_eq_norm_mul_norm]
    simp only [q, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hzz, hyy, hzy, mul_one]
    change 1 - b * b - (b * b - b * b) = 1 - b ^ 2
    ring
  have hpair : ⟪p, q⟫_ℝ = ⟪x, z⟫_ℝ - a * b := by
    simp only [p, q, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hyy, mul_one]
    change ⟪x, z⟫_ℝ - a * b - (b * a - b * a) = ⟪x, z⟫_ℝ - a * b
    ring
  have hbound := neg_le_of_abs_le (abs_real_inner_le_norm p q)
  rw [hpair] at hbound
  change a * b - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) ≤ _
  rw [← hp_sq, ← hq_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  linarith

noncomputable local instance frobeniusReal : InnerProductSpace ℝ (EuclideanSpace ℂ (ι × ι)) :=
  InnerProductSpace.complexToReal

private def flatten (A : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p ↦ A p.2 p.1)

omit [DecidableEq ι] in
private theorem flatten_inner (A B : Matrix ι ι ℂ) :
    ⟪flatten A, flatten B⟫_ℝ = (trace (Aᴴ * B)).re := by
  change (inner ℂ (flatten A) (flatten B)).re = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Fintype.sum_prod_type, flatten, WithLp.ofLp_toLp, Pi.star_apply, mul_comm]

private noncomputable def purify (ρ : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ (ι × ι) := flatten (CFC.sqrt ρ * (U : Matrix ι ι ℂ))

private theorem sqrt_conjTranspose (ρ : Matrix ι ι ℂ) : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
  (CFC.sqrt_nonneg ρ).posSemidef.isHermitian

private theorem purify_inner (ρ σ : Matrix ι ι ℂ) (U V : Matrix.unitaryGroup ι ℂ) :
    ⟪purify ρ U, purify σ V⟫_ℝ =
      (trace ((CFC.sqrt ρ * CFC.sqrt σ) * ((V * star U : Matrix.unitaryGroup ι ℂ) :
        Matrix ι ι ℂ))).re := by
  simp only [purify, flatten_inner, Matrix.conjTranspose_mul, sqrt_conjTranspose,
    Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose]
  congr 1
  simpa only [Matrix.mul_assoc] using
    trace_mul_comm (U : Matrix ι ι ℂ)ᴴ (CFC.sqrt ρ * (CFC.sqrt σ * (V : Matrix ι ι ℂ)))

private theorem purify_norm (ρ : Matrix ι ι ℂ) (hρ : PeresTerno.IsDensityMatrix ρ)
    (U : Matrix.unitaryGroup ι ℂ) : ‖purify ρ U‖ = 1 := by
  have h := purify_inner ρ ρ U U
  rw [Unitary.mul_star_self, Submonoid.coe_one, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg, hρ.2, Complex.one_re,
    real_inner_self_eq_norm_mul_norm] at h
  nlinarith [norm_nonneg (purify ρ U)]

theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ ω σ : Matrix n n ℂ)
    (hρ : PeresTerno.IsDensityMatrix ρ) (hω : PeresTerno.IsDensityMatrix ω)
    (hσ : PeresTerno.IsDensityMatrix σ) :
    rootFidelity ρ ω * rootFidelity ω σ
        - Real.sqrt (1 - rootFidelity ρ ω ^ 2) * Real.sqrt (1 - rootFidelity ω σ ^ 2)
      ≤ rootFidelity ρ σ := by
  obtain ⟨U, hU⟩ := (traceNorm_max (CFC.sqrt ρ * CFC.sqrt ω)).1
  obtain ⟨V, hV⟩ := (traceNorm_max (CFC.sqrt ω * CFC.sqrt σ)).1
  have hρω : ⟪purify ρ 1, purify ω U⟫_ℝ = rootFidelity ρ ω := by
    simpa only [purify_inner, star_one, mul_one, rootFidelity] using hU
  have hωσ : ⟪purify ω U, purify σ (V * U)⟫_ℝ = rootFidelity ω σ := by
    simpa only [purify_inner, mul_assoc, Unitary.mul_star_self, mul_one, rootFidelity] using hV
  have hρσ : ⟪purify ρ 1, purify σ (V * U)⟫_ℝ ≤ rootFidelity ρ σ := by
    simpa only [purify_inner, star_one, mul_one, rootFidelity] using
      (traceNorm_max (CFC.sqrt ρ * CFC.sqrt σ)).2 (V * U)
  have h := inner_angle (purify ρ 1) (purify ω U) (purify σ (V * U))
    (purify_norm ρ hρ 1) (purify_norm ω hω U) (purify_norm σ hσ (V * U))
  rw [hρω, hωσ] at h
  exact h.trans hρσ

end FRoutingFidelityProof
