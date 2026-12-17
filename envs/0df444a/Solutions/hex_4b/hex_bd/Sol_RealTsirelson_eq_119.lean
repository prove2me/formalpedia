-- Prove2me | solution 1 for RealTsirelson.eq_119
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:22:27.19276+00:00
-- url     : https://prove2.me/submissions/551c5bea-512e-4897-9e45-5b32cd22ab45

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT

open scoped Kronecker Matrix

open RealTsirelson

private lemma rt119_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : Fin 2) (a b : ι) :
    RealQT.stdMap A (i, a) (j, b) = RealQT.I2 i j * (A a b).re + RealQT.J2 i j * (A a b).im := by
  simp [RealQT.stdMap, Matrix.kroneckerMap_apply]

private lemma rt119_00 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (0, a) (0, b) = (A a b).re := by
  simp [rt119_apply, RealQT.I2, RealQT.J2]

private lemma rt119_10 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (1, a) (0, b) = (A a b).im := by
  simp [rt119_apply, RealQT.I2, RealQT.J2]

private lemma rt119_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, rt119_apply, Complex.add_re, Complex.add_im]
  ring

private lemma rt119_smul {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, rt119_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma rt119_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt119_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rt119_one {ι : Type*} [DecidableEq ι] :
    RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt119_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]
  · have : ((i, a) : Fin 2 × ι) ≠ (j, b) := fun h => hab (Prod.ext_iff.mp h).2
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne this]

private lemma rt119_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.transpose_apply, rt119_apply, rt119_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

private lemma rt119_injective {ι : Type*} : Function.Injective (RealQT.stdMap (ι := ι)) := by
  intro X Y h
  ext a b
  apply Complex.ext
  · have := congrFun (congrFun h (0, a)) (0, b)
    simpa [rt119_00] using this
  · have := congrFun (congrFun h (1, a)) (0, b)
    simpa [rt119_10] using this

private lemma rt119_Jd {ι : Type*} [DecidableEq ι] :
    Jd ι = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt119_apply]
  by_cases hab : a = b
  · subst hab
    simp [Jd, Matrix.kroneckerMap_apply]
  · simp [Jd, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hab]

/-- `det Γ(A) = |det A|²`: over `ℂ`, `Γ(A)` is similar to `diag(A, Ā)`. -/
private lemma rt119_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (RealQT.stdMap A).det = Complex.normSq A.det := by
  let e : Fin 2 × ι ≃ ι ⊕ ι :=
    { toFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := fun s => Sum.elim (fun i => ((0 : Fin 2), i)) (fun i => ((1 : Fin 2), i)) s
      left_inv := by
        rintro ⟨k, i⟩
        fin_cases k <;> rfl
      right_inv := by
        rintro (i | i) <;> rfl }
  let Are : Matrix ι ι ℂ := A.map fun z => ((z.re : ℝ) : ℂ)
  let Aim : Matrix ι ι ℂ := A.map fun z => ((z.im : ℝ) : ℂ)
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    ((RealQT.stdMap A).map Complex.ofRealHom).submatrix e.symm e.symm
  have hR : R = Matrix.fromBlocks Are (-Aim) Aim Are := by
    ext (i | i) (j | j) <;> simp [R, e, Are, Aim, rt119_apply, RealQT.I2, RealQT.J2]
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    Matrix.fromBlocks 1 1 ((-Complex.I) • (1 : Matrix ι ι ℂ)) (Complex.I • (1 : Matrix ι ι ℂ))
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks A 0 0 (A.map star)
  have hRU : R * U = U * D := by
    rw [hR]
    simp only [U, D, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.mul_smul, Matrix.smul_mul, add_zero, zero_add]
    congr 1 <;> ext i j <;> apply Complex.ext <;> simp [Are, Aim]
  have hU : U.det ≠ 0 := by
    simp only [U, Matrix.det_fromBlocks_one₁₁, Matrix.mul_one]
    rw [neg_smul, sub_neg_eq_add, ← add_smul, Matrix.det_smul, Matrix.det_one, mul_one]
    refine pow_ne_zero _ ?_
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdet : R.det = D.det := by
    have h := congrArg Matrix.det hRU
    rw [Matrix.det_mul, Matrix.det_mul] at h
    exact mul_right_cancel₀ hU (h.trans (mul_comm _ _))
  have hD : D.det = A.det * star A.det := by
    have hc : A.map star = Aᴴᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    simp only [D, Matrix.det_fromBlocks_zero₂₁, hc, Matrix.det_transpose, Matrix.det_conjTranspose]
  have hR' : R.det = ((RealQT.stdMap A).det : ℂ) := by
    simp only [R, Matrix.det_submatrix_equiv_self]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  apply Complex.ofReal_injective
  rw [← hR', hdet, hD, Complex.star_def, Complex.mul_conj]

/-- **Equation (119)** (Section 4.1.2, arXiv:2610.06767v1, p. 26, `SO(d)` read `SO(2d)`). For every
unitary `U ∈ U(d)`, `Γ(U)` is special orthogonal, `Γ(U) ∈ SO(2d)`, and commutes with `J_d`; and
`det Γ(A) = |det A|²` for every `A ∈ M_d(ℂ)`. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ U ∈ Matrix.unitaryGroup ι ℂ,
      RealQT.stdMap U ∈ Matrix.specialOrthogonalGroup (Fin 2 × ι) ℝ ∧
        Jd ι * RealQT.stdMap U = RealQT.stdMap U * Jd ι) ∧
    ∀ A : Matrix ι ι ℂ, (RealQT.stdMap A).det = Complex.normSq A.det := by
  refine ⟨fun U hU => ⟨?_, ?_⟩, rt119_det⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff]
    have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      rw [← rt119_conjTranspose, ← rt119_mul, ← Matrix.star_eq_conjTranspose, hUU, rt119_one]
    · rw [rt119_det]
      have h1 : U.det * star U.det = 1 := by
        rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, ← Matrix.star_eq_conjTranspose, hUU,
          Matrix.det_one]
      have h2 : ((Complex.normSq U.det : ℝ) : ℂ) = 1 := by
        rw [← Complex.mul_conj, ← Complex.star_def, h1]
      exact_mod_cast h2
  · rw [rt119_Jd, ← rt119_mul, ← rt119_mul]
    congr 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
