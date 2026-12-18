-- Prove2me | solution 1 for DecCosetMoE.corollary_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:50:40.634519+00:00
-- url     : https://prove2.me/submissions/f3c9598c-4a71-4f8e-9461-aefae4a797ef

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open DecCosetMoE

namespace A4L4

open QiOPoQ.Supplement

/-- Squared Euclidean norm. -/
noncomputable def nsq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

lemma nsq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma nsq_smul {ι : Type*} [Fintype ι] (c : ℂ) (x : ι → ℂ) :
    nsq (c • x) = Complex.normSq c * nsq x := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

lemma opNorm_bdd {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    BddAbove (Set.range fun v : {v : κ → ℂ // ∑ i, Complex.normSq (v i) = 1} =>
      Real.sqrt (∑ i, Complex.normSq ((M.mulVec v.1) i))) := by
  refine ⟨Real.sqrt (∑ i, (∑ j, ‖M i j‖) ^ 2), ?_⟩
  rintro _ ⟨v, rfl⟩
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have hv : ∀ j, ‖v.1 j‖ ≤ 1 := by
    intro j
    have h1 : Complex.normSq (v.1 j) ≤ 1 :=
      calc Complex.normSq (v.1 j) ≤ ∑ j, Complex.normSq (v.1 j) :=
            Finset.single_le_sum (f := fun j => Complex.normSq (v.1 j))
              (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
        _ = 1 := v.2
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (v.1 j)]
  have h2 : ‖(M.mulVec v.1) i‖ ≤ ∑ j, ‖M i j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => ?_))
    rw [norm_mul]
    have := hv j
    have := norm_nonneg (M i j)
    nlinarith
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

lemma le_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (v : κ → ℂ)
    (hv : nsq v = 1) : Real.sqrt (nsq (M *ᵥ v)) ≤ opNorm M :=
  le_ciSup (opNorm_bdd M) ⟨v, hv⟩

lemma opNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) : 0 ≤ opNorm M :=
  Real.iSup_nonneg (fun _ => Real.sqrt_nonneg _)

lemma opNorm_le_of {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : κ → ℂ, nsq v = 1 → Real.sqrt (nsq (M *ᵥ v)) ≤ c) : opNorm M ≤ c := by
  unfold opNorm
  by_cases hne : Nonempty {v : κ → ℂ // ∑ i, Complex.normSq (v i) = 1}
  · exact ciSup_le (fun v => h v.1 v.2)
  · rw [not_nonempty_iff] at hne
    rw [Real.iSup_of_isEmpty]
    exact hc

lemma norm_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (x : κ → ℂ) :
    Real.sqrt (nsq (M *ᵥ x)) ≤ opNorm M * Real.sqrt (nsq x) := by
  by_cases hx : nsq x = 0
  · have hx0 : x = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (x i))).mp hx i
        (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp this
    subst hx0
    simp [nsq]
  · have hpos : 0 < nsq x := lt_of_le_of_ne (nsq_nonneg x) (Ne.symm hx)
    set t := Real.sqrt (nsq x) with ht
    have htpos : 0 < t := Real.sqrt_pos.mpr hpos
    have hunit : nsq (((t⁻¹ : ℝ) : ℂ) • x) = 1 := by
      rw [nsq_smul, Complex.normSq_ofReal]
      have : t * t = nsq x := Real.mul_self_sqrt (nsq_nonneg x)
      field_simp
      linarith
    have h1 := le_opNorm M _ hunit
    rw [Matrix.mulVec_smul, nsq_smul, Complex.normSq_ofReal, Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (by positivity)] at h1
    have := mul_le_mul_of_nonneg_left h1 htpos.le
    rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul] at this
    linarith

/-- The Hermitian inner product. -/
noncomputable def cip {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

lemma cip_self {ι : Type*} [Fintype ι] (x : ι → ℂ) : cip x x = (nsq x : ℂ) := by
  unfold cip nsq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma cip_mulVec {ι : Type*} [Fintype ι] (x : ι → ℂ) (M : Matrix ι ι ℂ) (y : ι → ℂ) :
    cip x (M *ᵥ y) = cip (Mᴴ *ᵥ x) y := by
  unfold cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma cip_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip (c • x) y = star c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma cip_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip x (c • y) = c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma cip_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    cip x (y - z) = cip x y - cip x z := by
  unfold cip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply]
  ring

lemma cip_swap {ι : Type*} [Fintype ι] (x y : ι → ℂ) : cip y x = star (cip x y) := by
  unfold cip
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma norm_cip_le {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖cip x y‖ ≤ Real.sqrt (nsq x) * Real.sqrt (nsq y) := by
  unfold cip
  have h1 : ‖∑ i, star (x i) * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
    rw [norm_mul, norm_star]
  have h2 : ∑ i, ‖x i‖ * ‖y i‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have e1 : nsq x = ∑ i, ‖x i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  have e2 : nsq y = ∑ i, ‖y i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  rw [e1, e2]
  exact le_trans h1 h2

section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary of eigenvectors. -/
noncomputable def Umat {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ)

lemma U_mul_star {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Umat hA * (Umat hA)ᴴ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this
  exact this

lemma star_mul_U {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (Umat hA)ᴴ * Umat hA = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose] at this
  exact this

lemma spec_A {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

open Classical in
lemma spec_proj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    specProj A p = Umat hA *
      Matrix.diagonal (fun i => if p (hA.eigenvalues i) then (1 : ℂ) else 0) * (Umat hA)ᴴ := by
  unfold specProj
  rw [dif_pos hA]
  ext x y
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [Umat, Matrix.IsHermitian.eigenvectorUnitary_apply]
  split_ifs
  · simp [ketbra]
  · simp

lemma quad_diag (U : Matrix ι ι ℂ) (d : ι → ℂ) (x : ι → ℂ) :
    cip x ((U * Matrix.diagonal d * Uᴴ) *ᵥ x) =
      ∑ i, d i * (Complex.normSq ((Uᴴ *ᵥ x) i) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec]
  unfold cip
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

lemma nsq_unitary (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (x : ι → ℂ) : nsq (Uᴴ *ᵥ x) = nsq x := by
  have h : cip (Uᴴ *ᵥ x) (Uᴴ *ᵥ x) = cip x x := by
    rw [← cip_mulVec x U (Uᴴ *ᵥ x), Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [cip_self, cip_self] at h
  exact_mod_cast h

lemma diag_herm (U : Matrix ι ι ℂ) (d : ι → ℝ) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  have hD : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]
  simp only [Matrix.mul_assoc]

lemma diag_mul_diag (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (d e : ι → ℂ) :
    (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal (fun i => d i * e i) * Uᴴ := by
  have : (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal e * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

lemma quad_diag_re (U : Matrix ι ι ℂ) (d : ι → ℝ) (x : ι → ℂ) :
    (cip x ((U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) *ᵥ x)).re =
      ∑ i, d i * Complex.normSq ((Uᴴ *ᵥ x) i) := by
  rw [quad_diag, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

open Classical in
lemma proj_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    specProj A p = Umat hA *
      Matrix.diagonal (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) * (Umat hA)ᴴ := by
  rw [spec_proj hA p]
  have : (fun i => if p (hA.eigenvalues i) then (1 : ℂ) else 0) =
      (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) := by
    funext i
    split_ifs <;> simp
  rw [this]

lemma proj_herm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    (specProj A p)ᴴ = specProj A p := by
  rw [proj_eq hA p]
  exact diag_herm _ _

lemma proj_idem {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    specProj A p * specProj A p = specProj A p := by
  classical
  rw [proj_eq hA p, diag_mul_diag _ (star_mul_U hA)]
  have : (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ) *
      (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) =
      (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) := by
    funext i
    split_ifs <;> simp
  rw [this]

lemma proj_comm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    A * specProj A p = specProj A p * A := by
  classical
  have h := star_mul_U hA
  calc A * specProj A p =
      (Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ) *
        (Umat hA * Matrix.diagonal (fun i =>
          (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) * (Umat hA)ᴴ) := by
        rw [← spec_A hA, ← proj_eq hA p]
    _ = (Umat hA * Matrix.diagonal (fun i =>
          (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) * (Umat hA)ᴴ) *
        (Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ) := by
        rw [diag_mul_diag _ h, diag_mul_diag _ h]
        rw [show (fun i => ((hA.eigenvalues i : ℝ) : ℂ) *
            (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) =
            (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ) *
              ((hA.eigenvalues i : ℝ) : ℂ)) from funext (fun i => mul_comm _ _)]
    _ = specProj A p * A := by rw [← spec_A hA, ← proj_eq hA p]

lemma proj_fix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) (u : ι → ℂ)
    (hu : specProj A p *ᵥ u = u) (i : ι) (hi : ¬ p (hA.eigenvalues i)) :
    ((Umat hA)ᴴ *ᵥ u) i = 0 := by
  classical
  have h1 : (Umat hA)ᴴ *ᵥ (specProj A p *ᵥ u) = (Umat hA)ᴴ *ᵥ u := by rw [hu]
  rw [proj_eq hA p, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, star_mul_U hA,
    Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
  have h2 := congrFun h1 i
  rw [Matrix.mulVec_diagonal, if_neg hi] at h2
  simp at h2
  exact h2.symm

lemma proj_quad_ge {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (κ : ℝ) (u : ι → ℂ)
    (hu : specProj A (fun x => κ ≤ x) *ᵥ u = u) : κ * nsq u ≤ (cip u (A *ᵥ u)).re := by
  conv_rhs => rw [spec_A hA]
  rw [quad_diag_re, ← nsq_unitary (Umat hA) (U_mul_star hA) u]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases hi : κ ≤ hA.eigenvalues i
  · exact mul_le_mul_of_nonneg_right hi (Complex.normSq_nonneg _)
  · rw [proj_fix hA _ u hu i hi]
    simp

lemma proj_quad_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (l : ℝ) (w : ι → ℂ)
    (hw : specProj A (fun x => x ≤ l) *ᵥ w = w) : (cip w (A *ᵥ w)).re ≤ l * nsq w := by
  conv_lhs => rw [spec_A hA]
  rw [quad_diag_re, ← nsq_unitary (Umat hA) (U_mul_star hA) w]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases hi : hA.eigenvalues i ≤ l
  · exact mul_le_mul_of_nonneg_right hi (Complex.normSq_nonneg _)
  · rw [proj_fix hA _ w hw i hi]
    simp

end Spec

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma core_bound (A B P Q : Matrix ι ι ℂ) (κ l : ℝ) (hκl : l < κ)
    (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) (hAQ : A * Q = Q * A)
    (hPh : Pᴴ = P) (hPP : P * P = P) (hBP : B * P = P * B) (hBh : Bᴴ = B)
    (hQA : ∀ u, Q *ᵥ u = u → κ * nsq u ≤ (cip u (A *ᵥ u)).re)
    (hPB : ∀ w, P *ᵥ w = w → (cip w (B *ᵥ w)).re ≤ l * nsq w) :
    opNorm (P * Q) ≤ opNorm (A - B) / (κ - l) := by
  have hκl' : 0 < κ - l := by linarith
  have hRHS : 0 ≤ opNorm (A - B) / (κ - l) := div_nonneg (opNorm_nonneg _) hκl'.le
  by_cases hι : IsEmpty ι
  · apply opNorm_le_of _ _ hRHS
    intro v hv
    exfalso
    unfold nsq at hv
    simp at hv
  rw [not_isEmpty_iff] at hι
  obtain ⟨X, hXdef⟩ : ∃ X, X = P * Q := ⟨_, rfl⟩
  rw [← hXdef]
  have hN : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  obtain ⟨i0, hi0⟩ := Finite.exists_max hN.eigenvalues
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = hN.eigenvalues i0 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ι → ℂ, u = ⇑(hN.eigenvectorBasis i0) := ⟨_, rfl⟩
  have hNu : (Xᴴ * X) *ᵥ u = (ν : ℂ) • u := by
    rw [hudef, hN.mulVec_eigenvectorBasis, hνdef]
    ext k
    simp [Complex.real_smul]
  have hu1 : nsq u = 1 := by
    have h := congrFun (congrFun (star_mul_U hN) i0) i0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h2 : ((nsq u : ℝ) : ℂ) = 1 := by
      rw [← h]
      unfold nsq
      push_cast
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
      simp only [Umat, Matrix.IsHermitian.eigenvectorUnitary_apply, hudef]
      rfl
    exact_mod_cast h2
  have hquad : ∀ x, (cip x ((Xᴴ * X) *ᵥ x)).re ≤ ν * nsq x := by
    intro x
    have hNe := spec_A hN
    calc (cip x ((Xᴴ * X) *ᵥ x)).re =
        (cip x ((Umat hN * Matrix.diagonal (fun i => ((hN.eigenvalues i : ℝ) : ℂ)) *
          (Umat hN)ᴴ) *ᵥ x)).re := by rw [← hNe]
      _ = ∑ i, hN.eigenvalues i * Complex.normSq (((Umat hN)ᴴ *ᵥ x) i) := quad_diag_re _ _ _
      _ ≤ ∑ i, ν * Complex.normSq (((Umat hN)ᴴ *ᵥ x) i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hνdef ▸ hi0 i)
            (Complex.normSq_nonneg _))
      _ = ν * nsq x := by
          rw [← Finset.mul_sum, ← nsq_unitary (Umat hN) (U_mul_star hN) x]
          rfl
  have hXv : ∀ v, nsq (X *ᵥ v) = (cip v ((Xᴴ * X) *ᵥ v)).re := by
    intro v
    rw [← Matrix.mulVec_mulVec, cip_mulVec, Matrix.conjTranspose_conjTranspose, cip_self,
      Complex.ofReal_re]
  have hXu : nsq (X *ᵥ u) = ν := by
    rw [hXv, hNu, cip_smul_right, cip_self, hu1]
    simp
  have hν0 : 0 ≤ ν := hXu ▸ nsq_nonneg _
  -- the operator norm of `X` is at most `√ν`
  have step1 : opNorm X ≤ Real.sqrt ν := by
    apply opNorm_le_of _ _ (Real.sqrt_nonneg _)
    intro v hv
    apply Real.sqrt_le_sqrt
    rw [hXv]
    have := hquad v
    rw [hv, mul_one] at this
    exact this
  refine le_trans step1 ?_
  by_cases hν : ν = 0
  · rw [hν, Real.sqrt_zero]; exact hRHS
  have hνpos : 0 < ν := lt_of_le_of_ne hν0 (Ne.symm hν)
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt ν := ⟨_, rfl⟩
  rw [← hsdef]
  have hs : 0 < s := hsdef ▸ Real.sqrt_pos.mpr hνpos
  have hs2 : s * s = ν := hsdef ▸ Real.mul_self_sqrt hν0
  obtain ⟨w, hwdef⟩ : ∃ w : ι → ℂ, w = ((s⁻¹ : ℝ) : ℂ) • (X *ᵥ u) := ⟨_, rfl⟩
  have hw1 : nsq w = 1 := by
    rw [hwdef, nsq_smul, Complex.normSq_ofReal, hXu, ← hs2]
    field_simp
  have hPX : P * X = X := by rw [hXdef, ← Matrix.mul_assoc, hPP]
  have hPw : P *ᵥ w = w := by
    rw [hwdef, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPX]
  have hXh : Xᴴ = Q * P := by rw [hXdef, Matrix.conjTranspose_mul, hQh, hPh]
  have hQN : Q * (Xᴴ * X) = Xᴴ * X := by
    rw [hXh, hXdef]
    simp only [← Matrix.mul_assoc]
    rw [hQQ]
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hQu : Q *ᵥ u = u := by
    have h1 : Q *ᵥ ((Xᴴ * X) *ᵥ u) = (Xᴴ * X) *ᵥ u := by rw [Matrix.mulVec_mulVec, hQN]
    rw [hNu, Matrix.mulVec_smul] at h1
    exact smul_right_injective _ hνc h1
  have hXu' : X *ᵥ u = (s : ℂ) • w := by
    rw [hwdef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one,
      one_smul]
  have hPu : P *ᵥ u = X *ᵥ u := by rw [hXdef, ← Matrix.mulVec_mulVec, hQu]
  have hQw : Q *ᵥ w = (s : ℂ) • u := by
    have h1 : Xᴴ *ᵥ w = Q *ᵥ w := by rw [hXh, ← Matrix.mulVec_mulVec, hPw]
    have h2 : Xᴴ *ᵥ w = (s : ℂ) • u := by
      rw [hwdef, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hNu, smul_smul, ← Complex.ofReal_mul,
        ← hs2]
      congr 1
      field_simp
    rw [← h1, h2]
  have hA1 : cip w (A *ᵥ u) = (s : ℂ) * cip u (A *ᵥ u) := by
    have e1 : A *ᵥ u = Q *ᵥ (A *ᵥ u) := by
      conv_lhs => rw [← hQu]
      rw [Matrix.mulVec_mulVec, hAQ, ← Matrix.mulVec_mulVec]
    rw [show cip w (A *ᵥ u) = cip w (Q *ᵥ (A *ᵥ u)) by rw [← e1]]
    rw [cip_mulVec, hQh, hQw, cip_smul_left, Complex.star_def, Complex.conj_ofReal]
  have hB1 : cip w (B *ᵥ u) = (s : ℂ) * star (cip w (B *ᵥ w)) := by
    have e1 : cip w (B *ᵥ u) = cip w (P *ᵥ (B *ᵥ u)) := by
      rw [cip_mulVec w P, hPh, hPw]
    rw [e1, Matrix.mulVec_mulVec, ← hBP, ← Matrix.mulVec_mulVec, cip_mulVec, hBh, hPu, hXu',
      cip_smul_right, cip_swap]
  have hre_A : s * κ ≤ (cip w (A *ᵥ u)).re := by
    rw [hA1]
    have := hQA u hQu
    rw [hu1, mul_one] at this
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left this hs.le
  have hre_B : (cip w (B *ᵥ u)).re ≤ s * l := by
    rw [hB1, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
    have := hPB w hPw
    rw [hw1, mul_one] at this
    exact mul_le_mul_of_nonneg_left this hs.le
  have hdiff : s * (κ - l) ≤ (cip w ((A - B) *ᵥ u)).re := by
    rw [Matrix.sub_mulVec, cip_sub_right, Complex.sub_re]
    nlinarith
  have hCS : (cip w ((A - B) *ᵥ u)).re ≤ opNorm (A - B) := by
    calc (cip w ((A - B) *ᵥ u)).re ≤ ‖cip w ((A - B) *ᵥ u)‖ := Complex.re_le_norm _
      _ ≤ Real.sqrt (nsq w) * Real.sqrt (nsq ((A - B) *ᵥ u)) := norm_cip_le _ _
      _ ≤ 1 * (opNorm (A - B) * Real.sqrt (nsq u)) := by
          rw [hw1, Real.sqrt_one]
          exact mul_le_mul_of_nonneg_left (norm_mulVec_le _ _) zero_le_one
      _ = opNorm (A - B) := by rw [hu1, Real.sqrt_one, mul_one, one_mul]
  rw [le_div_iff₀ hκl']
  linarith

end Core

lemma kron_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (R : Type*) [Fintype R]
    [DecidableEq R] : opNorm (M ⊗ₖ (1 : Matrix R R ℂ)) ≤ opNorm M := by
  apply opNorm_le_of _ _ (opNorm_nonneg M)
  intro v hv
  have hentry : ∀ i r, ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ v) (i, r) = (M *ᵥ (fun j => v (j, r))) i := by
    intro i r
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp
  have key : nsq ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ v) = ∑ r, nsq (M *ᵥ (fun j => v (j, r))) := by
    unfold nsq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [hentry]
  have hsum : ∑ r, nsq (fun j => v (j, r)) = 1 := by
    rw [← hv]
    unfold nsq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hbound : ∀ r, nsq (M *ᵥ (fun j => v (j, r))) ≤ opNorm M ^ 2 * nsq (fun j => v (j, r)) := by
    intro r
    have h := norm_mulVec_le M (fun j => v (j, r))
    have h0 := Real.sqrt_nonneg (nsq (M *ᵥ (fun j => v (j, r))))
    have h2 := mul_self_le_mul_self h0 h
    rw [Real.mul_self_sqrt (nsq_nonneg _)] at h2
    calc nsq (M *ᵥ (fun j => v (j, r))) ≤ (opNorm M * Real.sqrt (nsq (fun j => v (j, r)))) *
          (opNorm M * Real.sqrt (nsq (fun j => v (j, r)))) := h2
      _ = opNorm M ^ 2 * nsq (fun j => v (j, r)) := by
          have := Real.mul_self_sqrt (nsq_nonneg (fun j => v (j, r)))
          nlinarith [this]
  rw [key]
  calc Real.sqrt (∑ r, nsq (M *ᵥ (fun j => v (j, r)))) ≤
      Real.sqrt (∑ r, opNorm M ^ 2 * nsq (fun j => v (j, r))) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum (fun r _ => hbound r))
    _ = opNorm M := by
        rw [← Finset.mul_sum, hsum, mul_one, Real.sqrt_sq (opNorm_nonneg M)]

end A4L4


namespace A4L13

open QiOPoQ.Supplement A4L4

section Tool

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma nsq_eq_cip_re (x : ι → ℂ) : nsq x = (cip x x).re := by
  rw [cip_self, Complex.ofReal_re]

lemma nsq_add (x y : ι → ℂ) : nsq (x + y) = nsq x + nsq y + 2 * (cip x y).re := by
  rw [nsq_eq_cip_re, nsq_eq_cip_re x, nsq_eq_cip_re y]
  unfold cip
  simp only [Pi.add_apply, star_add, Complex.re_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : (star (y i) * x i).re = (star (x i) * y i).re := by
    rw [← Complex.conj_re (star (x i) * y i)]
    simp [Complex.star_def, mul_comm]
  have e : (star (x i) + star (y i)) * (x i + y i) =
      star (x i) * x i + star (y i) * y i + star (x i) * y i + star (y i) * x i := by ring
  rw [e]
  simp only [Complex.add_re]
  rw [h]
  ring

lemma sqrt_nsq_add_le (x y : ι → ℂ) :
    Real.sqrt (nsq (x + y)) ≤ Real.sqrt (nsq x) + Real.sqrt (nsq y) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := norm_cip_le x y
  have h2 : (cip x y).re ≤ ‖cip x y‖ := Complex.re_le_norm _
  have hx := Real.sq_sqrt (nsq_nonneg x)
  have hy := Real.sq_sqrt (nsq_nonneg y)
  rw [nsq_add]
  nlinarith [Real.sqrt_nonneg (nsq x), Real.sqrt_nonneg (nsq y)]

lemma opNorm_add_le {κ : Type*} [Fintype κ] (M N : Matrix ι κ ℂ) :
    opNorm (M + N) ≤ opNorm M + opNorm N := by
  apply opNorm_le_of _ _ (add_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
  intro v hv
  rw [Matrix.add_mulVec]
  refine le_trans (sqrt_nsq_add_le _ _) ?_
  have h1 := le_opNorm M v hv
  have h2 := le_opNorm N v hv
  linarith

lemma opNorm_smul_le {κ : Type*} [Fintype κ] (c : ℂ) (M : Matrix ι κ ℂ) :
    opNorm (c • M) ≤ ‖c‖ * opNorm M := by
  apply opNorm_le_of _ _ (mul_nonneg (norm_nonneg _) (opNorm_nonneg _))
  intro v hv
  rw [Matrix.smul_mulVec, nsq_smul, Real.sqrt_mul (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (le_opNorm M v hv) (norm_nonneg _)

lemma opNorm_mul_le {κ μ : Type*} [Fintype κ] [Fintype μ] (M : Matrix ι κ ℂ)
    (N : Matrix κ μ ℂ) : opNorm (M * N) ≤ opNorm M * opNorm N := by
  apply opNorm_le_of _ _ (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
  intro v hv
  rw [← Matrix.mulVec_mulVec]
  refine le_trans (norm_mulVec_le M _) ?_
  exact mul_le_mul_of_nonneg_left (le_opNorm N v hv) (opNorm_nonneg _)

lemma opNorm_zero_le {κ : Type*} [Fintype κ] : opNorm (0 : Matrix ι κ ℂ) ≤ 0 := by
  apply opNorm_le_of _ _ le_rfl
  intro v _
  simp [nsq]

lemma opNorm_sum_le {α κ : Type*} [Fintype κ] (s : Finset α) (f : α → Matrix ι κ ℂ) :
    opNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, opNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opNorm_zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (opNorm_add_le _ _) (by linarith)

lemma nsq_mulVec_unitary (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (z : ι → ℂ) :
    nsq (U *ᵥ z) = nsq z := by
  have h : cip (U *ᵥ z) (U *ᵥ z) = cip z z := by
    rw [cip_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [cip_self, cip_self] at h
  exact_mod_cast h

lemma opNorm_diag_le (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (d : ι → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, ‖d j‖ ≤ c) : opNorm (U * Matrix.diagonal d * Uᴴ) ≤ c := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  apply opNorm_le_of _ _ hc
  intro v hv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nsq_mulVec_unitary U hU]
  have hy : nsq (Uᴴ *ᵥ v) = 1 := by rw [nsq_unitary U hU' v, hv]
  rw [Real.sqrt_le_left hc]
  calc nsq (Matrix.diagonal d *ᵥ (Uᴴ *ᵥ v))
      = ∑ j, ‖d j‖ ^ 2 * Complex.normSq ((Uᴴ *ᵥ v) j) := by
        unfold nsq
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Matrix.mulVec_diagonal, Complex.normSq_mul, Complex.normSq_eq_norm_sq (d j)]
    _ ≤ ∑ j, c ^ 2 * Complex.normSq ((Uᴴ *ᵥ v) j) := by
        refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right ?_
          (Complex.normSq_nonneg _))
        exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2
    _ = c ^ 2 := by
        rw [← Finset.mul_sum]
        have : ∑ j, Complex.normSq ((Uᴴ *ᵥ v) j) = 1 := hy
        rw [this, mul_one]

lemma nsq_eigvec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    nsq (⇑(hA.eigenvectorBasis j) : ι → ℂ) = 1 := by
  have h := congrFun (congrFun (star_mul_U hA) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((nsq (⇑(hA.eigenvectorBasis j) : ι → ℂ) : ℝ) : ℂ) = 1 := by
    rw [← h]
    unfold nsq
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    simp only [Umat, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rfl
  exact_mod_cast h2

/-- The quadratic form. -/
noncomputable def qf (M : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (cip x (M *ᵥ x)).re

lemma eig_qf {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    qf A (⇑(hA.eigenvectorBasis j) : ι → ℂ) = hA.eigenvalues j := by
  unfold qf
  rw [hA.mulVec_eigenvectorBasis]
  have : (hA.eigenvalues j • (⇑(hA.eigenvectorBasis j) : ι → ℂ)) =
      ((hA.eigenvalues j : ℝ) : ℂ) • (⇑(hA.eigenvectorBasis j) : ι → ℂ) := by
    ext k; simp [Complex.real_smul]
  rw [this, cip_smul_right, cip_self, nsq_eigvec hA j]
  simp

/-- A Hermitian matrix with `|⟨x,Ex⟩| ≤ ‖x‖²` has norm at most one. -/
lemma opNorm_le_one_of_qf {E : Matrix ι ι ℂ} (hE : E.IsHermitian)
    (h : ∀ x, |qf E x| ≤ nsq x) : opNorm E ≤ 1 := by
  have he := spec_A hE
  rw [he]
  apply opNorm_diag_le _ (star_mul_U hE) _ 1 zero_le_one
  intro j
  have := h (⇑(hE.eigenvectorBasis j) : ι → ℂ)
  rw [eig_qf hE j, nsq_eigvec hE j] at this
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact this

lemma cip_add_right (x y z : ι → ℂ) : cip x (y + z) = cip x y + cip x z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]
  ring

lemma cip_add_left (x y z : ι → ℂ) : cip (x + y) z = cip x z + cip y z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply, star_add]
  ring

lemma cip_neg_left (x y : ι → ℂ) : cip (-x) y = -cip x y := by
  unfold cip
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.neg_apply, star_neg]
  ring

lemma cip_neg_right (x y : ι → ℂ) : cip x (-y) = -cip x y := by
  unfold cip
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.neg_apply]
  ring

lemma re_cip_swap (x y : ι → ℂ) : (cip y x).re = (cip x y).re := by
  rw [cip_swap, Complex.star_def, Complex.conj_re]

lemma re_cip_herm (M : Matrix ι ι ℂ) (hM : Mᴴ = M) (x y : ι → ℂ) :
    (cip y (M *ᵥ x)).re = (cip x (M *ᵥ y)).re := by
  rw [cip_mulVec, hM, re_cip_swap]

lemma qf_add (M N : Matrix ι ι ℂ) (x : ι → ℂ) : qf (M + N) x = qf M x + qf N x := by
  unfold qf
  rw [Matrix.add_mulVec, cip_add_right, Complex.add_re]

lemma qf_sub (M N : Matrix ι ι ℂ) (x : ι → ℂ) : qf (M - N) x = qf M x - qf N x := by
  unfold qf
  rw [Matrix.sub_mulVec, cip_sub_right, Complex.sub_re]

lemma qf_smul (r : ℝ) (M : Matrix ι ι ℂ) (x : ι → ℂ) : qf ((r : ℂ) • M) x = r * qf M x := by
  unfold qf
  rw [Matrix.smul_mulVec, cip_smul_right, Complex.re_ofReal_mul]

lemma qf_one (x : ι → ℂ) : qf 1 x = nsq x := by
  unfold qf
  rw [Matrix.one_mulVec, cip_self, Complex.ofReal_re]

lemma qf_add_vec (M : Matrix ι ι ℂ) (hM : Mᴴ = M) (x y : ι → ℂ) :
    qf M (x + y) = qf M x + qf M y + 2 * (cip x (M *ᵥ y)).re := by
  unfold qf
  rw [Matrix.mulVec_add, cip_add_left, cip_add_right, cip_add_right]
  simp only [Complex.add_re]
  rw [re_cip_herm M hM y x]
  ring

lemma qf_sub_vec (M : Matrix ι ι ℂ) (hM : Mᴴ = M) (x y : ι → ℂ) :
    qf M (x - y) = qf M x + qf M y - 2 * (cip x (M *ᵥ y)).re := by
  have h := qf_add_vec M hM x (-y)
  rw [← sub_eq_add_neg] at h
  rw [h]
  unfold qf
  rw [Matrix.mulVec_neg, cip_neg_left, cip_neg_right, cip_neg_right, neg_neg]
  simp only [Complex.neg_re]
  ring

lemma qf_neg_vec (M : Matrix ι ι ℂ) (x : ι → ℂ) : qf M (-x) = qf M x := by
  unfold qf
  rw [Matrix.mulVec_neg, cip_neg_left, cip_neg_right, neg_neg]

lemma diag_add (U : Matrix ι ι ℂ) (d e : ι → ℂ) :
    U * Matrix.diagonal d * Uᴴ + U * Matrix.diagonal e * Uᴴ =
      U * Matrix.diagonal (fun j => d j + e j) * Uᴴ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]

lemma diag_smul (U : Matrix ι ι ℂ) (c : ℂ) (d : ι → ℂ) :
    c • (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal (fun j => c * d j) * Uᴴ := by
  rw [show (fun j => c * d j) = c • d from rfl, Matrix.diagonal_smul, Matrix.mul_smul,
    Matrix.smul_mul]

lemma diag_sum {α : Type*} (U : Matrix ι ι ℂ) (s : Finset α) (c : α → ℂ) (d : α → ι → ℂ) :
    ∑ a ∈ s, c a • (U * Matrix.diagonal (d a) * Uᴴ) =
      U * Matrix.diagonal (fun j => ∑ a ∈ s, c a * d a j) * Uᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, diag_smul, diag_add]
    congr 3
    funext j
    rw [Finset.sum_insert ha]

lemma diag_one (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) :
    (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
  rw [Matrix.diagonal_one, Matrix.mul_one, hU]

end Tool

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma diag_sub (U : Matrix ι ι ℂ) (d e : ι → ℂ) :
    U * Matrix.diagonal d * Uᴴ - U * Matrix.diagonal e * Uᴴ =
      U * Matrix.diagonal (fun j => d j - e j) * Uᴴ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

lemma geom_identity (q b : ℝ) (L : ℕ) (hq0 : 0 < q) (hq1 : q < 1) (hb : |b| ≤ 1) :
    ∑ l ∈ Finset.range L, (1 - q) * q ^ l * b ^ l + (1 - q) * q ^ L * b ^ L / (1 - q * b) =
      (1 - q) / (1 - q * b) := by
  have hqb : |q * b| < 1 := by
    rw [abs_mul, abs_of_pos hq0]
    calc q * |b| ≤ q * 1 := mul_le_mul_of_nonneg_left hb hq0.le
      _ < 1 := by linarith
  have hne : q * b ≠ 1 := by
    intro h; rw [h] at hqb; simp at hqb
  have hpos : 0 < 1 - q * b := by
    have := (abs_lt.mp hqb).2; linarith
  have hgs := geom_sum_eq hne L
  have e1 : ∑ l ∈ Finset.range L, (1 - q) * q ^ l * b ^ l =
      (1 - q) * ∑ l ∈ Finset.range L, (q * b) ^ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mul_pow]; ring
  rw [e1, hgs]
  have hne' : q * b - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  rw [mul_pow]
  ring

lemma main_core (EB EC EBC : Matrix ι ι ℂ) (hB : EB.IsHermitian) (hC : EC.IsHermitian)
    (hBC : EBC.IsHermitian)
    (h1 : ∀ x, 0 ≤ nsq x + qf EB x + qf EC x + qf EBC x)
    (h2 : ∀ x, 0 ≤ nsq x + qf EB x - qf EC x - qf EBC x)
    (h3 : ∀ x, 0 ≤ nsq x - qf EB x + qf EC x - qf EBC x)
    (h4 : ∀ x, 0 ≤ nsq x - qf EB x - qf EC x + qf EBC x)
    (γ : ℝ) (hγ : 0 ≤ γ) (hnorm : ∀ l : ℕ, opNorm (EB * EBC ^ l * EC) ≤ γ)
    (lam : ℝ) (hlam : 0 < lam) (ψ : ι → ℂ) (hψ1 : nsq ψ = 1)
    (hψ : (EB + EC + EBC - 1) *ᵥ ψ = ((2 * lam : ℝ) : ℂ) • ψ) :
    lam ^ 2 ≤ γ := by
  have hBn : opNorm EB ≤ 1 := opNorm_le_one_of_qf hB (fun x =>
    abs_le.mpr ⟨by linarith [h1 x, h2 x], by linarith [h3 x, h4 x]⟩)
  have hCn : opNorm EC ≤ 1 := opNorm_le_one_of_qf hC (fun x =>
    abs_le.mpr ⟨by linarith [h1 x, h3 x], by linarith [h2 x, h4 x]⟩)
  have hBCq : ∀ x, |qf EBC x| ≤ nsq x := fun x =>
    abs_le.mpr ⟨by linarith [h1 x, h4 x], by linarith [h2 x, h3 x]⟩
  obtain ⟨V, hVdef⟩ : ∃ V, V = Umat hBC := ⟨_, rfl⟩
  have hV : Vᴴ * V = 1 := hVdef ▸ star_mul_U hBC
  have hV' : V * Vᴴ = 1 := hVdef ▸ U_mul_star hBC
  obtain ⟨β, hβdef⟩ : ∃ β, β = hBC.eigenvalues := ⟨_, rfl⟩
  have hβ : ∀ j, |β j| ≤ 1 := by
    intro j
    have := hBCq (⇑(hBC.eigenvectorBasis j) : ι → ℂ)
    rw [eig_qf hBC j, nsq_eigvec hBC j] at this
    rw [hβdef]; exact this
  have hEBC : EBC = V * Matrix.diagonal (fun j => ((β j : ℝ) : ℂ)) * Vᴴ := by
    rw [hVdef, hβdef]; exact spec_A hBC
  -- the resolvent
  obtain ⟨dM, hdMdef⟩ : ∃ dM : ι → ℝ, dM = fun j => 2 * lam + 1 - β j := ⟨_, rfl⟩
  have hdM : ∀ j, 2 * lam ≤ dM j := by
    intro j; rw [hdMdef]; have := (abs_le.mp (hβ j)).2; simp only; linarith
  have hdMpos : ∀ j, 0 < dM j := fun j => lt_of_lt_of_le (by linarith) (hdM j)
  obtain ⟨Minv, hMinvdef⟩ : ∃ Minv : Matrix ι ι ℂ,
      Minv = V * Matrix.diagonal (fun j => ((1 / dM j : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : Matrix ι ι ℂ,
      F = V * Matrix.diagonal (fun j => ((2 * lam / dM j : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  obtain ⟨Mm, hMmdef⟩ : ∃ Mm : Matrix ι ι ℂ,
      Mm = V * Matrix.diagonal (fun j => ((dM j : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  have hMm : Mm = ((2 * lam : ℝ) : ℂ) • 1 + (1 - EBC) := by
    rw [hEBC, diag_one V hV', diag_smul, diag_sub, diag_add, hMmdef]
    congr 3
    funext j
    rw [hdMdef]
    push_cast
    ring
  have hFM : F * Mm = ((2 * lam : ℝ) : ℂ) • 1 := by
    rw [hFdef, hMmdef, diag_mul_diag V hV, diag_one V hV', diag_smul]
    congr 3
    funext j
    have := (hdMpos j).ne'
    push_cast
    field_simp
  have hMMinv : Mm * Minv = 1 := by
    rw [hMinvdef, hMmdef, diag_mul_diag V hV, diag_one V hV']
    congr 3
    funext j
    have := (hdMpos j).ne'
    push_cast
    field_simp
  have hF : F = ((2 * lam : ℝ) : ℂ) • Minv := by
    rw [hFdef, hMinvdef, diag_smul]
    congr 3
    funext j
    push_cast
    ring
  have hFh : Fᴴ = F := by rw [hFdef]; exact diag_herm _ _
  have hMinvh : Minvᴴ = Minv := by rw [hMinvdef]; exact diag_herm _ _
  obtain ⟨R, hRdef⟩ : ∃ R : Matrix ι ι ℂ, R = EB - EC := ⟨_, rfl⟩
  have hRh : Rᴴ = R := by rw [hRdef, Matrix.conjTranspose_sub, hB.eq, hC.eq]
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : Matrix ι ι ℂ, Δ = 1 - EBC := ⟨_, rfl⟩
  have hΔh : Δᴴ = Δ := by rw [hΔdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hBC.eq]
  have hΔRh : (Δ + R)ᴴ = Δ + R := by rw [Matrix.conjTranspose_add, hΔh, hRh]
  have hΔRh' : (Δ - R)ᴴ = Δ - R := by rw [Matrix.conjTranspose_sub, hΔh, hRh]
  have hqΔR : ∀ x, 0 ≤ qf (Δ + R) x := by
    intro x; rw [hΔdef, hRdef, qf_add, qf_sub, qf_one, qf_sub]; linarith [h2 x]
  have hqΔR' : ∀ x, 0 ≤ qf (Δ - R) x := by
    intro x; rw [hΔdef, hRdef, qf_sub, qf_sub, qf_one, qf_sub]; linarith [h3 x]
  have hqMm : ∀ x, qf Mm x = 2 * lam * nsq x + qf Δ x := by
    intro x; rw [hMm, qf_add, qf_smul, qf_one, hΔdef]
  have hRswap : ∀ ξ w, cip (R *ᵥ ξ) w = cip ξ (R *ᵥ w) := by
    intro ξ w; rw [cip_mulVec ξ R w, hRh]
  -- Step 3: `R M⁻¹ R ≤ Δ`
  have step3 : ∀ ξ, qf (R * Minv * R) ξ ≤ qf Δ ξ := by
    intro ξ
    obtain ⟨z, hzdef⟩ : ∃ z, z = Minv *ᵥ (R *ᵥ ξ) := ⟨_, rfl⟩
    have e1 := hqΔR (ξ + -z)
    have e2 := hqΔR' (ξ - -z)
    rw [qf_add_vec _ hΔRh, qf_add, qf_add, Matrix.add_mulVec, cip_add_right,
      Complex.add_re] at e1
    rw [qf_sub_vec _ hΔRh', qf_sub, qf_sub, Matrix.sub_mulVec, cip_sub_right,
      Complex.sub_re] at e2
    have hX : (cip ξ (R *ᵥ z)).re = qf (R * Minv * R) ξ := by
      unfold qf
      rw [hzdef, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hRz : (cip ξ (R *ᵥ -z)).re = -qf (R * Minv * R) ξ := by
      rw [Matrix.mulVec_neg, cip_neg_right, Complex.neg_re, hX]
    have hMz : qf Mm z = qf (R * Minv * R) ξ := by
      unfold qf
      rw [hzdef, Matrix.mulVec_mulVec (R *ᵥ ξ) Mm Minv, hMMinv, Matrix.one_mulVec, re_cip_swap,
        hRswap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hqz := hqMm z
    have hnz := nsq_nonneg z
    rw [qf_neg_vec, qf_neg_vec] at e1 e2
    nlinarith
  -- Steps 4–6
  have hMψ : Mm *ᵥ ψ = EB *ᵥ ψ + EC *ᵥ ψ := by
    have h := hψ
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at h
    rw [hMm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← h]
    abel
  have q1 : qf F (EB *ᵥ ψ + EC *ᵥ ψ) = 2 * lam * (2 * lam + qf Δ ψ) := by
    rw [← hMψ]
    unfold qf
    rw [Matrix.mulVec_mulVec, hFM, Matrix.smul_mulVec, Matrix.one_mulVec, cip_smul_right,
      Complex.re_ofReal_mul, re_cip_swap]
    have := hqMm ψ
    unfold qf at this
    rw [this, hψ1]
    ring
  have q2 : qf F (EB *ᵥ ψ - EC *ᵥ ψ) ≤ 2 * lam * qf Δ ψ := by
    rw [← Matrix.sub_mulVec, ← hRdef]
    have e : qf F (R *ᵥ ψ) = 2 * lam * qf (R * Minv * R) ψ := by
      unfold qf
      rw [hRswap, hF, Matrix.smul_mulVec, Matrix.mulVec_smul, cip_smul_right,
        Complex.re_ofReal_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [e]
    exact mul_le_mul_of_nonneg_left (step3 ψ) (by linarith)
  have q3 := qf_add_vec F hFh (EB *ᵥ ψ) (EC *ᵥ ψ)
  have q4 := qf_sub_vec F hFh (EB *ᵥ ψ) (EC *ᵥ ψ)
  have hkey : lam ^ 2 ≤ (cip ψ ((EB * F * EC) *ᵥ ψ)).re := by
    have e : (cip (EB *ᵥ ψ) (F *ᵥ (EC *ᵥ ψ))).re = (cip ψ ((EB * F * EC) *ᵥ ψ)).re := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec ψ EB, hB.eq]
    rw [← e]
    nlinarith
  have hCS : (cip ψ ((EB * F * EC) *ᵥ ψ)).re ≤ opNorm (EB * F * EC) := by
    calc (cip ψ ((EB * F * EC) *ᵥ ψ)).re ≤ ‖cip ψ ((EB * F * EC) *ᵥ ψ)‖ := Complex.re_le_norm _
      _ ≤ Real.sqrt (nsq ψ) * Real.sqrt (nsq ((EB * F * EC) *ᵥ ψ)) := norm_cip_le _ _
      _ ≤ Real.sqrt (nsq ψ) * (opNorm (EB * F * EC) * Real.sqrt (nsq ψ)) :=
          mul_le_mul_of_nonneg_left (norm_mulVec_le _ _) (Real.sqrt_nonneg _)
      _ = opNorm (EB * F * EC) := by rw [hψ1, Real.sqrt_one]; ring
  -- Step 7: the Neumann series
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = 1 / (1 + 2 * lam) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hq1 : q < 1 := by
    rw [hqdef, div_lt_one (by linarith)]; linarith
  have hpow : ∀ l : ℕ, EBC ^ l = V * Matrix.diagonal (fun j => ((β j ^ l : ℝ) : ℂ)) * Vᴴ := by
    intro l
    induction l with
    | zero =>
      rw [pow_zero, diag_one V hV']
      simp
    | succ l ih =>
      rw [pow_succ, ih, hEBC, diag_mul_diag V hV]
      congr 3
      funext j
      push_cast
      ring
  have hbound : ∀ L : ℕ, opNorm (EB * F * EC) ≤ γ + q ^ L := by
    intro L
    obtain ⟨FL, hFLdef⟩ : ∃ FL : Matrix ι ι ℂ,
        FL = ∑ l ∈ Finset.range L, (((1 - q) * q ^ l : ℝ) : ℂ) • EBC ^ l := ⟨_, rfl⟩
    obtain ⟨TL, hTLdef⟩ : ∃ TL : Matrix ι ι ℂ, TL = V * Matrix.diagonal
        (fun j => (((1 - q) * q ^ L * β j ^ L / (1 - q * β j) : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
    have hsplit : F = FL + TL := by
      have hFL : FL = V * Matrix.diagonal (fun j =>
          ∑ l ∈ Finset.range L, (((1 - q) * q ^ l : ℝ) : ℂ) * ((β j ^ l : ℝ) : ℂ)) * Vᴴ := by
        rw [hFLdef, ← diag_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [hpow l]
      rw [hFL, hTLdef, diag_add, hFdef]
      congr 3
      funext j
      have hg := geom_identity q (β j) L hq0 hq1 (hβ j)
      have hval : 2 * lam / dM j = (1 - q) / (1 - q * β j) := by
        have hpos : 0 < 2 * lam + 1 - β j := by
          have := hdMpos j
          rw [hdMdef] at this
          simpa using this
        have hne : 2 * lam + 1 - β j ≠ 0 := hpos.ne'
        have h1 : (1 + 2 * lam) ≠ 0 := by linarith
        have h2 : 1 + 2 * lam - β j ≠ 0 := by linarith
        have hden : 1 - 1 / (1 + 2 * lam) * β j ≠ 0 := by
          rw [show 1 - 1 / (1 + 2 * lam) * β j = (1 + 2 * lam - β j) / (1 + 2 * lam) by
            field_simp]
          exact div_ne_zero h2 h1
        rw [hqdef, hdMdef]
        simp only
        rw [div_eq_div_iff hne hden]
        field_simp
        ring
      rw [hval, ← hg]
      push_cast
      rfl
    have hFLn : opNorm (EB * FL * EC) ≤ γ := by
      have e : EB * FL * EC =
          ∑ l ∈ Finset.range L, (((1 - q) * q ^ l : ℝ) : ℂ) • (EB * EBC ^ l * EC) := by
        rw [hFLdef, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [e]
      refine le_trans (opNorm_sum_le _ _) ?_
      calc ∑ l ∈ Finset.range L, opNorm ((((1 - q) * q ^ l : ℝ) : ℂ) • (EB * EBC ^ l * EC))
          ≤ ∑ l ∈ Finset.range L, (1 - q) * q ^ l * γ := by
            refine Finset.sum_le_sum (fun l _ => ?_)
            refine le_trans (opNorm_smul_le _ _) ?_
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (by linarith) (pow_nonneg hq0.le l))]
            exact mul_le_mul_of_nonneg_left (hnorm l) (mul_nonneg (by linarith) (pow_nonneg hq0.le l))
        _ = (1 - q ^ L) * γ := by
            rw [← Finset.sum_mul]
            congr 1
            rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hq1) L]
            have : q - 1 ≠ 0 := by linarith
            field_simp
            ring
        _ ≤ γ := by
            have : 0 ≤ q ^ L := pow_nonneg hq0.le L
            nlinarith
    have hTLn : opNorm TL ≤ q ^ L := by
      rw [hTLdef]
      apply opNorm_diag_le V hV _ _ (pow_nonneg hq0.le L)
      intro j
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hb := hβ j
      have hden : 1 - q ≤ 1 - q * β j := by
        have := (abs_le.mp hb).2
        nlinarith
      have hden0 : 0 < 1 - q := by linarith
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hden0, abs_of_pos hq0,
        abs_of_pos (lt_of_lt_of_le hden0 hden), div_le_iff₀ (lt_of_lt_of_le hden0 hden)]
      have hbL : |β j| ^ L ≤ 1 := pow_le_one₀ (abs_nonneg _) hb
      have hqL : 0 ≤ q ^ L := pow_nonneg hq0.le L
      calc (1 - q) * q ^ L * |β j| ^ L ≤ (1 - q) * q ^ L * 1 :=
            mul_le_mul_of_nonneg_left hbL (mul_nonneg hden0.le hqL)
        _ = q ^ L * (1 - q) := by ring
        _ ≤ q ^ L * (1 - q * β j) := mul_le_mul_of_nonneg_left hden hqL
    have e2 : EB * F * EC = EB * FL * EC + EB * TL * EC := by
      rw [hsplit, Matrix.mul_add, Matrix.add_mul]
    rw [e2]
    refine le_trans (opNorm_add_le _ _) ?_
    have h3 : opNorm (EB * TL * EC) ≤ q ^ L := by
      calc opNorm (EB * TL * EC) ≤ opNorm (EB * TL) * opNorm EC := opNorm_mul_le _ _
        _ ≤ (opNorm EB * opNorm TL) * opNorm EC :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
        _ ≤ (1 * q ^ L) * 1 := by
            apply mul_le_mul _ hCn (opNorm_nonneg _) (by positivity)
            exact mul_le_mul hBn hTLn (opNorm_nonneg _) zero_le_one
        _ = q ^ L := by ring
    linarith
  have hfin : opNorm (EB * F * EC) ≤ γ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hcon) hq1
    have := hbound L
    linarith
  linarith

end Main

end A4L13


namespace A4L11

open QiOPoQ.Supplement A4L4 A4L13

section Trace

variable {α ρ : Type*} [Fintype α] [Fintype ρ] [DecidableEq α] [DecidableEq ρ]

/-- The vectorization `w(a, r) = E(r, a)` of a Kraus operator. -/
def vecK (E : Matrix ρ α ℂ) : α × ρ → ℂ := fun ar => E ar.2 ar.1

lemma trace_kraus (E : Matrix ρ α ℂ) (M : Matrix α α ℂ) (Q : Matrix ρ ρ ℂ) :
    Matrix.trace (Q * (E * M * Eᴴ)) = cip (vecK E) ((Mᵀ ⊗ₖ Q) *ᵥ vecK E) := by
  unfold cip vecK
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r' _ => ?_)
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

lemma sum_nsq_vecK {m : ℕ} (E : Fin m → Matrix ρ α ℂ) (hE : ∑ j, (E j)ᴴ * E j = 1) :
    ∑ j, nsq (vecK (E j)) = Fintype.card α := by
  have h := congrArg Matrix.trace hE
  rw [Matrix.trace_one, Matrix.trace_sum] at h
  have h2 : ((∑ j, nsq (vecK (E j)) : ℝ) : ℂ) = ∑ j, Matrix.trace ((E j)ᴴ * E j) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold nsq vecK
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun r _ => ?_))
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  rw [h] at h2
  exact_mod_cast h2

end Trace

section Ops

variable {α β δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype δ]
  [DecidableEq δ]

lemma psd_of_qf {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (x : ι → ℂ) : 0 ≤ qf M x := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x
  exact (Complex.nonneg_iff.mp h).1

lemma one_add_psd (T : Matrix α α ℂ) (hT : Tᴴ = T) (hT2 : T * T = 1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (1 + ((s : ℝ) : ℂ) • T).PosSemidef := by
  have h : (1 + ((s : ℝ) : ℂ) • T) = ((1 / 2 : ℝ) : ℂ) • ((1 + ((s : ℝ) : ℂ) • T)ᴴ *
      (1 + ((s : ℝ) : ℂ) • T)) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hT]
    have hs' : star ((s : ℝ) : ℂ) = ((s : ℝ) : ℂ) := by simp
    rw [hs', Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hT2]
    rcases hs with rfl | rfl
    · ext i j
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
    · ext i j
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
  rw [h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (by norm_num))

lemma povm_psd (B0 B1 : Matrix β β ℂ) (h0 : B0.PosSemidef) (h1 : B1.PosSemidef)
    (hsum : B0 + B1 = 1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (1 + ((s : ℝ) : ℂ) • (B0 - B1)).PosSemidef := by
  rcases hs with rfl | rfl
  · have : (1 + (((1 : ℝ)) : ℂ) • (B0 - B1)) = ((2 : ℝ) : ℂ) • B0 := by
      rw [← hsum]; ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    rw [this]; exact h0.smul (Complex.zero_le_real.mpr (by norm_num))
  · have : (1 + (((-1 : ℝ)) : ℂ) • (B0 - B1)) = ((2 : ℝ) : ℂ) • B1 := by
      rw [← hsum]; ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    rw [this]; exact h1.smul (Complex.zero_le_real.mpr (by norm_num))

lemma decomp_identity (T : Matrix α α ℂ) (Bd : Matrix β β ℂ) (Cd : Matrix δ δ ℂ) (a c : ℝ) :
    ((1 / 2 : ℝ) : ℂ) • ((1 + T) ⊗ₖ ((1 + ((a : ℝ) : ℂ) • Bd) ⊗ₖ (1 + ((c : ℝ) : ℂ) • Cd)) +
      (1 - T) ⊗ₖ ((1 + ((-a : ℝ) : ℂ) • Bd) ⊗ₖ (1 + ((-c : ℝ) : ℂ) • Cd))) =
    1 + ((a : ℝ) : ℂ) • (T ⊗ₖ (Bd ⊗ₖ (1 : Matrix δ δ ℂ))) +
      ((c : ℝ) : ℂ) • (T ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Cd)) +
      ((a * c : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd ⊗ₖ Cd)) := by
  rw [show (1 : Matrix (α × (β × δ)) (α × (β × δ)) ℂ) =
      (1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ (1 : Matrix δ δ ℂ)) by
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]]
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> ring

lemma term_nonneg (T : Matrix α α ℂ) (hT : Tᴴ = T) (hT2 : T * T = 1)
    (B0 B1 : Matrix β β ℂ) (hB0 : B0.PosSemidef) (hB1 : B1.PosSemidef) (hB : B0 + B1 = 1)
    (C0 C1 : Matrix δ δ ℂ) (hC0 : C0.PosSemidef) (hC1 : C1.PosSemidef) (hC : C0 + C1 = 1)
    (a c : ℝ) (ha : a = 1 ∨ a = -1) (hc : c = 1 ∨ c = -1) (x : α × (β × δ) → ℂ) :
    0 ≤ nsq x + a * qf (T ⊗ₖ ((B0 - B1) ⊗ₖ (1 : Matrix δ δ ℂ))) x +
      c * qf (T ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ (C0 - C1))) x +
      (a * c) * qf ((1 : Matrix α α ℂ) ⊗ₖ ((B0 - B1) ⊗ₖ (C0 - C1))) x := by
  have hna : -a = 1 ∨ -a = -1 := by rcases ha with rfl | rfl <;> norm_num
  have hnc : -c = 1 ∨ -c = -1 := by rcases hc with rfl | rfl <;> norm_num
  have hTm : (1 - T) = 1 + (((-1 : ℝ)) : ℂ) • T := by
    ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
  have hTp : (1 + T) = 1 + (((1 : ℝ)) : ℂ) • T := by simp
  have hpsd : (((1 / 2 : ℝ) : ℂ) • ((1 + T) ⊗ₖ ((1 + ((a : ℝ) : ℂ) • (B0 - B1)) ⊗ₖ
      (1 + ((c : ℝ) : ℂ) • (C0 - C1))) + (1 - T) ⊗ₖ ((1 + ((-a : ℝ) : ℂ) • (B0 - B1)) ⊗ₖ
      (1 + ((-c : ℝ) : ℂ) • (C0 - C1))))).PosSemidef := by
    apply Matrix.PosSemidef.smul _ (Complex.zero_le_real.mpr (by norm_num))
    apply Matrix.PosSemidef.add
    · rw [hTp]
      exact (one_add_psd T hT hT2 1 (Or.inl rfl)).kronecker
        ((povm_psd B0 B1 hB0 hB1 hB a ha).kronecker (povm_psd C0 C1 hC0 hC1 hC c hc))
    · rw [hTm]
      exact (one_add_psd T hT hT2 (-1) (Or.inr rfl)).kronecker
        ((povm_psd B0 B1 hB0 hB1 hB (-a) hna).kronecker (povm_psd C0 C1 hC0 hC1 hC (-c) hnc))
  have h := psd_of_qf hpsd x
  rw [decomp_identity, qf_add, qf_add, qf_add, qf_one, qf_smul, qf_smul, qf_smul] at h
  linarith

end Ops

section Overlap

variable {α β δ K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype δ]
  [DecidableEq δ] [Fintype K] [DecidableEq K]

/-- The slice `η(a, ·)`. -/
def slice (η : α × (β × δ) → ℂ) (a : α) : β × δ → ℂ := fun bc => η (a, bc)

lemma nsq_slice (η : α × (β × δ) → ℂ) : nsq η = ∑ a, nsq (slice η a) := by
  unfold nsq slice
  rw [Fintype.sum_prod_type]

lemma cip_kron (M : Matrix α α ℂ) (W : Matrix (β × δ) (β × δ) ℂ) (ξ η : α × (β × δ) → ℂ) :
    cip ξ ((M ⊗ₖ W) *ᵥ η) = ∑ a, ∑ a', M a a' * cip (slice ξ a) (W *ᵥ slice η a') := by
  unfold cip slice
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun c' _ => ?_))
  ring

lemma cip_sum_left {ι : Type*} [Fintype ι] (s : Finset K) (c : K → ℂ) (v : K → ι → ℂ)
    (w : ι → ℂ) : cip (∑ k ∈ s, c k • v k) w = ∑ k ∈ s, star (c k) * cip (v k) w := by
  unfold cip
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

lemma cip_sum_right {ι : Type*} [Fintype ι] (s : Finset K) (c : K → ℂ) (v : K → ι → ℂ)
    (w : ι → ℂ) : cip w (∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k * cip w (v k) := by
  unfold cip
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

/-- Hilbert–Schmidt orthogonality turns a sum of squared norms into a weighted sum. -/
lemma hs_sum {ι : Type*} [Fintype ι] (T : K → Matrix α α ℂ) (N : ℝ)
    (hHS : ∀ k k', ∑ a, ∑ a', star (T k a a') * T k' a a' = if k = k' then (N : ℂ) else 0)
    (c : K → ℝ) (v : K → ι → ℂ) (conjFlag : Bool) :
    ∑ a, ∑ a', nsq (∑ k, (((c k : ℝ) : ℂ) * (if conjFlag then star (T k a a') else T k a a')) • v k)
      = N * ∑ k, c k ^ 2 * nsq (v k) := by
  have key : ∀ a a', ((nsq (∑ k, (((c k : ℝ) : ℂ) *
      (if conjFlag then star (T k a a') else T k a a')) • v k) : ℝ) : ℂ) =
      ∑ k, ∑ k', (star (((c k : ℝ) : ℂ) * (if conjFlag then star (T k a a') else T k a a')) *
        (((c k' : ℝ) : ℂ) * (if conjFlag then star (T k' a a') else T k' a a'))) *
          cip (v k) (v k') := by
    intro a a'
    rw [← cip_self, cip_sum_left]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [cip_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k' _ => ?_)
    ring
  have hcoef : ∀ k k', ∑ a, ∑ a', star (((c k : ℝ) : ℂ) *
      (if conjFlag then star (T k a a') else T k a a')) *
        (((c k' : ℝ) : ℂ) * (if conjFlag then star (T k' a a') else T k' a a')) =
      if k = k' then ((c k : ℝ) : ℂ) * ((c k' : ℝ) : ℂ) * (N : ℂ) else 0 := by
    intro k k'
    have h := hHS k k'
    cases conjFlag
    · simp only [Bool.false_eq_true, if_false]
      have e : ∀ a a', star (((c k : ℝ) : ℂ) * T k a a') * (((c k' : ℝ) : ℂ) * T k' a a') =
          ((c k : ℝ) : ℂ) * ((c k' : ℝ) : ℂ) * (star (T k a a') * T k' a a') := by
        intro a a'; rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      simp only [e, ← Finset.mul_sum]
      rw [h]
      split_ifs <;> ring
    · simp only [if_true]
      have e : ∀ a a', star (((c k : ℝ) : ℂ) * star (T k a a')) *
          (((c k' : ℝ) : ℂ) * star (T k' a a')) =
          ((c k : ℝ) : ℂ) * ((c k' : ℝ) : ℂ) * star (star (T k a a') * T k' a a') := by
        intro a a'; rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]; ring
      simp only [e, ← Finset.mul_sum, ← star_sum]
      rw [h]
      split_ifs <;> simp
  have h2 : ((∑ a, ∑ a', nsq (∑ k, (((c k : ℝ) : ℂ) *
      (if conjFlag then star (T k a a') else T k a a')) • v k) : ℝ) : ℂ) =
      ((N * ∑ k, c k ^ 2 * nsq (v k) : ℝ) : ℂ) := by
    push_cast
    simp only [key]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    have e3 : ∀ k k', ∑ a, ∑ a', (star (((c k : ℝ) : ℂ) *
        (if conjFlag then star (T k a a') else T k a a')) *
        (((c k' : ℝ) : ℂ) * (if conjFlag then star (T k' a a') else T k' a a'))) *
          cip (v k) (v k') =
        (if k = k' then ((c k : ℝ) : ℂ) * ((c k' : ℝ) : ℂ) * (N : ℂ) else 0) * cip (v k) (v k') := by
      intro k k'
      rw [← hcoef k k', Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => e3 k k'))]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [cip_self]
    ring
  exact_mod_cast h2

lemma prod_EBEC (T : K → Matrix α α ℂ) (Bd : K → Matrix β β ℂ) (Cd : K → Matrix δ δ ℂ)
    (p : K → ℝ) :
    (∑ k, ((p k : ℝ) : ℂ) • (T k ⊗ₖ (Bd k ⊗ₖ (1 : Matrix δ δ ℂ)))) *
      (∑ k, ((p k : ℝ) : ℂ) • (T k ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Cd k))) =
    ∑ k, ∑ k', ((p k * p k' : ℝ) : ℂ) • ((T k * T k') ⊗ₖ (Bd k ⊗ₖ Cd k')) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  push_cast
  rfl

lemma cip_kron2 (Bd : Matrix β β ℂ) (Cd : Matrix δ δ ℂ) (hC : Cdᴴ = Cd) (x y : β × δ → ℂ) :
    cip x ((Bd ⊗ₖ Cd) *ᵥ y) =
      cip (((1 : Matrix β β ℂ) ⊗ₖ Cd) *ᵥ x) ((Bd ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ y) := by
  have h1 : cip (((1 : Matrix β β ℂ) ⊗ₖ Cd) *ᵥ x) ((Bd ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ y) =
      cip x ((((1 : Matrix β β ℂ) ⊗ₖ Cd)ᴴ) *ᵥ ((Bd ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ y)) := by
    rw [cip_mulVec x (((1 : Matrix β β ℂ) ⊗ₖ Cd)ᴴ), Matrix.conjTranspose_conjTranspose]
  rw [h1, Matrix.conjTranspose_kronecker, hC, Matrix.conjTranspose_one, Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

lemma cip_finsum_right {ι κ : Type*} [Fintype ι] (s : Finset κ) (v : κ → ι → ℂ) (w : ι → ℂ) :
    cip w (∑ k ∈ s, v k) = ∑ k ∈ s, cip w (v k) := by
  unfold cip
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma overlap_identity (T : K → Matrix α α ℂ) (Bd : K → Matrix β β ℂ) (Cd : K → Matrix δ δ ℂ)
    (p : K → ℝ) (hC : ∀ k, (Cd k)ᴴ = Cd k) (ξ η : α × (β × δ) → ℂ) :
    cip ξ (((∑ k, ((p k : ℝ) : ℂ) • (T k ⊗ₖ (Bd k ⊗ₖ (1 : Matrix δ δ ℂ)))) *
      (∑ k, ((p k : ℝ) : ℂ) • (T k ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Cd k)))) *ᵥ η) =
    ∑ a, ∑ a', ∑ a'',
      cip (∑ k', (((p k' : ℝ) : ℂ) * star (T k' a' a'')) •
          (((1 : Matrix β β ℂ) ⊗ₖ Cd k') *ᵥ slice ξ a))
        (∑ k, (((p k : ℝ) : ℂ) * T k a a') • ((Bd k ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ slice η a'')) := by
  rw [prod_EBEC, Matrix.sum_mulVec, cip_finsum_right]
  simp only [Matrix.sum_mulVec, cip_finsum_right, Matrix.smul_mulVec, cip_smul_right, cip_kron,
    Matrix.mul_apply, cip_kron2 _ _ (hC _), cip_sum_left, cip_sum_right, Finset.mul_sum,
    Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.prodComm K (K × α × α × α)).trans ?_) _ _ ?_
  · exact {
      toFun := fun x => (x.1.2.1, x.1.2.2.2, x.1.2.2.1, x.2, x.1.1)
      invFun := fun y => ((y.2.2.2.2, y.1, y.2.2.1, y.2.1), y.2.2.2.1)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · intro x
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      Equiv.coe_fn_mk, star_mul', star_star, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    push_cast
    ring

lemma triple_cip (F G : α → α → α → (β × δ) → ℂ) :
    ∑ a, ∑ a', ∑ a'', cip (F a a' a'') (G a a' a'') =
      cip (fun z : (α × α × α) × (β × δ) => F z.1.1 z.1.2.1 z.1.2.2 z.2)
        (fun z : (α × α × α) × (β × δ) => G z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  unfold cip
  simp only [Fintype.sum_prod_type]

lemma triple_nsq (F : α → α → α → (β × δ) → ℂ) :
    nsq (fun z : (α × α × α) × (β × δ) => F z.1.1 z.1.2.1 z.1.2.2 z.2) =
      ∑ a, ∑ a', ∑ a'', nsq (F a a' a'') := by
  unfold nsq
  simp only [Fintype.sum_prod_type]

lemma nsq_le_of_opNorm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (hM : opNorm M ≤ 1)
    (v : ι → ℂ) : nsq (M *ᵥ v) ≤ nsq v := by
  have h := norm_mulVec_le M v
  have h1 : Real.sqrt (nsq (M *ᵥ v)) ≤ Real.sqrt (nsq v) :=
    le_trans h (by
      have := Real.sqrt_nonneg (nsq v)
      nlinarith [opNorm_nonneg M])
  exact (Real.sqrt_le_sqrt_iff (nsq_nonneg v)).mp h1

lemma overlap_bound (T : K → Matrix α α ℂ) (Bd : K → Matrix β β ℂ) (Cd : K → Matrix δ δ ℂ)
    (p : K → ℝ) (N : ℝ) (hN : 0 ≤ N)
    (hHS : ∀ k k', ∑ a, ∑ a', star (T k a a') * T k' a a' = if k = k' then (N : ℂ) else 0)
    (hC : ∀ k, (Cd k)ᴴ = Cd k)
    (hBn : ∀ k, opNorm (Bd k ⊗ₖ (1 : Matrix δ δ ℂ)) ≤ 1)
    (hCn : ∀ k, opNorm ((1 : Matrix β β ℂ) ⊗ₖ Cd k) ≤ 1) :
    opNorm ((∑ k, ((p k : ℝ) : ℂ) • (T k ⊗ₖ (Bd k ⊗ₖ (1 : Matrix δ δ ℂ)))) *
      (∑ k, ((p k : ℝ) : ℂ) • (T k ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Cd k)))) ≤ N * ∑ k, p k ^ 2 := by
  have hγ0 : 0 ≤ N * ∑ k, p k ^ 2 := mul_nonneg hN (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  apply opNorm_le_of _ _ hγ0
  intro η hη
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = ((∑ k, ((p k : ℝ) : ℂ) • (T k ⊗ₖ (Bd k ⊗ₖ (1 : Matrix δ δ ℂ)))) *
      (∑ k, ((p k : ℝ) : ℂ) • (T k ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Cd k)))) *ᵥ η := ⟨_, rfl⟩
  rw [← hξ]
  have hid := overlap_identity T Bd Cd p hC ξ η
  rw [← hξ, triple_cip] at hid
  have hCS := norm_cip_le
    (fun z : (α × α × α) × (β × δ) => (∑ k', (((p k' : ℝ) : ℂ) * star (T k' z.1.2.1 z.1.2.2)) •
          (((1 : Matrix β β ℂ) ⊗ₖ Cd k') *ᵥ slice ξ z.1.1)) z.2)
    (fun z : (α × α × α) × (β × δ) => (∑ k, (((p k : ℝ) : ℂ) * T k z.1.1 z.1.2.1) •
          ((Bd k ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ slice η z.1.2.2)) z.2)
  rw [← hid] at hCS
  rw [triple_nsq (fun a a' a'' => ∑ k', (((p k' : ℝ) : ℂ) * star (T k' a' a'')) •
      (((1 : Matrix β β ℂ) ⊗ₖ Cd k') *ᵥ slice ξ a)),
    triple_nsq (fun a a' a'' => ∑ k, (((p k : ℝ) : ℂ) * T k a a') •
      ((Bd k ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ slice η a''))] at hCS
  -- the two square sums
  have hX : ∑ a, ∑ a', ∑ a'', nsq (∑ k', (((p k' : ℝ) : ℂ) * star (T k' a' a'')) •
      (((1 : Matrix β β ℂ) ⊗ₖ Cd k') *ᵥ slice ξ a)) ≤ (N * ∑ k, p k ^ 2) * nsq ξ := by
    rw [nsq_slice ξ, Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    have h := hs_sum T N hHS p (fun k => ((1 : Matrix β β ℂ) ⊗ₖ Cd k) *ᵥ slice ξ a) true
    simp only [if_true] at h
    rw [h, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ hN
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact mul_le_mul_of_nonneg_left (nsq_le_of_opNorm _ (hCn k) _) (sq_nonneg _)
  have hY : ∑ a, ∑ a', ∑ a'', nsq (∑ k, (((p k : ℝ) : ℂ) * T k a a') •
      ((Bd k ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ slice η a'')) ≤ (N * ∑ k, p k ^ 2) * nsq η := by
    have e : ∑ a, ∑ a', ∑ a'', nsq (∑ k, (((p k : ℝ) : ℂ) * T k a a') •
        ((Bd k ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ slice η a'')) =
        ∑ a'', ∑ a, ∑ a', nsq (∑ k, (((p k : ℝ) : ℂ) * T k a a') •
        ((Bd k ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ slice η a'')) := by
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [e, nsq_slice η, Finset.mul_sum]
    refine Finset.sum_le_sum (fun a'' _ => ?_)
    have h := hs_sum T N hHS p (fun k => (Bd k ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ slice η a'') false
    simp only [Bool.false_eq_true, if_false] at h
    rw [h, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ hN
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact mul_le_mul_of_nonneg_left (nsq_le_of_opNorm _ (hBn k) _) (sq_nonneg _)
  rw [hη, mul_one] at hY
  set γ := N * ∑ k, p k ^ 2 with hγ
  have hb : ‖cip ξ ξ‖ ≤ γ * Real.sqrt (nsq ξ) := by
    calc ‖cip ξ ξ‖ ≤ _ := hCS
      _ ≤ Real.sqrt (γ * nsq ξ) * Real.sqrt γ :=
          mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = γ * Real.sqrt (nsq ξ) := by
          rw [Real.sqrt_mul hγ0, mul_comm (Real.sqrt γ), mul_assoc, Real.mul_self_sqrt hγ0]
          ring
  rw [cip_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg ξ)] at hb
  have hs := Real.sq_sqrt (nsq_nonneg ξ)
  have hs0 := Real.sqrt_nonneg (nsq ξ)
  by_cases hz : Real.sqrt (nsq ξ) = 0
  · rw [hz]; exact hγ0
  · have hpos : 0 < Real.sqrt (nsq ξ) := lt_of_le_of_ne hs0 (Ne.symm hz)
    nlinarith

end Overlap

section Power

variable {α β δ K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype δ]
  [DecidableEq δ] [Fintype K] [DecidableEq K]

lemma one_kron_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    opNorm ((1 : Matrix α α ℂ) ⊗ₖ M) ≤ opNorm M := by
  apply opNorm_le_of _ _ (opNorm_nonneg M)
  intro v hv
  have hentry : ∀ a i, (((1 : Matrix α α ℂ) ⊗ₖ M) *ᵥ v) (a, i) = (M *ᵥ (fun j => v (a, j))) i := by
    intro a i
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have key : nsq (((1 : Matrix α α ℂ) ⊗ₖ M) *ᵥ v) = ∑ a, nsq (M *ᵥ (fun j => v (a, j))) := by
    unfold nsq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [hentry]
  have hsum : ∑ a, nsq (fun j => v (a, j)) = 1 := by
    rw [← hv]
    unfold nsq
    rw [Fintype.sum_prod_type]
  have hbound : ∀ a, nsq (M *ᵥ (fun j => v (a, j))) ≤ opNorm M ^ 2 * nsq (fun j => v (a, j)) := by
    intro a
    have h := norm_mulVec_le M (fun j => v (a, j))
    have h0 := Real.sqrt_nonneg (nsq (M *ᵥ (fun j => v (a, j))))
    have h2 := mul_self_le_mul_self h0 h
    rw [Real.mul_self_sqrt (nsq_nonneg _)] at h2
    have := Real.mul_self_sqrt (nsq_nonneg (fun j => v (a, j)))
    nlinarith [this]
  rw [key]
  calc Real.sqrt (∑ a, nsq (M *ᵥ (fun j => v (a, j)))) ≤
      Real.sqrt (∑ a, opNorm M ^ 2 * nsq (fun j => v (a, j))) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum (fun a _ => hbound a))
    _ = opNorm M := by
        rw [← Finset.mul_sum, hsum, mul_one, Real.sqrt_sq (opNorm_nonneg M)]

lemma opNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  apply opNorm_le_of _ _ zero_le_one
  intro v hv
  rw [Matrix.one_mulVec, hv, Real.sqrt_one]

lemma power_bound (EB EC : Matrix (α × (β × δ)) (α × (β × δ)) ℂ)
    (Bd : K → Matrix β β ℂ) (Cd : K → Matrix δ δ ℂ)
    (p : K → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (γ : ℝ) (hγ : 0 ≤ γ)
    (hBn : ∀ k, opNorm (Bd k) ≤ 1) (hCn : ∀ k, opNorm (Cd k) ≤ 1)
    (hcommB : ∀ Ct : Matrix δ δ ℂ, EB * ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Ct)) =
      ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Ct)) * EB)
    (hcommC : ∀ Bt : Matrix β β ℂ, ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix δ δ ℂ))) * EC =
      EC * ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix δ δ ℂ))))
    (h0 : opNorm (EB * EC) ≤ γ) (l : ℕ) :
    opNorm (EB * (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) ^ l * EC) ≤ γ := by
  have gen : ∀ l : ℕ, ∀ (Bt : Matrix β β ℂ) (Ct : Matrix δ δ ℂ), opNorm Bt ≤ 1 → opNorm Ct ≤ 1 →
      opNorm (EB * (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) ^ l *
        ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ Ct)) * EC) ≤ γ := by
    intro l
    induction l with
    | zero =>
      intro Bt Ct hBt hCt
      have e : EB * (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) ^ 0 *
          ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ Ct)) * EC =
          ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Ct)) * (EB * EC) *
            ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix δ δ ℂ))) := by
        have hsplit : ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ Ct)) =
            ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Ct)) *
              ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix δ δ ℂ))) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            Matrix.one_mul, Matrix.mul_one]
        rw [pow_zero, Matrix.mul_one, hsplit, ← Matrix.mul_assoc, hcommB, Matrix.mul_assoc,
          Matrix.mul_assoc, hcommC]
        simp only [Matrix.mul_assoc]
      rw [e]
      calc opNorm (((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Ct)) * (EB * EC) *
            ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix δ δ ℂ))))
          ≤ opNorm (((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Ct)) * (EB * EC)) *
            opNorm ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix δ δ ℂ))) := opNorm_mul_le _ _
        _ ≤ (opNorm ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Ct)) * opNorm (EB * EC)) *
            opNorm ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix δ δ ℂ))) :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
        _ ≤ (1 * γ) * 1 := by
            have e1 : opNorm ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ Ct)) ≤ 1 :=
              le_trans (one_kron_le _) (le_trans (one_kron_le _) hCt)
            have e2 : opNorm ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix δ δ ℂ))) ≤ 1 :=
              le_trans (one_kron_le _) (le_trans (kron_one_le _ _) hBt)
            apply mul_le_mul _ e2 (opNorm_nonneg _) (by linarith)
            exact mul_le_mul e1 h0 (opNorm_nonneg _) zero_le_one
        _ = γ := by ring
    | succ l ih =>
      intro Bt Ct hBt hCt
      have hST : (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) *
          ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ Ct)) =
          ∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ ((Bd k * Bt) ⊗ₖ (Cd k * Ct))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have e : EB * (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) ^ (l + 1) *
          ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ Ct)) * EC =
          ∑ k, ((p k : ℝ) : ℂ) • (EB *
            (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) ^ l *
            ((1 : Matrix α α ℂ) ⊗ₖ ((Bd k * Bt) ⊗ₖ (Cd k * Ct))) * EC) := by
        rw [pow_succ]
        rw [show EB * ((∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) ^ l *
            (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k)))) *
            ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ Ct)) * EC =
            EB * (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) ^ l *
            ((∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) *
            ((1 : Matrix α α ℂ) ⊗ₖ (Bt ⊗ₖ Ct))) * EC by simp only [Matrix.mul_assoc]]
        rw [hST, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [e]
      refine le_trans (opNorm_sum_le _ _) ?_
      calc ∑ k, opNorm (((p k : ℝ) : ℂ) • (EB *
            (∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix α α ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k))) ^ l *
            ((1 : Matrix α α ℂ) ⊗ₖ ((Bd k * Bt) ⊗ₖ (Cd k * Ct))) * EC))
          ≤ ∑ k, p k * γ := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            refine le_trans (opNorm_smul_le _ _) ?_
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 k)]
            apply mul_le_mul_of_nonneg_left _ (hp0 k)
            apply ih
            · exact le_trans (opNorm_mul_le _ _) (by
                have := opNorm_nonneg Bt
                nlinarith [hBn k, opNorm_nonneg (Bd k)])
            · exact le_trans (opNorm_mul_le _ _) (by
                have := opNorm_nonneg Ct
                nlinarith [hCn k, opNorm_nonneg (Cd k)])
        _ = γ := by rw [← Finset.sum_mul, hp1, one_mul]
  have h := gen l 1 1 opNorm_one_le opNorm_one_le
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one] at h
  exact h

end Power

section Win

variable {α β δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype δ]
  [DecidableEq δ]

lemma qf_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] (s : Finset κ) (M : κ → Matrix ι ι ℂ)
    (x : ι → ℂ) : qf (∑ k ∈ s, M k) x = ∑ k ∈ s, qf (M k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qf, cip]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qf_add, ih]

lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ m : ZMod 2, f m = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

lemma perk (Θ : Matrix α α ℂ) (B : ZMod 2 → Matrix β β ℂ) (C : ZMod 2 → Matrix δ δ ℂ)
    (hB : B 0 + B 1 = 1) (hC : C 0 + C 1 = 1) (N : ℝ) :
    ∑ m : ZMod 2, ((1 / 2 : ℝ) : ℂ) • (((N : ℂ)⁻¹ • (1 + sgn m • Θ))ᵀ ⊗ₖ (B m ⊗ₖ C m)) =
      ((1 / (4 * N) : ℝ) : ℂ) • (1 + Θᵀ ⊗ₖ ((B 0 - B 1) ⊗ₖ (1 : Matrix δ δ ℂ)) +
        Θᵀ ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ (C 0 - C 1)) +
        (1 : Matrix α α ℂ) ⊗ₖ ((B 0 - B 1) ⊗ₖ (C 0 - C 1))) := by
  have hB1 : B 1 = 1 - B 0 := by rw [← hB]; abel
  have hC1 : C 1 = 1 - C 0 := by rw [← hC]; abel
  rw [sum_zmod2, hB1, hC1]
  have s0 : sgn (0 : ZMod 2) = 1 := by simp [sgn]
  have s1 : sgn (1 : ZMod 2) = -1 := by simp [sgn]
  rw [s0, s1]
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one]
  rw [show (1 : Matrix (α × (β × δ)) (α × (β × δ)) ℂ) =
      (1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix β β ℂ) ⊗ₖ (1 : Matrix δ δ ℂ)) by
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]]
  ext ⟨a, i, j⟩ ⟨a', i', j'⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul]
  push_cast
  split_ifs <;> ring

lemma reTr_kraus {ρι : Type} [Fintype ρι] [DecidableEq ρι] {mm : ℕ}
    (E : Fin mm → Matrix ρι α ℂ) (Q : Matrix ρι ρι ℂ) (M : Matrix α α ℂ) :
    reTr (Q * QAlgorithms.krausApply E M) = ∑ j, qf (Mᵀ ⊗ₖ Q) (vecK (E j)) := by
  unfold reTr QAlgorithms.krausApply
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [trace_kraus]
  rfl

lemma qf_le_top {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (j0 : ι) (hj0 : ∀ j, hM.eigenvalues j ≤ hM.eigenvalues j0) (x : ι → ℂ) :
    qf M x ≤ hM.eigenvalues j0 * nsq x := by
  have he := spec_A hM
  calc qf M x = (cip x ((Umat hM * Matrix.diagonal (fun i => ((hM.eigenvalues i : ℝ) : ℂ)) *
        (Umat hM)ᴴ) *ᵥ x)).re := by unfold qf; rw [← he]
    _ = ∑ i, hM.eigenvalues i * Complex.normSq (((Umat hM)ᴴ *ᵥ x) i) := quad_diag_re _ _ _
    _ ≤ ∑ i, hM.eigenvalues j0 * Complex.normSq (((Umat hM)ᴴ *ᵥ x) i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hj0 i) (Complex.normSq_nonneg _))
    _ = hM.eigenvalues j0 * nsq x := by
        rw [← Finset.mul_sum, ← nsq_unitary (Umat hM) (U_mul_star hM) x]
        rfl

lemma herm_sum_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] (s : Finset κ) (r : κ → ℝ)
    (M : κ → Matrix ι ι ℂ) (hM : ∀ k, (M k)ᴴ = M k) :
    (∑ k ∈ s, ((r k : ℝ) : ℂ) • M k)ᴴ = ∑ k ∈ s, ((r k : ℝ) : ℂ) • M k := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.conjTranspose_smul, hM k]
  simp

lemma herm_kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) (hM : Mᴴ = M) (hN : Nᴴ = N) : (M ⊗ₖ N)ᴴ = M ⊗ₖ N := by
  rw [Matrix.conjTranspose_kronecker, hM, hN]

lemma povm_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (B0 B1 : Matrix ι ι ℂ)
    (h0 : B0.PosSemidef) (h1 : B1.PosSemidef) : (B0 - B1)ᴴ = B0 - B1 := by
  rw [Matrix.conjTranspose_sub, h0.1.eq, h1.1.eq]

lemma povm_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (B0 B1 : Matrix ι ι ℂ)
    (h0 : B0.PosSemidef) (h1 : B1.PosSemidef) (hs : B0 + B1 = 1) : opNorm (B0 - B1) ≤ 1 := by
  apply opNorm_le_one_of_qf (povm_herm B0 B1 h0 h1)
  intro x
  have e0 := psd_of_qf h0 x
  have e1 := psd_of_qf h1 x
  have es : qf B0 x + qf B1 x = nsq x := by rw [← qf_add, hs, qf_one]
  rw [qf_sub]
  rw [abs_le]
  constructor <;> linarith

end Win

end A4L11

open A4L4 A4L13 A4L11 QiOPoQ.Supplement in
/-- **Lemma 11** (arXiv:2608.18841v2, pp. 63–64). -/
theorem lemma11_main (ℓ : ℕ) {K : Type} [Fintype K] [DecidableEq K]
    (Θ : K → Matrix (F2V ℓ) (F2V ℓ) ℂ) (hΘ : IsPauliLikeFamily Θ)
    (p : K → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    UISecure (opFamilyScheme Θ p) ((1 / 2) * Real.sqrt ((2 : ℝ) ^ ℓ * colP p)) := by
  intro A hA
  obtain ⟨hΦ, hBp, hCp⟩ := hA
  obtain ⟨mm, E, hK, hΦE⟩ := hΦ
  obtain ⟨hΘh, -, hΘ2, hΘHS⟩ := hΘ
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (2 : ℝ) ^ ℓ := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hNdef]; positivity
  obtain ⟨Th, hTh⟩ : ∃ Th : K → Matrix (F2V ℓ) (F2V ℓ) ℂ, Th = fun k => (Θ k)ᵀ := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd : K → Matrix (Fin A.dB) (Fin A.dB) ℂ,
      Bd = fun k => A.B k 0 - A.B k 1 := ⟨_, rfl⟩
  obtain ⟨Cd, hCd⟩ : ∃ Cd : K → Matrix (Fin A.dC) (Fin A.dC) ℂ,
      Cd = fun k => A.C k 0 - A.C k 1 := ⟨_, rfl⟩
  have hThh : ∀ k, (Th k)ᴴ = Th k := by
    intro k
    rw [hTh]
    ext i j
    have h := congrFun (congrFun (hΘh k) i) j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at h ⊢
    rw [← h]
    simp
  have hTh2 : ∀ k, Th k * Th k = 1 := by
    intro k
    rw [hTh]
    simp only
    rw [← Matrix.transpose_mul, hΘ2 k, Matrix.transpose_one]
  have hHS : ∀ k k', ∑ a, ∑ a', star (Th k a a') * Th k' a a' =
      if k = k' then (N : ℂ) else 0 := by
    intro k k'
    have h := hΘHS k k'
    rw [hTh]
    simp only [Matrix.transpose_apply]
    have e : ∀ a a', star (Θ k a' a) = Θ k a a' := by
      intro a a'
      have := congrFun (congrFun (hΘh k) a) a'
      simp only [Matrix.conjTranspose_apply] at this
      exact this
    simp only [e]
    rw [hNdef]
    push_cast
    rw [← h, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
  have hBh : ∀ k, (Bd k)ᴴ = Bd k := fun k => by
    rw [hBd]; exact povm_herm _ _ ((hBp k).1 0) ((hBp k).1 1)
  have hCh : ∀ k, (Cd k)ᴴ = Cd k := fun k => by
    rw [hCd]; exact povm_herm _ _ ((hCp k).1 0) ((hCp k).1 1)
  have hBn : ∀ k, opNorm (Bd k) ≤ 1 := fun k => by
    rw [hBd]; exact povm_norm _ _ ((hBp k).1 0) ((hBp k).1 1) (hBp k).2
  have hCn : ∀ k, opNorm (Cd k) ≤ 1 := fun k => by
    rw [hCd]; exact povm_norm _ _ ((hCp k).1 0) ((hCp k).1 1) (hCp k).2
  obtain ⟨EB, hEB⟩ : ∃ EB : Matrix (F2V ℓ × (Fin A.dB × Fin A.dC)) (F2V ℓ × (Fin A.dB × Fin A.dC)) ℂ,
      EB = ∑ k, ((p k : ℝ) : ℂ) • (Th k ⊗ₖ (Bd k ⊗ₖ (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) :=
    ⟨_, rfl⟩
  obtain ⟨EC, hEC⟩ : ∃ EC : Matrix (F2V ℓ × (Fin A.dB × Fin A.dC)) (F2V ℓ × (Fin A.dB × Fin A.dC)) ℂ,
      EC = ∑ k, ((p k : ℝ) : ℂ) • (Th k ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ Cd k)) :=
    ⟨_, rfl⟩
  obtain ⟨EBC, hEBC⟩ : ∃ EBC : Matrix (F2V ℓ × (Fin A.dB × Fin A.dC))
      (F2V ℓ × (Fin A.dB × Fin A.dC)) ℂ,
      EBC = ∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k)) :=
    ⟨_, rfl⟩
  have hEBh : EB.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hEB]
    exact herm_sum_smul _ _ _ (fun k => herm_kron _ _ (hThh k)
      (herm_kron _ _ (hBh k) Matrix.conjTranspose_one))
  have hECh : EC.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hEC]
    exact herm_sum_smul _ _ _ (fun k => herm_kron _ _ (hThh k)
      (herm_kron _ _ Matrix.conjTranspose_one (hCh k)))
  have hEBCh : EBC.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hEBC]
    exact herm_sum_smul _ _ _ (fun k => herm_kron _ _ Matrix.conjTranspose_one
      (herm_kron _ _ (hBh k) (hCh k)))
  -- the four positivity conditions
  have hq : ∀ a c : ℝ, (a = 1 ∨ a = -1) → (c = 1 ∨ c = -1) → ∀ x,
      0 ≤ nsq x + a * qf EB x + c * qf EC x + (a * c) * qf EBC x := by
    intro a c ha hc x
    have e1 : qf EB x = ∑ k, p k * qf (Th k ⊗ₖ (Bd k ⊗ₖ (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) x := by
      rw [hEB, qf_sum]
      exact Finset.sum_congr rfl (fun k _ => qf_smul _ _ _)
    have e2 : qf EC x = ∑ k, p k * qf (Th k ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ Cd k)) x := by
      rw [hEC, qf_sum]
      exact Finset.sum_congr rfl (fun k _ => qf_smul _ _ _)
    have e3 : qf EBC x = ∑ k, p k * qf ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k)) x := by
      rw [hEBC, qf_sum]
      exact Finset.sum_congr rfl (fun k _ => qf_smul _ _ _)
    have e0 : nsq x = ∑ k, p k * nsq x := by rw [← Finset.sum_mul, hp1, one_mul]
    rw [e0, e1, e2, e3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg (fun k _ => ?_)
    have ht := term_nonneg (Th k) (hThh k) (hTh2 k) (A.B k 0) (A.B k 1) ((hBp k).1 0)
      ((hBp k).1 1) (hBp k).2 (A.C k 0) (A.C k 1) ((hCp k).1 0) ((hCp k).1 1) (hCp k).2 a c ha hc x
    rw [hBd, hCd]
    simp only
    have := mul_nonneg (hp0 k) ht
    linarith
  have h1 : ∀ x, 0 ≤ nsq x + qf EB x + qf EC x + qf EBC x := by
    intro x; have := hq 1 1 (Or.inl rfl) (Or.inl rfl) x; simpa using this
  have h2 : ∀ x, 0 ≤ nsq x + qf EB x - qf EC x - qf EBC x := by
    intro x; have := hq 1 (-1) (Or.inl rfl) (Or.inr rfl) x; simp at this; linarith
  have h3 : ∀ x, 0 ≤ nsq x - qf EB x + qf EC x - qf EBC x := by
    intro x; have := hq (-1) 1 (Or.inr rfl) (Or.inl rfl) x; simp at this; linarith
  have h4 : ∀ x, 0 ≤ nsq x - qf EB x - qf EC x + qf EBC x := by
    intro x; have := hq (-1) (-1) (Or.inr rfl) (Or.inr rfl) x; simp at this; linarith
  -- commutation relations
  have hcommB : ∀ Ct : Matrix (Fin A.dC) (Fin A.dC) ℂ,
      EB * ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ Ct)) =
      ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ Ct)) * EB := by
    intro Ct
    rw [hEB, Finset.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have hcommC : ∀ Bt : Matrix (Fin A.dB) (Fin A.dB) ℂ,
      ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) * EC =
      EC * ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) := by
    intro Bt
    rw [hEC, Finset.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = N * ∑ k, p k ^ 2 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγdef]; exact mul_nonneg hNpos.le (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have h0 : opNorm (EB * EC) ≤ γ := by
    rw [hEB, hEC, hγdef]
    exact overlap_bound Th Bd Cd p N hNpos.le hHS hCh
      (fun k => le_trans (kron_one_le _ _) (hBn k)) (fun k => le_trans (one_kron_le _) (hCn k))
  have hnorm : ∀ l : ℕ, opNorm (EB * EBC ^ l * EC) ≤ γ := by
    intro l
    rw [hEBC]
    exact power_bound EB EC Bd Cd p hp0 hp1 γ hγ0 hBn hCn hcommB hcommC h0 l
  -- the spectral bound
  have hmain : ∀ w, qf (EB + EC + EBC - 1) w ≤ 2 * Real.sqrt γ * nsq w := by
    intro w
    have hGh : (EB + EC + EBC - 1).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_add, hEBh.eq,
        hECh.eq, hEBCh.eq, Matrix.conjTranspose_one]
    by_cases hι : IsEmpty (F2V ℓ × (Fin A.dB × Fin A.dC))
    · have : qf (EB + EC + EBC - 1) w = 0 := by unfold qf cip; simp
      rw [this]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (nsq_nonneg _)
    rw [not_isEmpty_iff] at hι
    obtain ⟨j0, hj0⟩ := Finite.exists_max hGh.eigenvalues
    have hle := qf_le_top hGh j0 hj0 w
    by_cases hg : hGh.eigenvalues j0 ≤ 0
    · have : hGh.eigenvalues j0 * nsq w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg (nsq_nonneg w)
      have : 0 ≤ 2 * Real.sqrt γ * nsq w :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (nsq_nonneg _)
      linarith
    push Not at hg
    have hψ : (EB + EC + EBC - 1) *ᵥ (⇑(hGh.eigenvectorBasis j0) : _ → ℂ) =
        ((2 * (hGh.eigenvalues j0 / 2) : ℝ) : ℂ) • (⇑(hGh.eigenvectorBasis j0) : _ → ℂ) := by
      rw [hGh.mulVec_eigenvectorBasis j0]
      ext i
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    have hm := main_core EB EC EBC hEBh hECh hEBCh h1 h2 h3 h4 γ hγ0 hnorm
      (hGh.eigenvalues j0 / 2) (by linarith) _ (nsq_eigvec hGh j0) hψ
    have hsq : hGh.eigenvalues j0 / 2 ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le hm
    have : hGh.eigenvalues j0 * nsq w ≤ 2 * Real.sqrt γ * nsq w :=
      mul_le_mul_of_nonneg_right (by linarith) (nsq_nonneg w)
    linarith
  -- the winning probability as a quadratic form
  have hY : ((1 / (4 * N) : ℝ) : ℂ) • (1 + EB + EC + EBC) = ∑ k, ((p k : ℝ) : ℂ) •
      ∑ m : ZMod 2, ((1 / 2 : ℝ) : ℂ) • (((opFamilyScheme Θ p).enc k m)ᵀ ⊗ₖ (A.B k m ⊗ₖ A.C k m)) := by
    have henc : ∀ k m, (opFamilyScheme Θ p).enc k m = ((N : ℂ))⁻¹ • (1 + sgn m • Θ k) := by
      intro k m
      show ((2 : ℂ) ^ ℓ)⁻¹ • (1 + sgn m • Θ k) = _
      rw [hNdef]
      push_cast
      rfl
    simp only [henc]
    simp only [perk _ _ _ (hBp _).2 (hCp _).2 N]
    rw [hEB, hEC, hEBC, hTh, hBd, hCd]
    simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    have hp1c : ∑ k, ((p k : ℝ) : ℂ) = 1 := by
      rw [show ∑ k, ((p k : ℝ) : ℂ) = ((∑ k, p k : ℝ) : ℂ) by push_cast; rfl, hp1]
      simp
    congr 1
    · congr 1
      · congr 1
        · rw [← Finset.sum_smul, hp1c, one_smul]
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [smul_comm]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [smul_comm]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_comm]
  have hwin : uiWin (opFamilyScheme Θ p) A =
      ∑ j, qf (((1 / (4 * N) : ℝ) : ℂ) • (1 + EB + EC + EBC)) (vecK (E j)) := by
    rw [hY]
    unfold uiWin
    simp only [hΦE, reTr_kraus, qf_sum, qf_smul]
    show ∑ k, p k * ∑ m : ZMod 2, (1 / 2 : ℝ) * ∑ j, qf ((((opFamilyScheme Θ p).enc k m)ᵀ ⊗ₖ
        (A.B k m ⊗ₖ A.C k m))) (vecK (E j)) = _
    simp only [Finset.mul_sum]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
  rw [hwin]
  have hterm : ∀ j, qf (((1 / (4 * N) : ℝ) : ℂ) • (1 + EB + EC + EBC)) (vecK (E j)) ≤
      (1 / (4 * N)) * ((2 + 2 * Real.sqrt γ) * nsq (vecK (E j))) := by
    intro j
    rw [qf_smul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := hmain (vecK (E j))
    rw [qf_sub, qf_add, qf_add, qf_one] at h
    rw [qf_add, qf_add, qf_add, qf_one]
    linarith
  have hsum : ∑ j, nsq (vecK (E j)) = N := by
    rw [sum_nsq_vecK E hK, hNdef]
    simp [F2V]
  calc ∑ j, qf (((1 / (4 * N) : ℝ) : ℂ) • (1 + EB + EC + EBC)) (vecK (E j))
      ≤ ∑ j, (1 / (4 * N)) * ((2 + 2 * Real.sqrt γ) * nsq (vecK (E j))) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = (1 / (4 * N)) * ((2 + 2 * Real.sqrt γ) * N) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
    _ = 1 / 2 + 1 / 2 * Real.sqrt ((2 : ℝ) ^ ℓ * colP p) := by
        rw [hγdef, hNdef]
        unfold colP
        field_simp
        ring

lemma c1_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a

lemma c1_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases c1_zmod2_cases a with rfl | rfl <;> rcases c1_zmod2_cases b with rfl | rfl <;>
    simp [sgn, h11]

lemma c1_sgn_zero : sgn 0 = 1 := by
  simp [sgn]

lemma c1_sgn_one : sgn 1 = -1 := by
  simp [sgn]

lemma c1_ite_eq (a m : ZMod 2) (f : ℂ) :
    (if a = m then f else 0) = (1 + sgn a * sgn m) / 2 * f := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases c1_zmod2_cases a with rfl | rfl <;> rcases c1_zmod2_cases m with rfl | rfl <;>
    simp [sgn]

lemma c1_ip_add_left {M : ℕ} (x y t : F2V M) : ip (x + y) t = ip x t + ip y t := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma c1_ip_add_right {M : ℕ} (t x y : F2V M) : ip t (x + y) = ip t x + ip t y := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma c1_ip_comm {M : ℕ} (x y : F2V M) : ip x y = ip y x := by
  simp [ip, mul_comm]

lemma c1_add_self {M : ℕ} (x : F2V M) : x + x = 0 := by
  funext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (x i)

lemma c1_sub_eq_add {M : ℕ} (x y : F2V M) : x - y = x + y := by
  funext i
  simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

lemma c1_add_eq_zero_iff {M : ℕ} (x y : F2V M) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have : x + y + y = y := by rw [h, zero_add]
    rwa [add_assoc, c1_add_self, add_zero] at this
  · rintro rfl
    exact c1_add_self x

lemma c1_card_F2V (M : ℕ) : Fintype.card (F2V M) = 2 ^ M := by
  simp [F2V, ZMod.card]

lemma c1_sum_sgn {M : ℕ} (w : F2V M) :
    ∑ t : F2V M, sgn (ip w t) = if w = 0 then (2 : ℂ) ^ M else 0 := by
  classical
  split_ifs with hw
  · subst hw
    have h0 : ∀ t : F2V M, ip (0 : F2V M) t = 0 := fun t => by simp [ip]
    simp only [h0, sgn, if_true]
    simp [Finset.card_univ]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have hwi : w i = 1 := by
      rcases c1_zmod2_cases (w i) with h | h
      · exact absurd h hi
      · exact h
    have hwe : ip w (Pi.single i 1) = 1 := by
      simp [ip, Pi.single_apply, hwi]
    have hshift : ∀ t : F2V M, sgn (ip w (t + Pi.single i 1)) = - sgn (ip w t) := by
      intro t
      rw [c1_ip_add_right, c1_sgn_add, hwe, c1_sgn_one]
      ring
    have hS : ∑ t : F2V M, sgn (ip w t) = ∑ t : F2V M, sgn (ip w (t + Pi.single i 1)) :=
      (Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : F2V M)) (fun t => sgn (ip w t))).symm
    rw [Finset.sum_congr rfl (fun t _ => hshift t), Finset.sum_neg_distrib] at hS
    linear_combination (1 / 2 : ℂ) * hS

lemma c1_cosetState_apply {M : ℕ} (A : Finset (F2V M)) (s t x y : F2V M) :
    cosetState A s t x y =
      (if x + s ∈ A then (1 : ℂ) else 0) * (if y + s ∈ A then (1 : ℂ) else 0) *
        sgn (ip (x + y) t) / (A.card : ℂ) := by
  classical
  have hsgn_star : ∀ b : ZMod 2, star (sgn b) = sgn b := by
    intro b; unfold sgn; split_ifs <;> simp
  have hsq : ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) * ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) =
      (A.card : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hxy : ip (x + s) t + ip (y + s) t = ip (x + y) t := by
    rw [← c1_ip_add_left]
    congr 1
    calc x + s + (y + s) = x + y + (s + s) := by abel
      _ = x + y := by rw [c1_add_self, add_zero]
  have hstar : star ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) = ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) := by
    simp
  simp only [cosetState, ketbra, cosetVec, Matrix.of_apply, c1_sub_eq_add]
  split_ifs with h1 h2 h2
  · rw [star_div₀, hsgn_star, hstar, ← hxy, c1_sgn_add]
    rw [div_mul_div_comm, hsq]
    ring
  · simp
  · simp
  · simp

lemma c1_prod_sum {M : ℕ} (a b : ℂ) (g1 g2 h1 h2 : F2V M → ℂ) :
    ∑ st : F2V M × F2V M, (a * (g1 st.1 * h1 st.2) + b * (g2 st.1 * h2 st.2)) =
      a * ((∑ s, g1 s) * (∑ t, h1 t)) + b * ((∑ s, g2 s) * (∑ t, h2 t)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma c1_sum_ind {M : ℕ} (A : Finset (F2V M)) (x : F2V M) :
    ∑ s : F2V M, (if x + s ∈ A then (1 : ℂ) else 0) = (A.card : ℂ) := by
  have h := Equiv.sum_comp (Equiv.addLeft x) (fun s' => if s' ∈ A then (1 : ℂ) else 0)
  calc _ = ∑ i : F2V M, (if i ∈ A then (1 : ℂ) else 0) := h
    _ = (A.card : ℂ) := by simp

lemma c1_sum_sgn_ind {M : ℕ} (A : Finset (F2V M)) (v x : F2V M) (hvA : ∀ a ∈ A, ip a v = 0) :
    ∑ s : F2V M, sgn (ip v s) * (if x + s ∈ A then (1 : ℂ) else 0) =
      sgn (ip v x) * (A.card : ℂ) := by
  classical
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  have hpt : ∀ s' : F2V M, sgn (ip v (Equiv.addLeft x s')) *
      (if x + Equiv.addLeft x s' ∈ A then (1 : ℂ) else 0) =
        sgn (ip v x) * (if s' ∈ A then (1 : ℂ) else 0) := by
    intro s'
    have hxx : x + (x + s') = s' := by rw [← add_assoc, c1_add_self, zero_add]
    simp only [Equiv.coe_addLeft, hxx]
    split_ifs with h
    · rw [c1_ip_add_right, c1_sgn_add, c1_ip_comm v s', hvA s' h, c1_sgn_zero]
      ring
    · simp
  rw [Finset.sum_congr rfl (fun s' _ => hpt s'), ← Finset.mul_sum]
  congr 1
  simp

/-- Entry formula for the conditioned ciphertext. -/
lemma c1_cipherGiven_apply (n : ℕ) (u v : F2V (2 * n)) (hu : u ≠ 0)
    (m : ZMod 2) (A : Finset (F2V (2 * n))) (hA0 : (0 : F2V (2 * n)) ∈ A)
    (hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) (huA : u ∈ A) (hvA : ∀ a ∈ A, ip a v = 0)
    (x y : F2V (2 * n)) :
    cosetCipherGiven n u v m A x y =
      ((2 : ℂ) ^ (2 * n))⁻¹ * ((if x = y then 1 else 0) +
        sgn m * ((if y = x + u then 1 else 0) * sgn (ip v x))) := by
  classical
  have hcardA : (A.card : ℂ) ≠ 0 := by
    have : 0 < A.card := Finset.card_pos.mpr ⟨0, hA0⟩
    exact_mod_cast this.ne'
  -- the sum over the filtered set
  have hsum : ∑ st ∈ Finset.univ.filter
        (fun st : F2V (2 * n) × F2V (2 * n) => ip u st.2 + ip v st.1 = m),
          cosetState A st.1 st.2 x y =
      (1 / 2) * ((∑ s : F2V (2 * n), (if x + s ∈ A then (1 : ℂ) else 0) *
            (if y + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ)) *
          (∑ t : F2V (2 * n), sgn (ip (x + y) t))) +
        (sgn m / 2) * ((∑ s : F2V (2 * n), sgn (ip v s) * ((if x + s ∈ A then (1 : ℂ) else 0) *
            (if y + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ))) *
          (∑ t : F2V (2 * n), sgn (ip (u + (x + y)) t))) := by
    rw [Finset.sum_filter, ← c1_prod_sum]
    refine Finset.sum_congr rfl (fun st _ => ?_)
    rw [c1_ite_eq, c1_cosetState_apply]
    simp only [c1_ip_add_left, c1_sgn_add]
    ring
  have hcount : ((Finset.univ.filter
        (fun st : F2V (2 * n) × F2V (2 * n) => ip u st.2 + ip v st.1 = m)).card : ℂ) =
      (2 : ℂ) ^ (2 * n) * (2 : ℂ) ^ (2 * n) / 2 := by
    rw [Finset.natCast_card_filter]
    have h1 : ∑ st : F2V (2 * n) × F2V (2 * n),
        (if ip u st.2 + ip v st.1 = m then (1 : ℂ) else 0) =
          (1 / 2) * ((∑ s : F2V (2 * n), (1 : ℂ)) * (∑ t : F2V (2 * n), (1 : ℂ))) +
            (sgn m / 2) * ((∑ s : F2V (2 * n), sgn (ip v s)) *
              (∑ t : F2V (2 * n), sgn (ip u t))) := by
      rw [← c1_prod_sum]
      refine Finset.sum_congr rfl (fun st _ => ?_)
      rw [c1_ite_eq, c1_sgn_add]
      beta_reduce
      ring
    rw [h1, c1_sum_sgn u, if_neg hu]
    simp [Finset.card_univ]
    ring
  simp only [cosetCipherGiven, mavg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hsum, hcount, c1_sum_sgn, c1_sum_sgn]
  by_cases hxy : x = y
  · subst hxy
    have hu' : ¬ (u + (x + x) = 0) := by rw [c1_add_self, add_zero]; exact hu
    have hxu : ¬ (x = x + u) := by
      intro h
      apply hu
      have : x + x = x + (x + u) := by rw [← h]
      rw [c1_add_self, ← add_assoc, c1_add_self, zero_add] at this
      exact this.symm
    rw [if_pos (c1_add_self x), if_neg hu', if_pos rfl, if_neg hxu]
    have hg1 : ∑ s : F2V (2 * n), (if x + s ∈ A then (1 : ℂ) else 0) *
        (if x + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ) = 1 := by
      have : ∀ s : F2V (2 * n), (if x + s ∈ A then (1 : ℂ) else 0) *
          (if x + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ) =
            (if x + s ∈ A then (1 : ℂ) else 0) * (A.card : ℂ)⁻¹ := by
        intro s; split_ifs <;> simp [div_eq_mul_inv]
      rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.sum_mul, c1_sum_ind,
        mul_inv_cancel₀ hcardA]
    rw [hg1]
    field_simp
    ring
  · by_cases hyu : y = x + u
    · subst hyu
      have h1 : ¬ (x + (x + u) = 0) := by
        have e : x + (x + u) = (x + x) + u := by abel
        rw [e, c1_add_self, zero_add]; exact hu
      have h2 : u + (x + (x + u)) = 0 := by
        have e : u + (x + (x + u)) = (x + x) + (u + u) := by abel
        rw [e, c1_add_self, c1_add_self, add_zero]
      rw [if_neg h1, if_pos h2, if_neg hxy, if_pos rfl]
      have hind : ∀ s : F2V (2 * n), (x + u + s ∈ A) ↔ (x + s ∈ A) := by
        intro s
        constructor
        · intro h
          have := hAadd _ h _ huA
          have e : x + u + s + u = x + s := by
            calc x + u + s + u = x + s + (u + u) := by abel
              _ = x + s := by rw [c1_add_self, add_zero]
          rwa [e] at this
        · intro h
          have := hAadd _ h _ huA
          have e : x + s + u = x + u + s := by abel
          rwa [e] at this
      have hg2 : ∑ s : F2V (2 * n), sgn (ip v s) * ((if x + s ∈ A then (1 : ℂ) else 0) *
          (if x + u + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ)) = sgn (ip v x) := by
        have : ∀ s : F2V (2 * n), sgn (ip v s) * ((if x + s ∈ A then (1 : ℂ) else 0) *
            (if x + u + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ)) =
              sgn (ip v s) * (if x + s ∈ A then (1 : ℂ) else 0) * (A.card : ℂ)⁻¹ := by
          intro s
          rw [if_congr (hind s) rfl rfl]
          split_ifs <;> simp [div_eq_mul_inv]
        rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.sum_mul, c1_sum_sgn_ind A v x hvA,
          mul_assoc, mul_inv_cancel₀ hcardA, mul_one]
      rw [hg2]
      field_simp
      ring
    · have h1 : ¬ (x + y = 0) := by rw [c1_add_eq_zero_iff]; exact hxy
      have h2 : ¬ (u + (x + y) = 0) := by
        intro h
        apply hyu
        have e : u + (x + y) = (x + u) + y := by abel
        rw [e, c1_add_eq_zero_iff] at h
        exact h.symm
      rw [if_neg h1, if_neg h2, if_neg hxy, if_neg hyu]
      simp

lemma c1_compatible_nonempty (n : ℕ) (u v : F2V (2 * n)) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ip u v = 0) : (compatible n u v).Nonempty := by
  classical
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (funext (fun i => Fin.elim0 i)) hu
    · exact h
  let f : F2V (2 * n) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ip x v
      map_add' := fun x y => c1_ip_add_left x y v
      map_smul' := fun c x => by simp [ip, Finset.mul_sum, mul_assoc] }
  have hf : ∀ x, f x = ip x v := fun x => rfl
  have huH : u ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf]; exact huv
  have hrange : LinearMap.range f = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have hvi : v i = 1 := by
      rcases c1_zmod2_cases (v i) with h | h
      · exact absurd h hi
      · exact h
    rw [eq_top_iff]
    intro c _
    refine ⟨c • Pi.single i 1, ?_⟩
    rw [map_smul, hf]
    simp [ip, Pi.single_apply, hvi]
  have hfrankH : Module.finrank (ZMod 2) (LinearMap.ker f) = 2 * n - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, Module.finrank_self] at h1
    have h2 : Module.finrank (ZMod 2) (F2V (2 * n)) = 2 * n := by simp [F2V]
    omega
  have hchain : ∀ k, 1 ≤ k → k ≤ 2 * n - 1 → ∃ W : Submodule (ZMod 2) (F2V (2 * n)),
      W ≤ LinearMap.ker f ∧ u ∈ W ∧ Module.finrank (ZMod 2) W = k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hk2
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · refine ⟨Submodule.span (ZMod 2) {u}, ?_, Submodule.mem_span_singleton_self u,
          finrank_span_singleton hu⟩
        rw [Submodule.span_le]
        simpa using huH
      · obtain ⟨W, hWH, huW, hWk⟩ := ih hkpos (by omega)
        have hlt : W < LinearMap.ker f := by
          refine lt_of_le_of_ne hWH ?_
          intro hEq
          rw [hEq, hfrankH] at hWk
          omega
        obtain ⟨x, hxH, hxW⟩ := SetLike.exists_of_lt hlt
        refine ⟨W ⊔ Submodule.span (ZMod 2) {x}, sup_le hWH ?_, Submodule.mem_sup_left huW, ?_⟩
        · rw [Submodule.span_le]
          simpa using hxH
        · rw [Submodule.finrank_sup_span_singleton hxW, hWk]
  obtain ⟨W, hWH, huW, hWn⟩ := hchain n hn (by omega)
  refine ⟨Finset.univ.filter (· ∈ W), ?_⟩
  rw [compatible, Finset.mem_filter, subspacesDim, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [W.zero_mem]
  · intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    exact W.add_mem hx hy
  · rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hWn]
  · simpa using huW
  · simp only [perpF, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    have ha' : a ∈ W := by simpa using ha
    have := hWH ha'
    rwa [LinearMap.mem_ker, hf] at this

theorem claim1_main (n : ℕ) (k : CosetKey n) (m : ZMod 2) :
    (cosetUE n).enc k m =
        ((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)) ∧
      ∀ A ∈ compatible n k.1.1 k.1.2, cosetCipherGiven n k.1.1 k.1.2 m A =
        ((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)) := by
  classical
  have hu : k.1.1 ≠ 0 := k.2.1
  have hv : k.1.2 ≠ 0 := k.2.2.1
  have huv : ip k.1.1 k.1.2 = 0 := k.2.2.2
  have hgiven : ∀ A ∈ compatible n k.1.1 k.1.2, cosetCipherGiven n k.1.1 k.1.2 m A =
      ((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)) := by
    intro A hA
    rw [compatible, Finset.mem_filter, subspacesDim, Finset.mem_filter] at hA
    obtain ⟨⟨_, ⟨h0, hadd⟩, _⟩, huA, hvA⟩ := hA
    have hvA' : ∀ a ∈ A, ip a k.1.2 = 0 := by
      simp only [perpF, Finset.mem_filter] at hvA
      exact hvA.2
    ext x y
    rw [c1_cipherGiven_apply n _ _ hu m A h0 hadd huA hvA' x y]
    have key : (if y = x + k.1.1 then (1 : ℂ) else 0) * sgn (ip k.1.2 x) =
        (if x = y + k.1.1 then (1 : ℂ) else 0) * sgn (ip k.1.2 y) := by
      by_cases h : y = x + k.1.1
      · have h' : x = y + k.1.1 := by rw [h, add_assoc, c1_add_self, add_zero]
        rw [if_pos h, if_pos h', h, c1_ip_add_right, c1_sgn_add, c1_ip_comm k.1.2 k.1.1, huv,
          c1_sgn_zero, mul_one]
      · have h' : ¬ x = y + k.1.1 := by
          intro h'
          apply h
          rw [h', add_assoc, c1_add_self, add_zero]
        rw [if_neg h, if_neg h']
        simp
    rw [key]
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliX, pauliZ,
      Matrix.mul_diagonal]
  refine ⟨?_, hgiven⟩
  show mavg (compatible n k.1.1 k.1.2) (cosetCipherGiven n k.1.1 k.1.2 m) = _
  rw [mavg, Finset.sum_congr rfl hgiven, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (c1_compatible_nonempty n _ _ hu hv huv))


namespace A4C2

open A4L4 A4L13 A4L11

lemma theta_apply {M : ℕ} (u v : F2V M) (y x : F2V M) :
    (pauliX u * pauliZ v) y x = if y = x + u then sgn (ip v x) else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [pauliX, pauliZ, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases c1_zmod2_cases a with rfl | rfl <;> simp [sgn]

lemma star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases c1_zmod2_cases a with rfl | rfl <;> simp [sgn]

lemma add_comm_iff {M : ℕ} (x y u : F2V M) : x = y + u ↔ y = x + u := by
  constructor
  · intro h; rw [h, add_assoc, c1_add_self, add_zero]
  · intro h; rw [h, add_assoc, c1_add_self, add_zero]

lemma theta_pauli (n : ℕ) :
    IsPauliLikeFamily (fun k : CosetKey n => pauliX k.1.1 * pauliZ k.1.2) := by
  classical
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k k' => ?_⟩
  · -- Hermitian
    obtain ⟨⟨u, v⟩, hu, hv, huv⟩ := k
    ext y x
    simp only [Matrix.conjTranspose_apply, theta_apply]
    by_cases h : y = x + u
    · have h' : x = y + u := (add_comm_iff x y u).mpr h
      rw [if_pos h', if_pos h, star_sgn, h, c1_ip_add_right, c1_sgn_add, c1_ip_comm v u]
      try simp only at huv
      rw [huv, c1_sgn_zero, mul_one]
    · have h' : ¬ x = y + u := fun h2 => h ((add_comm_iff x y u).mp h2)
      rw [if_neg h', if_neg h, star_zero]
  · -- trace zero
    obtain ⟨⟨u, v⟩, hu, hv, huv⟩ := k
    simp only [Matrix.trace, Matrix.diag, theta_apply]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h
    apply hu
    have h3 : x + u = x + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h3
  · -- square
    obtain ⟨⟨u, v⟩, hu, hv, huv⟩ := k
    try simp only at huv
    ext y x
    rw [Matrix.mul_apply]
    simp only [theta_apply]
    rw [Finset.sum_eq_single (x + u)]
    · rw [if_pos rfl]
      rw [c1_ip_add_right, c1_sgn_add, c1_ip_comm v u, huv, c1_sgn_zero, mul_one]
      by_cases h : y = x
      · rw [h, if_pos (by rw [add_assoc, c1_add_self, add_zero]), sgn_sq, Matrix.one_apply_eq]
      · rw [if_neg (by rw [add_assoc, c1_add_self, add_zero]; exact h), zero_mul,
          Matrix.one_apply_ne h]
    · intro z _ hz
      rw [if_neg hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Hilbert–Schmidt orthogonality
    obtain ⟨⟨u, v⟩, hu, hv, huv⟩ := k
    obtain ⟨⟨u', v'⟩, hu', hv', huv'⟩ := k'
    try simp only at huv huv'
    have e0 : ∀ x : F2V (2 * n), ((pauliX u * pauliZ v) * (pauliX u' * pauliZ v')) x x =
        ∑ z, (if x = z + u then sgn (ip v z) else 0) * (if z = x + u' then sgn (ip v' x) else 0) := by
      intro x
      rw [Matrix.mul_apply]
      simp only [theta_apply]
    simp only [Matrix.trace, Matrix.diag]
    simp only [e0]
    have hinner : ∀ x : F2V (2 * n), ∑ z, (if x = z + u then sgn (ip v z) else 0) *
        (if z = x + u' then sgn (ip v' x) else 0) =
        if x = x + u' + u then sgn (ip v (x + u')) * sgn (ip v' x) else 0 := by
      intro x
      rw [Finset.sum_eq_single (x + u')]
      · rw [if_pos rfl, ite_mul, zero_mul]
      · intro z _ hz
        rw [if_neg hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hinner]
    by_cases huu : u = u'
    · subst huu
      have hx : ∀ x : F2V (2 * n), x = x + u + u := by
        intro x; rw [add_assoc, c1_add_self, add_zero]
      rw [Finset.sum_congr rfl (fun x _ => if_pos (hx x))]
      have e : ∀ x : F2V (2 * n), sgn (ip v (x + u)) * sgn (ip v' x) = sgn (ip (v + v') x) := by
        intro x
        rw [c1_ip_add_right, c1_sgn_add, c1_ip_comm v u, huv, c1_sgn_zero, mul_one,
          c1_ip_add_left, c1_sgn_add]
      rw [Finset.sum_congr rfl (fun x _ => e x)]
      rw [c1_sum_sgn]
      by_cases hvv : v = v'
      · subst hvv
        rw [if_pos (c1_add_self v)]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      · rw [if_neg (fun h => hvv ((c1_add_eq_zero_iff v v').mp h)), if_neg]
        intro h
        apply hvv
        have := congrArg (fun k : CosetKey n => k.1.2) h
        simpa using this
    · rw [if_neg]
      · apply Finset.sum_eq_zero
        intro x _
        rw [if_neg]
        intro h
        apply huu
        have h3 : x + (u' + u) = x + 0 := by rw [add_zero, ← add_assoc]; exact h.symm
        exact ((c1_add_eq_zero_iff u' u).mp (add_left_cancel h3)).symm
      · intro h
        apply huu
        have := congrArg (fun k : CosetKey n => k.1.1) h
        simpa using this

lemma count_ker {M : ℕ} (hM : 1 ≤ M) (u : F2V M) (hu : u ≠ 0) :
    (∑ v : F2V M, (if ip u v = 0 then (1 : ℝ) else 0)) = (2 : ℝ) ^ (M - 1) := by
  have h := c1_sum_sgn u
  rw [if_neg hu] at h
  have hc : ((∑ v : F2V M, (if ip u v = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((2 : ℝ) ^ (M - 1) : ℝ) := by
    push_cast
    have e : ∀ v : F2V M, (if ip u v = 0 then (1 : ℂ) else 0) = (1 + sgn (ip u v)) / 2 := by
      intro v
      have := c1_ite_eq (ip u v) 0 1
      rw [this, c1_sgn_zero]
      ring
    have e2 : ∀ v : F2V M, ((if ip u v = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) =
        (if ip u v = 0 then (1 : ℂ) else 0) := by
      intro v; split_ifs <;> simp
    simp only [e2, e]
    rw [← Finset.sum_div, Finset.sum_add_distrib, h, add_zero, Finset.sum_const, Finset.card_univ,
      c1_card_F2V]
    simp only [nsmul_eq_mul, mul_one]
    push_cast
    have : (2 : ℂ) ^ M = 2 * 2 ^ (M - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this]
    ring
  exact_mod_cast hc

lemma card_key (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (CosetKey n) : ℝ) = ((2 : ℝ) ^ (2 * n) - 1) * ((2 : ℝ) ^ (2 * n - 1) - 1) := by
  classical
  rw [show Fintype.card (CosetKey n) = Fintype.card {k : F2V (2 * n) × F2V (2 * n) //
      k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ ip k.1 k.2 = 0} from Fintype.card_congr (Equiv.refl _),
    Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  have hin : ∀ u : F2V (2 * n), (∑ v : F2V (2 * n),
      (if u ≠ 0 ∧ v ≠ 0 ∧ ip u v = 0 then (1 : ℝ) else 0)) =
      if u = 0 then 0 else (2 : ℝ) ^ (2 * n - 1) - 1 := by
    intro u
    by_cases hu : u = 0
    · rw [if_pos hu]
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg]
      intro h; exact h.1 hu
    · rw [if_neg hu]
      have hk := count_ker (by omega) u hu
      have e : ∀ v : F2V (2 * n), (if u ≠ 0 ∧ v ≠ 0 ∧ ip u v = 0 then (1 : ℝ) else 0) =
          (if ip u v = 0 then (1 : ℝ) else 0) - (if v = 0 then (1 : ℝ) else 0) := by
        intro v
        by_cases hv : v = 0
        · subst hv
          have : ip u (0 : F2V (2 * n)) = 0 := by simp [ip]
          simp [this]
        · simp [hu, hv]
      simp only [e]
      rw [Finset.sum_sub_distrib, hk, Finset.sum_ite_eq']
      simp
  simp only [hin]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
  have hcnt : (Finset.univ.filter (fun u : F2V (2 * n) => ¬ u = 0)).card = 2 ^ (2 * n) - 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F2V (2 * n))))
      (fun u => u = 0)
    rw [Finset.card_univ, c1_card_F2V] at h1
    have h2 : (Finset.univ.filter (fun u : F2V (2 * n) => u = 0)).card = 1 := by
      rw [Finset.card_eq_one]
      exact ⟨0, by ext x; simp⟩
    omega
  rw [hcnt, nsmul_eq_mul]
  have : (1 : ℕ) ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
  push_cast [this]
  ring

end A4C2

open A4L4 A4L13 A4L11 A4C2 in
/-- **Corollary 2** (arXiv:2608.18841v2): Coset-UE is `ϵ_{DCMOE,n}`-unclonable-indistinguishable. -/
theorem corollary2_main (n : ℕ) (hn : 1 ≤ n) : UISecure (cosetUE n) (epsDCMOE n) := by
  intro A hA
  have hcard := card_key n hn
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcpos : (0 : ℝ) < Fintype.card (CosetKey n) := by
    rw [hcard]; apply mul_pos <;> linarith
  obtain ⟨p, hpdef⟩ : ∃ p : CosetKey n → ℝ, p = fun _ => 1 / (Fintype.card (CosetKey n) : ℝ) :=
    ⟨_, rfl⟩
  have hp0 : ∀ k, 0 ≤ p k := fun k => by rw [hpdef]; positivity
  have hp1 : ∑ k, p k = 1 := by
    rw [hpdef]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have heq : uiWin (cosetUE n) A =
      uiWin (opFamilyScheme (fun k : CosetKey n => pauliX k.1.1 * pauliZ k.1.2) p) A := by
    unfold uiWin
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hkey : (cosetUE n).key k =
        (opFamilyScheme (fun k : CosetKey n => pauliX k.1.1 * pauliZ k.1.2) p).key k := by
      show 1 / (Fintype.card (CosetKey n) : ℝ) = p k
      rw [hpdef]
    rw [hkey]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [(claim1_main n k m).1]
    rfl
  rw [heq]
  have h := lemma11_main (2 * n) (fun k : CosetKey n => pauliX k.1.1 * pauliZ k.1.2)
    (theta_pauli n) p hp0 hp1 A hA
  refine le_trans h (le_of_eq ?_)
  have hcol : colP p = 1 / (Fintype.card (CosetKey n) : ℝ) := by
    unfold colP
    rw [hpdef]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hcol, hcard]
  unfold epsDCMOE
  congr 2
  field_simp


namespace A4T20

open A4C2

variable {M : ℕ}

/-- A transvection `x ↦ x + ⟨b, x⟩ a`. -/
def tv (a b : F2V M) (x : F2V M) : F2V M := x + ip b x • a

lemma ip_smul_right (b : F2V M) (c : ZMod 2) (a : F2V M) : ip b (c • a) = c * ip b a := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma ip_smul_left (c : ZMod 2) (a b : F2V M) : ip (c • a) b = c * ip a b := by
  rw [c1_ip_comm, ip_smul_right, c1_ip_comm]

lemma two_zmod (c : ZMod 2) : c + c = 0 := by
  rcases c1_zmod2_cases c with rfl | rfl <;> decide

lemma tv_tv (a b : F2V M) (hab : ip a b = 0) (x : F2V M) : tv a b (tv a b x) = x := by
  unfold tv
  rw [c1_ip_add_right, ip_smul_right, c1_ip_comm b a, hab, mul_zero, add_zero, add_assoc,
    ← add_smul, two_zmod, zero_smul, add_zero]

lemma ip_tv (a b x y : F2V M) : ip (tv a b x) y = ip x (tv b a y) := by
  unfold tv
  rw [c1_ip_add_left, c1_ip_add_right, ip_smul_left, ip_smul_right, c1_ip_comm x b]
  ring

lemma tv_add (a b x y : F2V M) : tv a b (x + y) = tv a b x + tv a b y := by
  unfold tv
  rw [c1_ip_add_right, add_smul]
  abel

lemma tv_injective (a b : F2V M) (hab : ip a b = 0) : Function.Injective (tv a b) := by
  intro x y h
  have := congrArg (tv a b) h
  rwa [tv_tv a b hab, tv_tv a b hab] at this

lemma exists_b (x y : F2V M) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ b : F2V M, ip b x = 1 ∧ ip b y = 1 := by
  classical
  have hsingle : ∀ (i : Fin M) (z : F2V M), ip (Pi.single i 1) z = z i := by
    intro i z
    unfold ip
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  have hi1 : x i = 1 := by rcases c1_zmod2_cases (x i) with h | h; exact absurd h hi; exact h
  have hj1 : y j = 1 := by rcases c1_zmod2_cases (y j) with h | h; exact absurd h hj; exact h
  by_cases hyi : y i = 1
  · exact ⟨Pi.single i 1, by rw [hsingle, hi1], by rw [hsingle, hyi]⟩
  by_cases hxj : x j = 1
  · exact ⟨Pi.single j 1, by rw [hsingle, hxj], by rw [hsingle, hj1]⟩
  have hyi0 : y i = 0 := by rcases c1_zmod2_cases (y i) with h | h; exact h; exact absurd h hyi
  have hxj0 : x j = 0 := by rcases c1_zmod2_cases (x j) with h | h; exact h; exact absurd h hxj
  refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
  · rw [c1_ip_add_left, hsingle, hsingle, hi1, hxj0, add_zero]
  · rw [c1_ip_add_left, hsingle, hsingle, hyi0, hj1, zero_add]

lemma tv_zero (a b : F2V M) : tv a b 0 = 0 := by
  unfold tv
  have : ip b (0 : F2V M) = 0 := by simp [ip]
  rw [this, zero_smul, add_zero]

lemma image_compat {n : ℕ} (a b u v : F2V (2 * n)) (hab : ip a b = 0) (A : Finset (F2V (2 * n)))
    (hA : A ∈ compatible n u v) : A.image (tv a b) ∈ compatible n (tv a b u) (tv b a v) := by
  classical
  unfold compatible subspacesDim at hA ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  obtain ⟨⟨⟨h0, hadd⟩, hcard⟩, hu, hv⟩ := hA
  have hba : ip b a = 0 := by rw [c1_ip_comm]; exact hab
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨0, h0, tv_zero a b⟩
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨x' + y', hadd x' hx' y' hy', tv_add a b x' y'⟩
  · rw [Finset.card_image_of_injective _ (tv_injective a b hab), hcard]
  · exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  · unfold perpF at hv ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro a' ha'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
    rw [ip_tv, tv_tv b a hba]
    exact hv x hx

lemma card_compat_eq {n : ℕ} (a b u v : F2V (2 * n)) (hab : ip a b = 0) :
    (compatible n u v).card = (compatible n (tv a b u) (tv b a v)).card := by
  classical
  have hba : ip b a = 0 := by rw [c1_ip_comm]; exact hab
  refine Finset.card_bij' (fun A _ => A.image (tv a b)) (fun A _ => A.image (tv a b))
    (fun A hA => image_compat a b u v hab A hA) ?_ ?_ ?_
  · intro A hA
    have h := image_compat a b (tv a b u) (tv b a v) hab A hA
    rwa [tv_tv a b hab, tv_tv b a hba] at h
  · intro A _
    rw [Finset.image_image]
    have : tv a b ∘ tv a b = id := funext (fun x => tv_tv a b hab x)
    rw [this, Finset.image_id]
  · intro A _
    rw [Finset.image_image]
    have : tv a b ∘ tv a b = id := funext (fun x => tv_tv a b hab x)
    rw [this, Finset.image_id]

lemma tv_ne_zero (a b : F2V M) (hab : ip a b = 0) (x : F2V M) (hx : x ≠ 0) : tv a b x ≠ 0 := by
  intro h
  apply hx
  have := congrArg (tv a b) h
  rwa [tv_tv a b hab, tv_zero] at this

lemma compat_card_const (n : ℕ) (k k' : CosetKey n) :
    (compatible n k.1.1 k.1.2).card = (compatible n k'.1.1 k'.1.2).card := by
  obtain ⟨⟨u, v⟩, hu, hv, huv⟩ := k
  obtain ⟨⟨u', v'⟩, hu', hv', huv'⟩ := k'
  simp only at hu hv huv hu' hv' huv' ⊢
  -- Step A: move `u` to `u'`
  obtain ⟨v1, hv1, hv1ne, hcA⟩ : ∃ v1 : F2V (2 * n), ip u' v1 = 0 ∧ v1 ≠ 0 ∧
      (compatible n u v).card = (compatible n u' v1).card := by
    by_cases huu : u = u'
    · exact ⟨v, huu ▸ huv, hv, by rw [huu]⟩
    · obtain ⟨b, hb1, hb2⟩ := exists_b u u' hu hu'
      have hab : ip (u + u') b = 0 := by
        rw [c1_ip_comm, c1_ip_add_right, hb1, hb2]; decide
      have hτu : tv (u + u') b u = u' := by
        unfold tv
        rw [hb1, one_smul, ← add_assoc, c1_add_self, zero_add]
      refine ⟨tv b (u + u') v, ?_, ?_, ?_⟩
      · have h := ip_tv (u + u') b u (tv b (u + u') v)
        rw [hτu, tv_tv b (u + u') (by rw [c1_ip_comm]; exact hab)] at h
        rw [h]
        exact huv
      · exact tv_ne_zero b (u + u') (by rw [c1_ip_comm]; exact hab) v hv
      · rw [card_compat_eq (u + u') b u v hab, hτu]
  -- Step B: move `v1` to `v'` keeping `u'`
  rw [hcA]
  by_cases hvv : v1 = v'
  · rw [hvv]
  obtain ⟨a, ha1, ha2⟩ := exists_b v1 v' hv1ne hv'
  have hab : ip a (v1 + v') = 0 := by rw [c1_ip_add_right, ha1, ha2]; decide
  have hτu : tv a (v1 + v') u' = u' := by
    unfold tv
    rw [c1_ip_comm, c1_ip_add_right, hv1, huv', add_zero, zero_smul, add_zero]
  have hτv : tv (v1 + v') a v1 = v' := by
    unfold tv
    rw [ha1, one_smul, ← add_assoc, c1_add_self, zero_add]
  rw [card_compat_eq a (v1 + v') u' v1 hab, hτu, hτv]

lemma char_sum_sub (A : Finset (F2V M)) (hA : IsSubspaceF A) (y : F2V M) :
    ∑ a ∈ A, sgn (ip a y) = if y ∈ perpF A then (A.card : ℂ) else 0 := by
  classical
  obtain ⟨h0, hadd⟩ := hA
  split_ifs with hy
  · unfold perpF at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Finset.sum_congr rfl (fun a ha => by rw [hy a ha, c1_sgn_zero]), Finset.sum_const,
      nsmul_eq_mul, mul_one]
  · unfold perpF at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hy
    obtain ⟨a0, ha0, hne⟩ := hy
    have h1 : ip a0 y = 1 := by
      rcases c1_zmod2_cases (ip a0 y) with h | h; exact absurd h hne; exact h
    have hS : ∑ a ∈ A, sgn (ip a y) = ∑ a ∈ A, sgn (ip (a + a0) y) := by
      refine Finset.sum_nbij' (fun a => a + a0) (fun a => a + a0) ?_ ?_ ?_ ?_ ?_
      · intro a ha; exact hadd a ha a0 ha0
      · intro a ha; exact hadd a ha a0 ha0
      · intro a _; rw [add_assoc, c1_add_self, add_zero]
      · intro a _; rw [add_assoc, c1_add_self, add_zero]
      · intro a _; rw [add_assoc, c1_add_self, add_zero]
    have hneg : ∀ a, sgn (ip (a + a0) y) = - sgn (ip a y) := by
      intro a; rw [c1_ip_add_left, c1_sgn_add, h1, c1_sgn_one]; ring
    rw [Finset.sum_congr rfl (fun a _ => hneg a), Finset.sum_neg_distrib] at hS
    linear_combination (1 / 2 : ℂ) * hS

lemma card_perp {n : ℕ} (A : Finset (F2V (2 * n))) (hA : A ∈ subspacesDim (2 * n) n) :
    (perpF A).card = 2 ^ n := by
  classical
  unfold subspacesDim at hA
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨hsub, hcard⟩ := hA
  have h0 : (0 : F2V (2 * n)) ∈ A := hsub.1
  have key : ∑ y : F2V (2 * n), ∑ a ∈ A, sgn (ip a y) = (2 : ℂ) ^ (2 * n) := by
    rw [Finset.sum_comm]
    simp only [c1_sum_sgn]
    rw [Finset.sum_ite_eq' A 0 (fun _ => (2 : ℂ) ^ (2 * n)), if_pos h0]
  simp only [char_sum_sub A hsub] at key
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
    at key
  have hfilt : (Finset.univ.filter (fun y => y ∈ perpF A)) = perpF A := by
    ext y; simp
  rw [hfilt] at key
  have h2 : ((perpF A).card : ℂ) = (2 : ℂ) ^ n := by
    have hpow : (2 : ℂ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    rw [hpow] at key
    push_cast at key
    have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    exact mul_right_cancel₀ hne key
  exact_mod_cast h2

lemma fiber_card {n : ℕ} (u v : F2V (2 * n)) (hu : u ≠ 0) (m : ZMod 2) :
    ((Finset.univ.filter fun st : F2V (2 * n) × F2V (2 * n) => ip u st.2 + ip v st.1 = m).card : ℂ)
      = (2 : ℂ) ^ (2 * n) * 2 ^ (2 * n) / 2 := by
  classical
  rw [Finset.card_filter]
  push_cast
  have e : ∀ st : F2V (2 * n) × F2V (2 * n), (if ip u st.2 + ip v st.1 = m then (1 : ℂ) else 0) =
      (1 + sgn (ip v st.1) * sgn (ip u st.2) * sgn m) / 2 := by
    intro st
    rw [c1_ite_eq, c1_sgn_add]
    ring
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, c1_card_F2V]
  rw [← Finset.sum_mul, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [c1_sum_sgn u, if_neg hu]
  simp

section Lin

variable {α ρι ι' : Type} [Fintype α] [DecidableEq α] [Fintype ρι] [DecidableEq ρι]

lemma kraus_sum {mm : ℕ} (E : Fin mm → Matrix ρι α ℂ) (s : Finset ι') (f : ι' → Matrix α α ℂ) :
    QAlgorithms.krausApply E (∑ i ∈ s, f i) = ∑ i ∈ s, QAlgorithms.krausApply E (f i) := by
  unfold QAlgorithms.krausApply
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

lemma kraus_smul {mm : ℕ} (E : Fin mm → Matrix ρι α ℂ) (c : ℂ) (M : Matrix α α ℂ) :
    QAlgorithms.krausApply E (c • M) = c • QAlgorithms.krausApply E M := by
  unfold QAlgorithms.krausApply
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma reTr_mul_sum (Q : Matrix ρι ρι ℂ) (s : Finset ι') (f : ι' → Matrix ρι ρι ℂ) :
    reTr (Q * ∑ i ∈ s, f i) = ∑ i ∈ s, reTr (Q * f i) := by
  unfold reTr
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

lemma reTr_mul_smul (Q : Matrix ρι ρι ℂ) (r : ℝ) (X : Matrix ρι ρι ℂ) :
    reTr (Q * ((r : ℂ) • X)) = r * reTr (Q * X) := by
  unfold reTr
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

end Lin

lemma parity_split (n : ℕ) (Adv : MoEAdv n) (hΦ : QAlgorithms.IsChannel Adv.Φ)
    (k : CosetKey n) (A : Finset (F2V (2 * n))) (hA : A ∈ compatible n k.1.1 k.1.2) :
    avg Finset.univ (fun s => avg Finset.univ (fun t =>
      reTr ((Adv.B k.1.1 k.1.2 (ip k.1.1 t + ip k.1.2 s) ⊗ₖ Adv.C k.1.1 k.1.2 (ip k.1.1 t + ip k.1.2 s)) *
        Adv.Φ (cosetState A s t)))) =
    ∑ m : ZMod 2, (1 / 2 : ℝ) * reTr ((Adv.B k.1.1 k.1.2 m ⊗ₖ Adv.C k.1.1 k.1.2 m) *
      Adv.Φ (((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX k.1.1 * pauliZ k.1.2)))) := by
  classical
  obtain ⟨mm, E, _, hΦE⟩ := hΦ
  set u := k.1.1
  set v := k.1.2
  have hu : u ≠ 0 := k.2.1
  set N : ℝ := (2 : ℝ) ^ (2 * n) with hN
  have hcardU : ((Finset.univ : Finset (F2V (2 * n))).card : ℝ) = N := by
    rw [Finset.card_univ, c1_card_F2V]; push_cast; rfl
  unfold avg
  rw [hcardU]
  simp only [← Finset.sum_div]
  rw [div_div]
  have hsum : ∑ s : F2V (2 * n), ∑ t : F2V (2 * n),
      reTr ((Adv.B u v (ip u t + ip v s) ⊗ₖ Adv.C u v (ip u t + ip v s)) * Adv.Φ (cosetState A s t)) =
      ∑ m : ZMod 2, (N * N / 2) * reTr ((Adv.B u v m ⊗ₖ Adv.C u v m) *
        Adv.Φ (((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX u * pauliZ v)))) := by
    rw [← Fintype.sum_prod_type' (f := fun s t => reTr ((Adv.B u v (ip u t + ip v s) ⊗ₖ
      Adv.C u v (ip u t + ip v s)) * Adv.Φ (cosetState A s t)))]
    rw [← Finset.sum_fiberwise Finset.univ (fun st : F2V (2 * n) × F2V (2 * n) => ip u st.2 + ip v st.1)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hfib : ∀ st ∈ Finset.univ.filter (fun st : F2V (2 * n) × F2V (2 * n) =>
        ip u st.2 + ip v st.1 = m),
        reTr ((Adv.B u v (ip u st.2 + ip v st.1) ⊗ₖ Adv.C u v (ip u st.2 + ip v st.1)) *
          Adv.Φ (cosetState A st.1 st.2)) =
        reTr ((Adv.B u v m ⊗ₖ Adv.C u v m) *
          QAlgorithms.krausApply E (cosetState A st.1 st.2)) := by
      intro st hst
      rw [(Finset.mem_filter.mp hst).2, hΦE]
    rw [Finset.sum_congr rfl hfib, ← reTr_mul_sum, ← kraus_sum]
    have hcg := (claim1_main n k m).2 A hA
    unfold cosetCipherGiven mavg at hcg
    have hfc := fiber_card u v hu m
    set F := Finset.univ.filter (fun st : F2V (2 * n) × F2V (2 * n) => ip u st.2 + ip v st.1 = m)
      with hF
    have hne : (F.card : ℂ) ≠ 0 := by
      rw [hfc]; positivity
    have hsumF : ∑ st ∈ F, cosetState A st.1 st.2 =
        ((N * N / 2 : ℝ) : ℂ) • (((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX u * pauliZ v))) := by
      rw [← hcg, smul_smul]
      have : ((N * N / 2 : ℝ) : ℂ) * (F.card : ℂ)⁻¹ = 1 := by
        rw [hfc, hN]; push_cast; field_simp
      rw [this, one_smul]
    rw [hsumF, kraus_smul, reTr_mul_smul, hΦE]
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hNpos : 0 < N := by rw [hN]; positivity
  field_simp

lemma avg_swap4 {α β : Type*} (S1 S2 : Finset α) (U V : Finset β) (G : α → α → β → β → ℝ) :
    avg S1 (fun s => avg S2 (fun t => avg U (fun u => avg V (fun v => G s t u v)))) =
      avg U (fun u => avg V (fun v => avg S1 (fun s => avg S2 (fun t => G s t u v)))) := by
  unfold avg
  simp only [Finset.sum_div, div_div]
  have e : ∀ s t u v, G s t u v / ((V.card : ℝ) * U.card * S2.card * S1.card) =
      G s t u v / ((S2.card : ℝ) * S1.card * V.card * U.card) := by
    intro s t u v; congr 1; ring
  simp only [e]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext t; arg 2; ext s; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext t; rw [Finset.sum_comm]

lemma sum_key {n : ℕ} (f : F2V (2 * n) → F2V (2 * n) → ℝ) :
    ∑ u : F2V (2 * n), ∑ v : F2V (2 * n), (if u ≠ 0 ∧ v ≠ 0 ∧ ip u v = 0 then f u v else 0) =
      ∑ k : CosetKey n, f k.1.1 k.1.2 := by
  classical
  rw [← Fintype.sum_prod_type' (f := fun u v => if u ≠ 0 ∧ v ≠ 0 ∧ ip u v = 0 then f u v else 0)]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun x : F2V (2 * n) × F2V (2 * n) => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ ip x.1 x.2 = 0)
    _ (fun x => by simp)]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)

lemma double_count (n : ℕ) (g : F2V (2 * n) → F2V (2 * n) → ℝ) :
    ∑ A ∈ subspacesDim (2 * n) n, ∑ u ∈ A.erase 0, ∑ v ∈ (perpF A).erase 0, g u v =
      ∑ k : CosetKey n, ((compatible n k.1.1 k.1.2).card : ℝ) * g k.1.1 k.1.2 := by
  classical
  have step1 : ∀ A : Finset (F2V (2 * n)), ∑ u ∈ A.erase 0, ∑ v ∈ (perpF A).erase 0, g u v =
      ∑ u : F2V (2 * n), ∑ v : F2V (2 * n),
        (if u ∈ A.erase 0 ∧ v ∈ (perpF A).erase 0 then g u v else 0) := by
    intro A
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ A.erase 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun u => ¬ u ∈ A.erase 0))]
    · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ (perpF A).erase 0)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun v => ¬ v ∈ (perpF A).erase 0))]
      · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        rw [if_pos ⟨hu, hv⟩]
      · intro v hv
        rw [if_neg (fun h => (Finset.mem_filter.mp hv).2 h.2)]
    · intro u hu
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg (fun h => (Finset.mem_filter.mp hu).2 h.1)]
  simp only [step1]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  have hk := sum_key (n := n) (fun u v => ((compatible n u v).card : ℝ) * g u v)
  refine Eq.trans ?_ hk
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hkey : u ≠ 0 ∧ v ≠ 0 ∧ ip u v = 0
  · rw [if_pos hkey]
    have hset : (subspacesDim (2 * n) n).filter
        (fun A => u ∈ A.erase 0 ∧ v ∈ (perpF A).erase 0) = compatible n u v := by
      unfold compatible
      ext A
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hA, ⟨_, hu⟩, ⟨_, hv⟩⟩; exact ⟨hA, hu, hv⟩
      · rintro ⟨hA, hu, hv⟩; exact ⟨hA, ⟨hkey.1, hu⟩, ⟨hkey.2.1, hv⟩⟩
    rw [hset]
  · rw [if_neg hkey]
    have : (subspacesDim (2 * n) n).filter
        (fun A => u ∈ A.erase 0 ∧ v ∈ (perpF A).erase 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A _ h
      obtain ⟨h1, h2⟩ := h
      rw [Finset.mem_erase] at h1 h2
      apply hkey
      refine ⟨h1.1, h2.1, ?_⟩
      have h3 := h2.2
      unfold perpF at h3
      exact (Finset.mem_filter.mp h3).2 u h1.2
    rw [this, Finset.card_empty]
    simp

lemma avg_congr' {α : Type*} (s : Finset α) (f f' : α → ℝ) (h : ∀ a ∈ s, f a = f' a) :
    avg s f = avg s f' := by
  unfold avg
  rw [Finset.sum_congr rfl h]

lemma dcmoe_eq_ui (n : ℕ) (hn : 1 ≤ n) (Adv : MoEAdv n) (hΦ : QAlgorithms.IsChannel Adv.Φ) :
    dcmoeWin Adv = uiWin (cosetUE n) Adv.toUE := by
  classical
  set g : F2V (2 * n) → F2V (2 * n) → ℝ := fun u v => ∑ m : ZMod 2, (1 / 2 : ℝ) *
    reTr ((Adv.B u v m ⊗ₖ Adv.C u v m) *
      Adv.Φ (((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX u * pauliZ v)))) with hg
  set S := subspacesDim (2 * n) n with hS
  have hcardA : ∀ A ∈ S, (A.erase 0).card = 2 ^ n - 1 := by
    intro A hA
    have hA' := hA
    rw [hS] at hA'
    unfold subspacesDim at hA'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA'
    rw [Finset.card_erase_of_mem hA'.1.1, hA'.2]
  have hcardP : ∀ A ∈ S, ((perpF A).erase 0).card = 2 ^ n - 1 := by
    intro A hA
    have h0 : (0 : F2V (2 * n)) ∈ perpF A := by
      unfold perpF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a _ => by simp [ip]⟩
    rw [Finset.card_erase_of_mem h0, card_perp A hA]
  -- Steps 1–2: average over the shifts
  have hstep : dcmoeWin Adv = avg S (fun A => avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => g u v))) := by
    unfold dcmoeWin dcmoeWinA
    simp only
    refine avg_congr' _ _ _ (fun A hA => ?_)
    rw [avg_swap4]
    refine avg_congr' _ _ _ (fun u hu => avg_congr' _ _ _ (fun v hv => ?_))
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have huA : u ∈ A := (Finset.mem_erase.mp hu).2
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hvP : v ∈ perpF A := (Finset.mem_erase.mp hv).2
    have huv : ip u v = 0 := by
      have := hvP; unfold perpF at this; exact (Finset.mem_filter.mp this).2 u huA
    have hcomp : A ∈ compatible n u v := by
      unfold compatible; exact Finset.mem_filter.mpr ⟨hA, huA, hvP⟩
    exact parity_split n Adv hΦ ⟨(u, v), hu0, hv0, huv⟩ A hcomp
  -- Step 3: double counting
  obtain ⟨k0⟩ : Nonempty (CosetKey n) := by
    have := card_key n hn
    have hpos : (0 : ℝ) < Fintype.card (CosetKey n) := by
      rw [this]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      apply mul_pos <;> linarith
    exact Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  set c0 : ℝ := ((compatible n k0.1.1 k0.1.2).card : ℝ) with hc0
  have hconst : ∀ k : CosetKey n, ((compatible n k.1.1 k.1.2).card : ℝ) = c0 := by
    intro k; rw [hc0, compat_card_const n k k0]
  have hc0pos : 0 < c0 := by
    rw [hc0]
    exact_mod_cast Finset.card_pos.mpr (c1_compatible_nonempty n _ _ k0.2.1 k0.2.2.1 k0.2.2.2)
  have hinner : ∀ (h : F2V (2 * n) → F2V (2 * n) → ℝ), avg S (fun A => avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => h u v))) =
      (c0 * ∑ k : CosetKey n, h k.1.1 k.1.2) / ((S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2) := by
    intro h
    have e1 : ∀ A ∈ S, avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => h u v)) =
        (∑ u ∈ A.erase 0, ∑ v ∈ (perpF A).erase 0, h u v) / (((2 ^ n - 1 : ℕ) : ℝ) ^ 2) := by
      intro A hA
      unfold avg
      rw [hcardA A hA, hcardP A hA, ← Finset.sum_div, div_div, sq]
    have eo : avg S (fun A => avg (A.erase 0) (fun u =>
        avg ((perpF A).erase 0) (fun v => h u v))) =
        (∑ A ∈ S, avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => h u v))) /
          S.card := rfl
    rw [eo, Finset.sum_congr rfl e1, ← Finset.sum_div, hS, double_count, div_div, ← hS]
    simp only [hconst, ← Finset.mul_sum]
    ring_nf
  have hSne : S.Nonempty := by
    obtain ⟨A, hA⟩ := c1_compatible_nonempty n _ _ k0.2.1 k0.2.2.1 k0.2.2.2
    exact ⟨A, (Finset.mem_filter.mp hA).1⟩
  have h2n : 1 ≤ 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hones : avg S (fun A => avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => (fun (_ : F2V (2 * n)) (_ : F2V (2 * n)) => (1 : ℝ)) u v))) = 1 := by
    have e1 : ∀ A ∈ S, avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v =>
        (fun (_ : F2V (2 * n)) (_ : F2V (2 * n)) => (1 : ℝ)) u v)) = 1 := by
      intro A hA
      have hP : avg ((perpF A).erase 0) (fun _ => (1 : ℝ)) = 1 := by
        unfold avg
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardP A hA]
        have : ((2 ^ n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ n - 1 ≠ 0)
        exact div_self this
      simp only
      rw [show (fun (_ : F2V (2 * n)) => avg ((perpF A).erase 0) (fun _ => (1 : ℝ))) =
        fun _ => (1 : ℝ) from funext (fun _ => hP)]
      unfold avg
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardA A hA]
      have : ((2 ^ n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ n - 1 ≠ 0)
      exact div_self this
    rw [avg_congr' _ _ _ e1]
    unfold avg
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast (Finset.card_pos.mpr hSne).ne')
  rw [hinner] at hones
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hones
  have hden_pos : 0 < (S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2 := by
    apply mul_pos
    · exact_mod_cast Finset.card_pos.mpr hSne
    · have : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - 1)
      positivity
  have hrel : (S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2 = c0 * Fintype.card (CosetKey n) := by
    rw [div_eq_one_iff_eq hden_pos.ne'] at hones
    exact hones.symm
  rw [hstep, hinner, hrel]
  have hK : (0 : ℝ) < Fintype.card (CosetKey n) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨k0⟩
  rw [mul_div_mul_left _ _ hc0pos.ne']
  -- the right-hand side
  unfold uiWin
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  show g k.1.1 k.1.2 / Fintype.card (CosetKey n) =
    1 / (Fintype.card (CosetKey n) : ℝ) * ∑ m : ZMod 2, (1 / 2 : ℝ) *
      reTr ((Adv.B k.1.1 k.1.2 m ⊗ₖ Adv.C k.1.1 k.1.2 m) * Adv.Φ ((cosetUE n).enc k m))
  simp only [(claim1_main n k _).1]
  rw [hg]
  ring

end A4T20


namespace A4R4

open A4L4 A4L13 A4L11 QiOPoQ.Supplement

lemma regroupB {K L α β δ : Type} [Fintype K] [Fintype L] [DecidableEq L] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    (lab : K → L) (p : K → ℝ) (hp0 : ∀ k, 0 ≤ p k) (T : L → Matrix α α ℂ)
    (Bd : K → Matrix β β ℂ) (R : Matrix δ δ ℂ) :
    ∑ k, ((p k : ℝ) : ℂ) • (T (lab k) ⊗ₖ (Bd k ⊗ₖ R)) =
      ∑ l, (((∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k) : ℝ) : ℂ) • (T l ⊗ₖ
        (((((∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k) : ℝ) : ℂ)⁻¹ •
          ∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • Bd k) ⊗ₖ R)) := by
  rw [← Finset.sum_fiberwise Finset.univ lab]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  set Q : ℝ := ∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k with hQ
  set Sm : Matrix β β ℂ := ∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • Bd k
    with hSm
  have hlhs : ∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • (T (lab k) ⊗ₖ (Bd k ⊗ₖ R)) =
      T l ⊗ₖ (Sm ⊗ₖ R) := by
    rw [hSm]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [(Finset.mem_filter.mp hk).2]
    ring
  rw [hlhs]
  by_cases hQ0 : Q = 0
  · have hz : ∀ k ∈ Finset.univ.filter (fun k => lab k = l), p k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp0 k)).mp hQ0
    have hS0 : Sm = 0 := by
      rw [hSm]
      apply Finset.sum_eq_zero
      intro k hk
      rw [hz k hk]; simp
    rw [hS0, hQ0]
    simp
  · rw [← Matrix.kronecker_smul, ← Matrix.smul_kronecker, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hQ0), one_smul]

lemma regroupC {K L α β δ : Type} [Fintype K] [Fintype L] [DecidableEq L] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    (lab : K → L) (p : K → ℝ) (hp0 : ∀ k, 0 ≤ p k) (T : L → Matrix α α ℂ)
    (Cd : K → Matrix δ δ ℂ) (R : Matrix β β ℂ) :
    ∑ k, ((p k : ℝ) : ℂ) • (T (lab k) ⊗ₖ (R ⊗ₖ Cd k)) =
      ∑ l, (((∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k) : ℝ) : ℂ) • (T l ⊗ₖ (R ⊗ₖ
        (((((∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k) : ℝ) : ℂ)⁻¹ •
          ∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • Cd k)))) := by
  rw [← Finset.sum_fiberwise Finset.univ lab]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  set Q : ℝ := ∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k with hQ
  set Sm : Matrix δ δ ℂ := ∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • Cd k
    with hSm
  have hlhs : ∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • (T (lab k) ⊗ₖ (R ⊗ₖ Cd k)) =
      T l ⊗ₖ (R ⊗ₖ Sm) := by
    rw [hSm]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [(Finset.mem_filter.mp hk).2]
    ring
  rw [hlhs]
  by_cases hQ0 : Q = 0
  · have hz : ∀ k ∈ Finset.univ.filter (fun k => lab k = l), p k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp0 k)).mp hQ0
    have hS0 : Sm = 0 := by
      rw [hSm]
      apply Finset.sum_eq_zero
      intro k hk
      rw [hz k hk]; simp
    rw [hS0, hQ0]
    simp
  · rw [← Matrix.kronecker_smul, ← Matrix.kronecker_smul, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hQ0), one_smul]

lemma avg_norm_le {K L ι : Type} [Fintype K] [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (lab : K → L) (p : K → ℝ) (hp0 : ∀ k, 0 ≤ p k) (Bd : K → Matrix ι ι ℂ)
    (hBn : ∀ k, opNorm (Bd k) ≤ 1) (l : L) :
    opNorm ((((∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k) : ℝ) : ℂ)⁻¹ •
      ∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • Bd k) ≤ 1 := by
  set Q : ℝ := ∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun k _ => hp0 k)
  refine le_trans (opNorm_smul_le _ _) ?_
  have hs : opNorm (∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • Bd k) ≤ Q := by
    refine le_trans (opNorm_sum_le _ _) ?_
    rw [hQ]
    refine Finset.sum_le_sum (fun k _ => ?_)
    refine le_trans (opNorm_smul_le _ _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 k)]
    calc p k * opNorm (Bd k) ≤ p k * 1 := mul_le_mul_of_nonneg_left (hBn k) (hp0 k)
      _ = p k := mul_one _
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ0]
  by_cases hz : Q = 0
  · rw [hz, inv_zero, zero_mul]; exact zero_le_one
  · have hpos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hz)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hs

end A4R4

open A4R4 in
open A4L4 A4L13 A4L11 QiOPoQ.Supplement in
/-- Lemma 11 for a key distribution whose operators repeat (labelled keys). -/
theorem lemma11_gen (ℓ : ℕ) {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (Θ : L → Matrix (F2V ℓ) (F2V ℓ) ℂ) (hΘ : IsPauliLikeFamily Θ) (lab : K → L)
    (p : K → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (A : UEAdv K (F2V ℓ)) (hA : A.Valid) :
    uiWin (opFamilyScheme (fun k => Θ (lab k)) p) A ≤ 1 / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ ℓ *
      ∑ l, (∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k) ^ 2) := by
  obtain ⟨hΦ, hBp, hCp⟩ := hA
  obtain ⟨mm, E, hK, hΦE⟩ := hΦ
  obtain ⟨hΘh, -, hΘ2, hΘHS⟩ := hΘ
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (2 : ℝ) ^ ℓ := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hNdef]; positivity
  obtain ⟨Th, hTh⟩ : ∃ Th : K → Matrix (F2V ℓ) (F2V ℓ) ℂ, Th = fun k => (Θ (lab k))ᵀ := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd : K → Matrix (Fin A.dB) (Fin A.dB) ℂ,
      Bd = fun k => A.B k 0 - A.B k 1 := ⟨_, rfl⟩
  obtain ⟨Cd, hCd⟩ : ∃ Cd : K → Matrix (Fin A.dC) (Fin A.dC) ℂ,
      Cd = fun k => A.C k 0 - A.C k 1 := ⟨_, rfl⟩
  have hThh : ∀ k, (Th k)ᴴ = Th k := by
    intro k
    rw [hTh]
    ext i j
    have h := congrFun (congrFun (hΘh (lab k)) i) j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at h ⊢
    rw [← h]
    simp
  have hTh2 : ∀ k, Th k * Th k = 1 := by
    intro k
    rw [hTh]
    simp only
    rw [← Matrix.transpose_mul, hΘ2 (lab k), Matrix.transpose_one]
  have hBh : ∀ k, (Bd k)ᴴ = Bd k := fun k => by
    rw [hBd]; exact povm_herm _ _ ((hBp k).1 0) ((hBp k).1 1)
  have hCh : ∀ k, (Cd k)ᴴ = Cd k := fun k => by
    rw [hCd]; exact povm_herm _ _ ((hCp k).1 0) ((hCp k).1 1)
  have hBn : ∀ k, opNorm (Bd k) ≤ 1 := fun k => by
    rw [hBd]; exact povm_norm _ _ ((hBp k).1 0) ((hBp k).1 1) (hBp k).2
  have hCn : ∀ k, opNorm (Cd k) ≤ 1 := fun k => by
    rw [hCd]; exact povm_norm _ _ ((hCp k).1 0) ((hCp k).1 1) (hCp k).2
  obtain ⟨EB, hEB⟩ : ∃ EB : Matrix (F2V ℓ × (Fin A.dB × Fin A.dC)) (F2V ℓ × (Fin A.dB × Fin A.dC)) ℂ,
      EB = ∑ k, ((p k : ℝ) : ℂ) • (Th k ⊗ₖ (Bd k ⊗ₖ (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) :=
    ⟨_, rfl⟩
  obtain ⟨EC, hEC⟩ : ∃ EC : Matrix (F2V ℓ × (Fin A.dB × Fin A.dC)) (F2V ℓ × (Fin A.dB × Fin A.dC)) ℂ,
      EC = ∑ k, ((p k : ℝ) : ℂ) • (Th k ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ Cd k)) :=
    ⟨_, rfl⟩
  obtain ⟨EBC, hEBC⟩ : ∃ EBC : Matrix (F2V ℓ × (Fin A.dB × Fin A.dC))
      (F2V ℓ × (Fin A.dB × Fin A.dC)) ℂ,
      EBC = ∑ k, ((p k : ℝ) : ℂ) • ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k)) :=
    ⟨_, rfl⟩
  have hEBh : EB.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hEB]
    exact herm_sum_smul _ _ _ (fun k => herm_kron _ _ (hThh k)
      (herm_kron _ _ (hBh k) Matrix.conjTranspose_one))
  have hECh : EC.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hEC]
    exact herm_sum_smul _ _ _ (fun k => herm_kron _ _ (hThh k)
      (herm_kron _ _ Matrix.conjTranspose_one (hCh k)))
  have hEBCh : EBC.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hEBC]
    exact herm_sum_smul _ _ _ (fun k => herm_kron _ _ Matrix.conjTranspose_one
      (herm_kron _ _ (hBh k) (hCh k)))
  -- the four positivity conditions
  have hq : ∀ a c : ℝ, (a = 1 ∨ a = -1) → (c = 1 ∨ c = -1) → ∀ x,
      0 ≤ nsq x + a * qf EB x + c * qf EC x + (a * c) * qf EBC x := by
    intro a c ha hc x
    have e1 : qf EB x = ∑ k, p k * qf (Th k ⊗ₖ (Bd k ⊗ₖ (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) x := by
      rw [hEB, qf_sum]
      exact Finset.sum_congr rfl (fun k _ => qf_smul _ _ _)
    have e2 : qf EC x = ∑ k, p k * qf (Th k ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ Cd k)) x := by
      rw [hEC, qf_sum]
      exact Finset.sum_congr rfl (fun k _ => qf_smul _ _ _)
    have e3 : qf EBC x = ∑ k, p k * qf ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ (Bd k ⊗ₖ Cd k)) x := by
      rw [hEBC, qf_sum]
      exact Finset.sum_congr rfl (fun k _ => qf_smul _ _ _)
    have e0 : nsq x = ∑ k, p k * nsq x := by rw [← Finset.sum_mul, hp1, one_mul]
    rw [e0, e1, e2, e3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg (fun k _ => ?_)
    have ht := term_nonneg (Th k) (hThh k) (hTh2 k) (A.B k 0) (A.B k 1) ((hBp k).1 0)
      ((hBp k).1 1) (hBp k).2 (A.C k 0) (A.C k 1) ((hCp k).1 0) ((hCp k).1 1) (hCp k).2 a c ha hc x
    rw [hBd, hCd]
    simp only
    have := mul_nonneg (hp0 k) ht
    linarith
  have h1 : ∀ x, 0 ≤ nsq x + qf EB x + qf EC x + qf EBC x := by
    intro x; have := hq 1 1 (Or.inl rfl) (Or.inl rfl) x; simpa using this
  have h2 : ∀ x, 0 ≤ nsq x + qf EB x - qf EC x - qf EBC x := by
    intro x; have := hq 1 (-1) (Or.inl rfl) (Or.inr rfl) x; simp at this; linarith
  have h3 : ∀ x, 0 ≤ nsq x - qf EB x + qf EC x - qf EBC x := by
    intro x; have := hq (-1) 1 (Or.inr rfl) (Or.inl rfl) x; simp at this; linarith
  have h4 : ∀ x, 0 ≤ nsq x - qf EB x - qf EC x + qf EBC x := by
    intro x; have := hq (-1) (-1) (Or.inr rfl) (Or.inr rfl) x; simp at this; linarith
  -- commutation relations
  have hcommB : ∀ Ct : Matrix (Fin A.dC) (Fin A.dC) ℂ,
      EB * ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ Ct)) =
      ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ Ct)) * EB := by
    intro Ct
    rw [hEB, Finset.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have hcommC : ∀ Bt : Matrix (Fin A.dB) (Fin A.dB) ℂ,
      ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) * EC =
      EC * ((1 : Matrix (F2V ℓ) (F2V ℓ) ℂ) ⊗ₖ (Bt ⊗ₖ (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) := by
    intro Bt
    rw [hEC, Finset.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  obtain ⟨q, hq⟩ : ∃ q : L → ℝ, q = fun l => ∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k :=
    ⟨_, rfl⟩
  obtain ⟨ThL, hThL⟩ : ∃ ThL : L → Matrix (F2V ℓ) (F2V ℓ) ℂ, ThL = fun l => (Θ l)ᵀ := ⟨_, rfl⟩
  have hHSL : ∀ k k', ∑ a, ∑ a', star (ThL k a a') * ThL k' a a' =
      if k = k' then (N : ℂ) else 0 := by
    intro k k'
    have h := hΘHS k k'
    rw [hThL]
    simp only [Matrix.transpose_apply]
    have e : ∀ a a', star (Θ k a' a) = Θ k a a' := by
      intro a a'
      have := congrFun (congrFun (hΘh k) a) a'
      simp only [Matrix.conjTranspose_apply] at this
      exact this
    simp only [e]
    rw [hNdef]
    push_cast
    rw [← h, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
  have hThL_eq : ∀ k, Th k = ThL (lab k) := by intro k; rw [hTh, hThL]
  have hq0 : ∀ l, 0 ≤ q l := fun l => by
    rw [hq]; exact Finset.sum_nonneg (fun k _ => hp0 k)
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = N * ∑ l, q l ^ 2 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγdef]; exact mul_nonneg hNpos.le (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have h0 : opNorm (EB * EC) ≤ γ := by
    have hEB' : EB = ∑ l, ((q l : ℝ) : ℂ) • (ThL l ⊗ₖ ((((q l : ℝ) : ℂ)⁻¹ •
        ∑ k ∈ Finset.univ.filter (fun k => lab k = l), ((p k : ℝ) : ℂ) • Bd k) ⊗ₖ
          (1 : Matrix (Fin A.dC) (Fin A.dC) ℂ))) := by
      rw [hEB]
      simp only [hThL_eq]
      rw [hq]
      exact regroupB lab p hp0 ThL Bd 1
    have hEC' : EC = ∑ l, ((q l : ℝ) : ℂ) • (ThL l ⊗ₖ ((1 : Matrix (Fin A.dB) (Fin A.dB) ℂ) ⊗ₖ
        (((q l : ℝ) : ℂ)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k => lab k = l),
          ((p k : ℝ) : ℂ) • Cd k))) := by
      rw [hEC]
      simp only [hThL_eq]
      rw [hq]
      exact regroupC lab p hp0 ThL Cd 1
    rw [hEB', hEC', hγdef]
    refine overlap_bound ThL _ _ q N hNpos.le hHSL ?_ ?_ ?_
    · intro l
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Matrix.conjTranspose_smul, hCh k]
        simp
    · intro l
      have h := avg_norm_le lab p hp0 Bd hBn l
      rw [← show q l = ∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k from by rw [hq]] at h
      exact le_trans (kron_one_le _ _) h
    · intro l
      have h := avg_norm_le lab p hp0 Cd hCn l
      rw [← show q l = ∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k from by rw [hq]] at h
      exact le_trans (one_kron_le _) h
  have hnorm : ∀ l : ℕ, opNorm (EB * EBC ^ l * EC) ≤ γ := by
    intro l
    rw [hEBC]
    exact power_bound EB EC Bd Cd p hp0 hp1 γ hγ0 hBn hCn hcommB hcommC h0 l
  -- the spectral bound
  have hmain : ∀ w, qf (EB + EC + EBC - 1) w ≤ 2 * Real.sqrt γ * nsq w := by
    intro w
    have hGh : (EB + EC + EBC - 1).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_add, hEBh.eq,
        hECh.eq, hEBCh.eq, Matrix.conjTranspose_one]
    by_cases hι : IsEmpty (F2V ℓ × (Fin A.dB × Fin A.dC))
    · have : qf (EB + EC + EBC - 1) w = 0 := by unfold qf cip; simp
      rw [this]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (nsq_nonneg _)
    rw [not_isEmpty_iff] at hι
    obtain ⟨j0, hj0⟩ := Finite.exists_max hGh.eigenvalues
    have hle := qf_le_top hGh j0 hj0 w
    by_cases hg : hGh.eigenvalues j0 ≤ 0
    · have : hGh.eigenvalues j0 * nsq w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg (nsq_nonneg w)
      have : 0 ≤ 2 * Real.sqrt γ * nsq w :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (nsq_nonneg _)
      linarith
    push Not at hg
    have hψ : (EB + EC + EBC - 1) *ᵥ (⇑(hGh.eigenvectorBasis j0) : _ → ℂ) =
        ((2 * (hGh.eigenvalues j0 / 2) : ℝ) : ℂ) • (⇑(hGh.eigenvectorBasis j0) : _ → ℂ) := by
      rw [hGh.mulVec_eigenvectorBasis j0]
      ext i
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    have hm := main_core EB EC EBC hEBh hECh hEBCh h1 h2 h3 h4 γ hγ0 hnorm
      (hGh.eigenvalues j0 / 2) (by linarith) _ (nsq_eigvec hGh j0) hψ
    have hsq : hGh.eigenvalues j0 / 2 ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le hm
    have : hGh.eigenvalues j0 * nsq w ≤ 2 * Real.sqrt γ * nsq w :=
      mul_le_mul_of_nonneg_right (by linarith) (nsq_nonneg w)
    linarith
  -- the winning probability as a quadratic form
  have hY : ((1 / (4 * N) : ℝ) : ℂ) • (1 + EB + EC + EBC) = ∑ k, ((p k : ℝ) : ℂ) •
      ∑ m : ZMod 2, ((1 / 2 : ℝ) : ℂ) • (((opFamilyScheme (fun k => Θ (lab k)) p).enc k m)ᵀ ⊗ₖ (A.B k m ⊗ₖ A.C k m)) := by
    have henc : ∀ k m, (opFamilyScheme (fun k => Θ (lab k)) p).enc k m =
        ((N : ℂ))⁻¹ • (1 + sgn m • Θ (lab k)) := by
      intro k m
      show ((2 : ℂ) ^ ℓ)⁻¹ • (1 + sgn m • Θ (lab k)) = _
      rw [hNdef]
      push_cast
      rfl
    simp only [henc]
    simp only [perk _ _ _ (hBp _).2 (hCp _).2 N]
    rw [hEB, hEC, hEBC, hTh, hBd, hCd]
    simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    have hp1c : ∑ k, ((p k : ℝ) : ℂ) = 1 := by
      rw [show ∑ k, ((p k : ℝ) : ℂ) = ((∑ k, p k : ℝ) : ℂ) by push_cast; rfl, hp1]
      simp
    congr 1
    · congr 1
      · congr 1
        · rw [← Finset.sum_smul, hp1c, one_smul]
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [smul_comm]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [smul_comm]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_comm]
  have hwin : uiWin (opFamilyScheme (fun k => Θ (lab k)) p) A =
      ∑ j, qf (((1 / (4 * N) : ℝ) : ℂ) • (1 + EB + EC + EBC)) (vecK (E j)) := by
    rw [hY]
    unfold uiWin
    simp only [hΦE, reTr_kraus, qf_sum, qf_smul]
    show ∑ k, p k * ∑ m : ZMod 2, (1 / 2 : ℝ) * ∑ j, qf ((((opFamilyScheme (fun k => Θ (lab k)) p).enc k m)ᵀ ⊗ₖ
        (A.B k m ⊗ₖ A.C k m))) (vecK (E j)) = _
    simp only [Finset.mul_sum]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
  rw [hwin]
  have hterm : ∀ j, qf (((1 / (4 * N) : ℝ) : ℂ) • (1 + EB + EC + EBC)) (vecK (E j)) ≤
      (1 / (4 * N)) * ((2 + 2 * Real.sqrt γ) * nsq (vecK (E j))) := by
    intro j
    rw [qf_smul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := hmain (vecK (E j))
    rw [qf_sub, qf_add, qf_add, qf_one] at h
    rw [qf_add, qf_add, qf_add, qf_one]
    linarith
  have hsum : ∑ j, nsq (vecK (E j)) = N := by
    rw [sum_nsq_vecK E hK, hNdef]
    simp [F2V]
  calc ∑ j, qf (((1 / (4 * N) : ℝ) : ℂ) • (1 + EB + EC + EBC)) (vecK (E j))
      ≤ ∑ j, (1 / (4 * N)) * ((2 + 2 * Real.sqrt γ) * nsq (vecK (E j))) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = (1 / (4 * N)) * ((2 + 2 * Real.sqrt γ) * N) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
    _ = 1 / 2 + 1 / 2 * Real.sqrt ((2 : ℝ) ^ ℓ *
          ∑ l, (∑ k ∈ Finset.univ.filter (fun k => lab k = l), p k) ^ 2) := by
        rw [hγdef, hNdef, hq]
        field_simp
        ring



namespace A4R4b

open A4T20 A4C2 A4R4

/-- Keys `(A, u, v)` of the game with `A` revealed. -/
def TKey (n : ℕ) := {x : Finset (F2V (2 * n)) × F2V (2 * n) × F2V (2 * n) //
  x.1 ∈ subspacesDim (2 * n) n ∧ x.2.1 ∈ x.1.erase 0 ∧ x.2.2 ∈ (perpF x.1).erase 0}

noncomputable instance (n : ℕ) : Fintype (TKey n) := by unfold TKey; classical exact inferInstance
noncomputable instance (n : ℕ) : DecidableEq (TKey n) := by unfold TKey; classical exact inferInstance

lemma tkey_ip {n : ℕ} (x : TKey n) : ip x.1.2.1 x.1.2.2 = 0 := by
  have h1 := (Finset.mem_erase.mp x.2.2.1).2
  have h2 := (Finset.mem_erase.mp x.2.2.2).2
  unfold perpF at h2
  exact (Finset.mem_filter.mp h2).2 _ h1

/-- The label `(u, v)` of a key `(A, u, v)`. -/
def tlab {n : ℕ} (x : TKey n) : CosetKey n :=
  ⟨(x.1.2.1, x.1.2.2), (Finset.mem_erase.mp x.2.2.1).1, (Finset.mem_erase.mp x.2.2.2).1, tkey_ip x⟩

lemma triple_sum (n : ℕ) (f : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → ℝ) :
    ∑ A ∈ subspacesDim (2 * n) n, ∑ u ∈ A.erase 0, ∑ v ∈ (perpF A).erase 0, f A u v =
      ∑ x : TKey n, f x.1.1 x.1.2.1 x.1.2.2 := by
  classical
  have e1 : ∑ x : TKey n, f x.1.1 x.1.2.1 x.1.2.2 =
      ∑ x ∈ Finset.univ.filter (fun x : Finset (F2V (2 * n)) × F2V (2 * n) × F2V (2 * n) =>
        x.1 ∈ subspacesDim (2 * n) n ∧ x.2.1 ∈ x.1.erase 0 ∧ x.2.2 ∈ (perpF x.1).erase 0),
        f x.1 x.2.1 x.2.2 := by
    rw [Finset.sum_subtype (p := fun x : Finset (F2V (2 * n)) × F2V (2 * n) × F2V (2 * n) =>
      x.1 ∈ subspacesDim (2 * n) n ∧ x.2.1 ∈ x.1.erase 0 ∧ x.2.2 ∈ (perpF x.1).erase 0) _
      (fun x => by simp)]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
  rw [e1, Finset.sum_filter, Fintype.sum_prod_type]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A => A ∈ subspacesDim (2 * n) n)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun A => ¬ A ∈ subspacesDim (2 * n) n))]
  · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl (fun A hA => ?_)
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ A.erase 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun u => ¬ u ∈ A.erase 0))]
    · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ (perpF A).erase 0)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun v => ¬ v ∈ (perpF A).erase 0))]
      · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        rw [if_pos ⟨hA, hu, hv⟩]
      · intro v hv
        rw [if_neg (fun h => (Finset.mem_filter.mp hv).2 h.2.2)]
    · intro u hu
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg (fun h => (Finset.mem_filter.mp hu).2 h.2.1)]
  · intro A hA
    apply Finset.sum_eq_zero
    intro uv _
    rw [if_neg (fun h => (Finset.mem_filter.mp hA).2 h.1)]

end A4R4b

open A4T20 A4C2 A4R4 A4R4b in
/-- **Remark 4** (arXiv:2608.18841v2): Theorem 20 still holds when `A` is revealed to `B` and `C`. -/
theorem remark4_main (n : ℕ) (hn : 1 ≤ n) (Adv : MoEAdvA n) (hAdv : Adv.Valid) :
    dcmoeWinA Adv ≤ 1 / 2 + epsDCMOE n := by
  classical
  set S := subspacesDim (2 * n) n with hS
  have hcardA : ∀ A ∈ S, (A.erase 0).card = 2 ^ n - 1 := by
    intro A hA
    have hA' := hA
    rw [hS] at hA'
    unfold subspacesDim at hA'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA'
    rw [Finset.card_erase_of_mem hA'.1.1, hA'.2]
  have hcardP : ∀ A ∈ S, ((perpF A).erase 0).card = 2 ^ n - 1 := by
    intro A hA
    have h0 : (0 : F2V (2 * n)) ∈ perpF A := by
      unfold perpF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a _ => by simp [ip]⟩
    rw [Finset.card_erase_of_mem h0, card_perp A hA]
  set gf : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → ℝ := fun A u v =>
    ∑ m : ZMod 2, (1 / 2 : ℝ) * reTr ((Adv.B A u v m ⊗ₖ Adv.C A u v m) *
      Adv.Φ (((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX u * pauliZ v)))) with hgf
  have hstep : dcmoeWinA Adv = avg S (fun A => avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => gf A u v))) := by
    unfold dcmoeWinA
    refine avg_congr' _ _ _ (fun A hA => ?_)
    rw [avg_swap4]
    refine avg_congr' _ _ _ (fun u hu => avg_congr' _ _ _ (fun v hv => ?_))
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have huA : u ∈ A := (Finset.mem_erase.mp hu).2
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hvP : v ∈ perpF A := (Finset.mem_erase.mp hv).2
    have huv : ip u v = 0 := by
      have := hvP; unfold perpF at this; exact (Finset.mem_filter.mp this).2 u huA
    have hcomp : A ∈ compatible n u v := by
      unfold compatible; exact Finset.mem_filter.mpr ⟨hA, huA, hvP⟩
    exact parity_split n ⟨Adv.dB, Adv.dC, Adv.Φ, Adv.B A, Adv.C A⟩ hAdv.1 ⟨(u, v), hu0, hv0, huv⟩ A
      hcomp
  have havg : ∀ f : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → ℝ,
      avg S (fun A => avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => f A u v))) =
      (∑ A ∈ S, ∑ u ∈ A.erase 0, ∑ v ∈ (perpF A).erase 0, f A u v) /
        ((S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2) := by
    intro f
    have e1 : ∀ A ∈ S, avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => f A u v)) =
        (∑ u ∈ A.erase 0, ∑ v ∈ (perpF A).erase 0, f A u v) / (((2 ^ n - 1 : ℕ) : ℝ) ^ 2) := by
      intro A hA
      unfold avg
      rw [hcardA A hA, hcardP A hA, ← Finset.sum_div, div_div, sq]
    have eo : avg S (fun A => avg (A.erase 0) (fun u =>
        avg ((perpF A).erase 0) (fun v => f A u v))) =
        (∑ A ∈ S, avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => f A u v))) /
          S.card := rfl
    rw [eo, Finset.sum_congr rfl e1, ← Finset.sum_div, div_div]
    congr 1
    ring
  -- the key set
  have hT : (Fintype.card (TKey n) : ℝ) = (S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2 := by
    have h := triple_sum n (fun _ _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
    rw [← h, ← hS]
    rw [Finset.sum_congr rfl (fun A hA => by rw [hcardA A hA, hcardP A hA])]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  obtain ⟨k0⟩ : Nonempty (CosetKey n) := by
    have := card_key n hn
    have hpos : (0 : ℝ) < Fintype.card (CosetKey n) := by
      rw [this]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      apply mul_pos <;> linarith
    exact Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  set c0 : ℝ := ((compatible n k0.1.1 k0.1.2).card : ℝ) with hc0
  have hconst : ∀ k : CosetKey n, ((compatible n k.1.1 k.1.2).card : ℝ) = c0 := by
    intro k; rw [hc0, compat_card_const n k k0]
  have hc0pos : 0 < c0 := by
    rw [hc0]
    exact_mod_cast Finset.card_pos.mpr (c1_compatible_nonempty n _ _ k0.2.1 k0.2.2.1 k0.2.2.2)
  have hTK : (Fintype.card (TKey n) : ℝ) = c0 * Fintype.card (CosetKey n) := by
    rw [hT]
    have h := double_count n (fun _ _ => (1 : ℝ))
    simp only [mul_one, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [← hS] at h
    rw [Finset.sum_congr rfl (fun A hA => by rw [hcardA A hA, hcardP A hA])] at h
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have e : (S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2 =
        (S.card : ℝ) * (((2 ^ n - 1 : ℕ) : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ)) := by ring
    rw [e, h]
    ring
  have hTpos : (0 : ℝ) < Fintype.card (TKey n) := by
    rw [hTK]; exact mul_pos hc0pos (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨k0⟩)
  -- rewrite the game value as a sum over keys
  have hLHS : dcmoeWinA Adv = (∑ x : TKey n, gf x.1.1 x.1.2.1 x.1.2.2) / Fintype.card (TKey n) := by
    rw [hstep, havg, triple_sum, hT]
  obtain ⟨p, hpdef⟩ : ∃ p : TKey n → ℝ, p = fun _ => 1 / (Fintype.card (TKey n) : ℝ) := ⟨_, rfl⟩
  have hp0 : ∀ k, 0 ≤ p k := fun k => by rw [hpdef]; positivity
  have hp1 : ∑ k, p k = 1 := by
    rw [hpdef]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  let A' : UEAdv (TKey n) (F2V (2 * n)) := ⟨Adv.dB, Adv.dC, Adv.Φ,
    fun x => Adv.B x.1.1 x.1.2.1 x.1.2.2, fun x => Adv.C x.1.1 x.1.2.1 x.1.2.2⟩
  have hA' : A'.Valid := ⟨hAdv.1, fun x => hAdv.2.1 _ _ _, fun x => hAdv.2.2 _ _ _⟩
  have hRHS : uiWin (opFamilyScheme (fun x : TKey n => pauliX (tlab x).1.1 * pauliZ (tlab x).1.2) p) A'
      = (∑ x : TKey n, gf x.1.1 x.1.2.1 x.1.2.2) / Fintype.card (TKey n) := by
    unfold uiWin
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show p x * ∑ m : ZMod 2, (1 / 2 : ℝ) * reTr ((Adv.B x.1.1 x.1.2.1 x.1.2.2 m ⊗ₖ
        Adv.C x.1.1 x.1.2.1 x.1.2.2 m) * Adv.Φ (((2 : ℂ) ^ (2 * n))⁻¹ •
          (1 + sgn m • (pauliX x.1.2.1 * pauliZ x.1.2.2)))) =
      (∑ m : ZMod 2, (1 / 2 : ℝ) * reTr ((Adv.B x.1.1 x.1.2.1 x.1.2.2 m ⊗ₖ
        Adv.C x.1.1 x.1.2.1 x.1.2.2 m) * Adv.Φ (((2 : ℂ) ^ (2 * n))⁻¹ •
          (1 + sgn m • (pauliX x.1.2.1 * pauliZ x.1.2.2))))) / Fintype.card (TKey n)
    rw [hpdef]
    ring
  have hbound := lemma11_gen (2 * n) (fun k : CosetKey n => pauliX k.1.1 * pauliZ k.1.2)
    (theta_pauli n) tlab p hp0 hp1 A' hA'
  rw [hRHS] at hbound
  rw [hLHS]
  refine le_trans hbound (le_of_eq ?_)
  -- the collision term
  have hq : ∀ l : CosetKey n, ∑ k ∈ Finset.univ.filter (fun k => tlab k = l), p k =
      c0 / Fintype.card (TKey n) := by
    intro l
    rw [hpdef, Finset.sum_const, nsmul_eq_mul]
    have hcnt : ((Finset.univ.filter (fun k : TKey n => tlab k = l)).card : ℝ) = c0 := by
      rw [Finset.card_filter]
      push_cast
      have h1 := triple_sum n (fun _ u v => if (u, v) = l.1 then (1 : ℝ) else 0)
      have h2 := double_count n (fun u v => if (u, v) = l.1 then (1 : ℝ) else 0)
      rw [h1] at h2
      have e : ∀ x : TKey n, (if tlab x = l then (1 : ℝ) else 0) =
          (if (x.1.2.1, x.1.2.2) = l.1 then (1 : ℝ) else 0) := by
        intro x
        by_cases h : tlab x = l
        · rw [if_pos h, if_pos (show ((x.1.2.1, x.1.2.2) : F2V (2 * n) × F2V (2 * n)) = l.1 from
            congrArg Subtype.val h)]
        · rw [if_neg h, if_neg (show ¬ (((x.1.2.1, x.1.2.2) : F2V (2 * n) × F2V (2 * n)) = l.1) from
            fun h' => h (Subtype.ext h'))]
      rw [Finset.sum_congr rfl (fun x _ => e x), h2]
      rw [Finset.sum_eq_single l]
      · rw [if_pos rfl, mul_one, hconst]
      · intro k _ hk
        rw [if_neg (fun h' => hk (Subtype.ext h')), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcnt]
    ring
  simp only [hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold epsDCMOE
  rw [hTK]
  have hK : (0 : ℝ) < Fintype.card (CosetKey n) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨k0⟩
  have hck := card_key n hn
  congr 2
  rw [← hck]
  field_simp


namespace A4C3

open A4L4 A4L13 A4L11 A4T20 A4C2 A4R4 A4R4b

lemma reTr_nonneg {α ρι : Type} [Fintype α] [DecidableEq α] [Fintype ρι] [DecidableEq ρι] {mm : ℕ}
    (E : Fin mm → Matrix ρι α ℂ) (Q : Matrix ρι ρι ℂ) (hQ : Q.PosSemidef) (M : Matrix α α ℂ)
    (hM : M.PosSemidef) : 0 ≤ reTr (Q * QAlgorithms.krausApply E M) := by
  rw [reTr_kraus]
  exact Finset.sum_nonneg (fun j _ => psd_of_qf (hM.transpose.kronecker hQ) _)

lemma ketbra_psd {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) : (ketbra ψ).PosSemidef := by
  have h : ketbra ψ = (Matrix.of fun (_ : Unit) (y : ι) => star (ψ y))ᴴ *
      (Matrix.of fun (_ : Unit) (y : ι) => star (ψ y)) := by
    ext x y
    simp [ketbra, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma avg_tsum {α β : Type*} (s : Finset α) (f : α → β → ℝ) (hf : ∀ a ∈ s, Summable (f a)) :
    avg s (fun a => ∑' z, f a z) = ∑' z, avg s (fun a => f a z) := by
  unfold avg
  rw [← Summable.tsum_finsetSum hf, tsum_div_const]

lemma summable_avg {α β : Type*} (s : Finset α) (f : α → β → ℝ) (hf : ∀ a ∈ s, Summable (f a)) :
    Summable (fun z => avg s (fun a => f a z)) := by
  unfold avg
  exact (summable_sum hf).div_const _

lemma avg_sum {α β : Type*} (s : Finset α) (F : Finset β) (f : α → β → ℝ) :
    avg s (fun a => ∑ z ∈ F, f a z) = ∑ z ∈ F, avg s (fun a => f a z) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma avg_mono {α : Type*} (s : Finset α) (f g : α → ℝ) (h : ∀ a ∈ s, f a ≤ g a) :
    avg s f ≤ avg s g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

lemma avg_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) (h : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ avg s f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

lemma avg_const_mul {α : Type*} (s : Finset α) (c : ℝ) (f : α → ℝ) :
    avg s (fun a => c * f a) = c * avg s f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The nested average of the MOE experiments. -/
noncomputable def W5 (n : ℕ) (φ : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → ℝ) :
    ℝ :=
  avg (subspacesDim (2 * n) n) fun A => avg Finset.univ fun s => avg Finset.univ fun t =>
    avg (A.erase 0) fun u => avg ((perpF A).erase 0) fun v => φ A s t u v

lemma W5_tsum {β : Type*} (n : ℕ)
    (g : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → β → ℝ)
    (hg : ∀ A s t u v, Summable (g A s t u v)) :
    W5 n (fun A s t u v => ∑' z, g A s t u v z) = ∑' z, W5 n (fun A s t u v => g A s t u v z) := by
  have h1 : ∀ A s t u, avg ((perpF A).erase 0) (fun v => ∑' z, g A s t u v z) =
      ∑' z, avg ((perpF A).erase 0) (fun v => g A s t u v z) :=
    fun A s t u => avg_tsum _ _ (fun v _ => hg A s t u v)
  have s1 : ∀ A s t u, Summable (fun z => avg ((perpF A).erase 0) (fun v => g A s t u v z)) :=
    fun A s t u => summable_avg _ _ (fun v _ => hg A s t u v)
  have h2 : ∀ A s t, avg (A.erase 0) (fun u => ∑' z, avg ((perpF A).erase 0) (fun v => g A s t u v z)) =
      ∑' z, avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => g A s t u v z)) :=
    fun A s t => avg_tsum _ _ (fun u _ => s1 A s t u)
  have s2 : ∀ A s t, Summable (fun z => avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => g A s t u v z))) :=
    fun A s t => summable_avg _ _ (fun u _ => s1 A s t u)
  have h3 : ∀ A s, avg Finset.univ (fun t => ∑' z, avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => g A s t u v z))) =
      ∑' z, avg Finset.univ (fun t => avg (A.erase 0) (fun u =>
        avg ((perpF A).erase 0) (fun v => g A s t u v z))) :=
    fun A s => avg_tsum _ _ (fun t _ => s2 A s t)
  have s3 : ∀ A s, Summable (fun z => avg Finset.univ (fun t => avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => g A s t u v z)))) :=
    fun A s => summable_avg _ _ (fun t _ => s2 A s t)
  have h4 : ∀ A, avg Finset.univ (fun s => ∑' z, avg Finset.univ (fun t => avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => g A s t u v z)))) =
      ∑' z, avg Finset.univ (fun s => avg Finset.univ (fun t => avg (A.erase 0) (fun u =>
        avg ((perpF A).erase 0) (fun v => g A s t u v z)))) :=
    fun A => avg_tsum _ _ (fun s _ => s3 A s)
  have s4 : ∀ A, Summable (fun z => avg Finset.univ (fun s => avg Finset.univ (fun t =>
      avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => g A s t u v z))))) :=
    fun A => summable_avg _ _ (fun s _ => s3 A s)
  unfold W5
  simp only [h1, h2, h3, h4]
  exact avg_tsum _ _ (fun A _ => s4 A)

lemma W5_sum {β : Type*} (n : ℕ) (F : Finset β)
    (g : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → β → ℝ) :
    W5 n (fun A s t u v => ∑ z ∈ F, g A s t u v z) = ∑ z ∈ F, W5 n (fun A s t u v => g A s t u v z) := by
  unfold W5
  simp only [avg_sum]

lemma W5_mono (n : ℕ)
    (φ ψ : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → ℝ)
    (h : ∀ A s t u v, φ A s t u v ≤ ψ A s t u v) : W5 n φ ≤ W5 n ψ := by
  unfold W5
  refine avg_mono _ _ _ (fun A _ => avg_mono _ _ _ (fun s _ => avg_mono _ _ _ (fun t _ =>
    avg_mono _ _ _ (fun u _ => avg_mono _ _ _ (fun v _ => h A s t u v)))))

lemma W5_nonneg (n : ℕ)
    (φ : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → ℝ)
    (h : ∀ A s t u v, 0 ≤ φ A s t u v) : 0 ≤ W5 n φ := by
  unfold W5
  refine avg_nonneg _ _ (fun A _ => avg_nonneg _ _ (fun s _ => avg_nonneg _ _ (fun t _ =>
    avg_nonneg _ _ (fun u _ => avg_nonneg _ _ (fun v _ => h A s t u v)))))

/-- Passing from finite truncations of the leakage distribution to the full sum. -/
lemma W5_tsum_le {β : Type*} (n : ℕ)
    (f : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → β → ℝ)
    (hf0 : ∀ A s t u v z, 0 ≤ f A s t u v z) (b : ℝ)
    (hb : ∀ F : Finset β, W5 n (fun A s t u v => ∑ z ∈ F, f A s t u v z) ≤ b) :
    W5 n (fun A s t u v => ∑' z, f A s t u v z) ≤ b := by
  classical
  set f' : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → F2V (2 * n) → β → ℝ :=
    fun A s t u v z => if Summable (f A s t u v) then f A s t u v z else 0 with hf'
  have hs' : ∀ A s t u v, Summable (f' A s t u v) := by
    intro A s t u v
    by_cases h : Summable (f A s t u v)
    · have : f' A s t u v = f A s t u v := by funext z; simp only [hf', if_pos h]
      rw [this]; exact h
    · have : f' A s t u v = fun _ => 0 := by funext z; simp only [hf', if_neg h]
      rw [this]; exact summable_zero
  have ht : ∀ A s t u v, ∑' z, f A s t u v z = ∑' z, f' A s t u v z := by
    intro A s t u v
    by_cases h : Summable (f A s t u v)
    · have : f' A s t u v = f A s t u v := by funext z; simp only [hf', if_pos h]
      rw [this]
    · have : f' A s t u v = fun _ => 0 := by funext z; simp only [hf', if_neg h]
      rw [this, tsum_eq_zero_of_not_summable h, tsum_zero]
  have hle : ∀ A s t u v z, f' A s t u v z ≤ f A s t u v z := by
    intro A s t u v z
    simp only [hf']
    split_ifs
    · exact le_rfl
    · exact hf0 A s t u v z
  have h0' : ∀ A s t u v z, 0 ≤ f' A s t u v z := by
    intro A s t u v z
    simp only [hf']
    split_ifs
    · exact hf0 A s t u v z
    · exact le_rfl
  simp only [ht]
  rw [W5_tsum n f' hs']
  refine Real.tsum_le_of_sum_le (fun z => W5_nonneg n _ (fun A s t u v => h0' A s t u v z)) ?_
  intro F
  rw [← W5_sum]
  refine le_trans (W5_mono n _ _ (fun A s t u v => Finset.sum_le_sum
    (fun z _ => hle A s t u v z))) (hb F)

lemma rho_psd (n : ℕ) (u v : F2V (2 * n)) (hu : u ≠ 0) (huv : ip u v = 0) (m : ZMod 2) :
    (((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX u * pauliZ v))).PosSemidef := by
  have hP := theta_pauli n
  obtain ⟨hh, -, h2, -⟩ := hP
  have hk : u ≠ 0 ∧ v ≠ 0 ∧ ip u v = 0 → True := fun _ => trivial
  by_cases hv : v = 0
  · -- the operator is still a Hermitian involution
    have hT : (pauliX u * pauliZ v)ᴴ = pauliX u * pauliZ v := by
      ext y x
      simp only [Matrix.conjTranspose_apply, theta_apply]
      by_cases h : y = x + u
      · have h' : x = y + u := (add_comm_iff x y u).mpr h
        rw [if_pos h', if_pos h, star_sgn, h, hv]
        simp [ip]
      · have h' : ¬ x = y + u := fun h2 => h ((add_comm_iff x y u).mp h2)
        rw [if_neg h', if_neg h, star_zero]
    have hT2 : pauliX u * pauliZ v * (pauliX u * pauliZ v) = 1 := by
      ext y x
      rw [Matrix.mul_apply]
      simp only [theta_apply]
      rw [Finset.sum_eq_single (x + u)]
      · rw [if_pos rfl, hv]
        have h0 : ∀ w : F2V (2 * n), ip (0 : F2V (2 * n)) w = 0 := fun w => by simp [ip]
        rw [h0, h0, c1_sgn_zero, mul_one]
        by_cases h : y = x
        · rw [h, if_pos (by rw [add_assoc, c1_add_self, add_zero]), Matrix.one_apply_eq]
        · rw [if_neg (by rw [add_assoc, c1_add_self, add_zero]; exact h), Matrix.one_apply_ne h]
      · intro z _ hz
        rw [if_neg hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs : sgn m = ((if m = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) := by
      unfold sgn; split_ifs <;> simp
    rw [hs]
    have hpsd := one_add_psd _ hT hT2 (if m = 0 then (1 : ℝ) else -1) (by split_ifs <;> simp)
    have hpos : (0 : ℂ) ≤ ((2 : ℂ) ^ (2 * n))⁻¹ := by
      rw [show ((2 : ℂ) ^ (2 * n))⁻¹ = (((2 : ℝ) ^ (2 * n))⁻¹ : ℝ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact hpsd.smul hpos
  · have k : CosetKey n := ⟨(u, v), hu, hv, huv⟩
    have hT := hh ⟨(u, v), hu, hv, huv⟩
    have hT2 := h2 ⟨(u, v), hu, hv, huv⟩
    simp only at hT hT2
    have hs : sgn m = ((if m = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) := by
      unfold sgn; split_ifs <;> simp
    rw [hs]
    have hpsd := one_add_psd _ hT hT2 (if m = 0 then (1 : ℝ) else -1) (by split_ifs <;> simp)
    have hpos : (0 : ℂ) ≤ ((2 : ℂ) ^ (2 * n))⁻¹ := by
      rw [show ((2 : ℂ) ^ (2 * n))⁻¹ = (((2 : ℝ) ^ (2 * n))⁻¹ : ℝ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact hpsd.smul hpos

lemma trunc_bound (n : ℕ) (hn : 1 ≤ n) {ZB ZC : Type}
    (Post : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → PMF (ZB × ZC))
    (Adv : MoEAdvPost n ZB ZC) (hAdv : Adv.Valid) (F : Finset (ZB × ZC)) :
    W5 n (fun A s t u v => ∑ z ∈ F, (Post A u v z).toReal *
      reTr ((Adv.B u v z.1 (ip u t + ip v s) ⊗ₖ Adv.C u v z.2 (ip u t + ip v s)) *
        Adv.Φ (cosetState A s t))) ≤ 1 / 2 + epsDCMOE n := by
  classical
  set S := subspacesDim (2 * n) n with hS
  have hcardA : ∀ A ∈ S, (A.erase 0).card = 2 ^ n - 1 := by
    intro A hA
    have hA' := hA
    rw [hS] at hA'
    unfold subspacesDim at hA'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA'
    rw [Finset.card_erase_of_mem hA'.1.1, hA'.2]
  have hcardP : ∀ A ∈ S, ((perpF A).erase 0).card = 2 ^ n - 1 := by
    intro A hA
    have h0 : (0 : F2V (2 * n)) ∈ perpF A := by
      unfold perpF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a _ => by simp [ip]⟩
    rw [Finset.card_erase_of_mem h0, card_perp A hA]
  set w : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → ZB × ZC → ℝ :=
    fun A u v z => (Post A u v z).toReal with hw
  set gz : F2V (2 * n) → F2V (2 * n) → ZB × ZC → ℝ := fun u v z =>
    ∑ m : ZMod 2, (1 / 2 : ℝ) * reTr ((Adv.B u v z.1 m ⊗ₖ Adv.C u v z.2 m) *
      Adv.Φ (((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX u * pauliZ v)))) with hgz
  have hstep : W5 n (fun A s t u v => ∑ z ∈ F, (Post A u v z).toReal *
      reTr ((Adv.B u v z.1 (ip u t + ip v s) ⊗ₖ Adv.C u v z.2 (ip u t + ip v s)) *
        Adv.Φ (cosetState A s t))) = avg S (fun A => avg (A.erase 0) (fun u =>
      avg ((perpF A).erase 0) (fun v => ∑ z ∈ F, w A u v z * gz u v z))) := by
    unfold W5
    refine avg_congr' _ _ _ (fun A hA => ?_)
    rw [avg_swap4]
    refine avg_congr' _ _ _ (fun u hu => avg_congr' _ _ _ (fun v hv => ?_))
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have huA : u ∈ A := (Finset.mem_erase.mp hu).2
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hvP : v ∈ perpF A := (Finset.mem_erase.mp hv).2
    have huv : ip u v = 0 := by
      have := hvP; unfold perpF at this; exact (Finset.mem_filter.mp this).2 u huA
    have hcomp : A ∈ compatible n u v := by
      unfold compatible; exact Finset.mem_filter.mpr ⟨hA, huA, hvP⟩
    simp only [avg_sum, avg_const_mul]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    congr 1
    exact parity_split n ⟨Adv.dB, Adv.dC, Adv.Φ, fun u v => Adv.B u v z.1,
      fun u v => Adv.C u v z.2⟩ hAdv.1 ⟨(u, v), hu0, hv0, huv⟩ A hcomp
  have havg : ∀ f : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → ℝ,
      avg S (fun A => avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => f A u v))) =
      (∑ A ∈ S, ∑ u ∈ A.erase 0, ∑ v ∈ (perpF A).erase 0, f A u v) /
        ((S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2) := by
    intro f
    have e1 : ∀ A ∈ S, avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => f A u v)) =
        (∑ u ∈ A.erase 0, ∑ v ∈ (perpF A).erase 0, f A u v) / (((2 ^ n - 1 : ℕ) : ℝ) ^ 2) := by
      intro A hA
      unfold avg
      rw [hcardA A hA, hcardP A hA, ← Finset.sum_div, div_div, sq]
    have eo : avg S (fun A => avg (A.erase 0) (fun u =>
        avg ((perpF A).erase 0) (fun v => f A u v))) =
        (∑ A ∈ S, avg (A.erase 0) (fun u => avg ((perpF A).erase 0) (fun v => f A u v))) /
          S.card := rfl
    rw [eo, Finset.sum_congr rfl e1, ← Finset.sum_div, div_div]
    congr 1
    ring
  have hT : (Fintype.card (TKey n) : ℝ) = (S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2 := by
    have h := triple_sum n (fun _ _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
    rw [← h, ← hS]
    rw [Finset.sum_congr rfl (fun A hA => by rw [hcardA A hA, hcardP A hA])]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  obtain ⟨k0⟩ : Nonempty (CosetKey n) := by
    have := card_key n hn
    have hpos : (0 : ℝ) < Fintype.card (CosetKey n) := by
      rw [this]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n - 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      apply mul_pos <;> linarith
    exact Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  set c0 : ℝ := ((compatible n k0.1.1 k0.1.2).card : ℝ) with hc0
  have hconst : ∀ k : CosetKey n, ((compatible n k.1.1 k.1.2).card : ℝ) = c0 := by
    intro k; rw [hc0, compat_card_const n k k0]
  have hc0pos : 0 < c0 := by
    rw [hc0]
    exact_mod_cast Finset.card_pos.mpr (c1_compatible_nonempty n _ _ k0.2.1 k0.2.2.1 k0.2.2.2)
  have hTK : (Fintype.card (TKey n) : ℝ) = c0 * Fintype.card (CosetKey n) := by
    rw [hT]
    have h := double_count n (fun _ _ => (1 : ℝ))
    simp only [mul_one, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [← hS] at h
    rw [Finset.sum_congr rfl (fun A hA => by rw [hcardA A hA, hcardP A hA])] at h
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have e : (S.card : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ 2 =
        (S.card : ℝ) * (((2 ^ n - 1 : ℕ) : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ)) := by ring
    rw [e, h]
    ring
  have hTpos : (0 : ℝ) < Fintype.card (TKey n) := by
    rw [hTK]; exact mul_pos hc0pos (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨k0⟩)
  have hLHS : W5 n (fun A s t u v => ∑ z ∈ F, (Post A u v z).toReal *
      reTr ((Adv.B u v z.1 (ip u t + ip v s) ⊗ₖ Adv.C u v z.2 (ip u t + ip v s)) *
        Adv.Φ (cosetState A s t))) =
      (∑ x : TKey n, ∑ z ∈ F, w x.1.1 x.1.2.1 x.1.2.2 z * gz x.1.2.1 x.1.2.2 z) /
        Fintype.card (TKey n) := by
    rw [hstep, havg, triple_sum n (fun A u v => ∑ z ∈ F, w A u v z * gz u v z), hT]
  rw [hLHS]
  -- the truncated scheme with a dummy key
  have hw0 : ∀ A u v z, 0 ≤ w A u v z := fun A u v z => ENNReal.toReal_nonneg
  have hw1 : ∀ A u v, ∑ z ∈ F, w A u v z ≤ 1 := by
    intro A u v
    rw [hw]
    simp only
    rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top _ _)]
    have h1 : ∑ z ∈ F, Post A u v z ≤ 1 := by
      rw [← PMF.tsum_coe (Post A u v)]
      exact ENNReal.sum_le_tsum F
    have h2 : (∑ z ∈ F, Post A u v z).toReal ≤ (1 : ENNReal).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top h1
    simpa using h2
  let K' := TKey n × Option {z // z ∈ F}
  let p : K' → ℝ := fun k => match k.2 with
    | none => (1 - ∑ z ∈ F, w k.1.1.1 k.1.1.2.1 k.1.1.2.2 z) / Fintype.card (TKey n)
    | some z => w k.1.1.1 k.1.1.2.1 k.1.1.2.2 z.1 / Fintype.card (TKey n)
  have hp0 : ∀ k, 0 ≤ p k := by
    intro k
    rcases k with ⟨x, _ | z⟩
    · exact div_nonneg (by linarith [hw1 x.1.1 x.1.2.1 x.1.2.2]) hTpos.le
    · exact div_nonneg (hw0 _ _ _ _) hTpos.le
  have hpx : ∀ x : TKey n, ∑ o : Option {z // z ∈ F}, p (x, o) = 1 / Fintype.card (TKey n) := by
    intro x
    rw [Fintype.sum_option]
    show (1 - ∑ z ∈ F, w x.1.1 x.1.2.1 x.1.2.2 z) / Fintype.card (TKey n) +
      ∑ z : {z // z ∈ F}, w x.1.1 x.1.2.1 x.1.2.2 z.1 / Fintype.card (TKey n) = _
    rw [Finset.sum_coe_sort F (fun z => w x.1.1 x.1.2.1 x.1.2.2 z / Fintype.card (TKey n)),
      ← Finset.sum_div]
    field_simp
    ring
  have hp1 : ∑ k, p k = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hpx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  let Bd : ZMod 2 → Matrix (Fin Adv.dB) (Fin Adv.dB) ℂ := fun m => if m = 0 then 1 else 0
  let Cd : ZMod 2 → Matrix (Fin Adv.dC) (Fin Adv.dC) ℂ := fun m => if m = 0 then 1 else 0
  let A' : UEAdv K' (F2V (2 * n)) := ⟨Adv.dB, Adv.dC, Adv.Φ,
    fun k => match k.2 with
      | none => Bd
      | some z => Adv.B k.1.1.2.1 k.1.1.2.2 z.1.1,
    fun k => match k.2 with
      | none => Cd
      | some z => Adv.C k.1.1.2.1 k.1.1.2.2 z.1.2⟩
  have hBd : IsBinPOVM Bd := by
    refine ⟨fun b => ?_, ?_⟩
    · by_cases hb : b = 0
      · simp only [Bd, if_pos hb]; exact Matrix.PosSemidef.one
      · simp only [Bd, if_neg hb]; exact Matrix.PosSemidef.zero
    · simp [Bd]
  have hCd : IsBinPOVM Cd := by
    refine ⟨fun b => ?_, ?_⟩
    · by_cases hb : b = 0
      · simp only [Cd, if_pos hb]; exact Matrix.PosSemidef.one
      · simp only [Cd, if_neg hb]; exact Matrix.PosSemidef.zero
    · simp [Cd]
  have hA' : A'.Valid := by
    refine ⟨hAdv.1, fun k => ?_, fun k => ?_⟩
    · rcases k with ⟨x, _ | z⟩
      · exact hBd
      · exact hAdv.2.1 _ _ _
    · rcases k with ⟨x, _ | z⟩
      · exact hCd
      · exact hAdv.2.2 _ _ _
  obtain ⟨mm, E, _, hΦE⟩ := hAdv.1
  have hgd : ∀ x : TKey n, 0 ≤ ∑ m : ZMod 2, (1 / 2 : ℝ) * reTr ((Bd m ⊗ₖ Cd m) *
      Adv.Φ (((2 : ℂ) ^ (2 * n))⁻¹ • (1 + sgn m • (pauliX x.1.2.1 * pauliZ x.1.2.2)))) := by
    intro x
    apply Finset.sum_nonneg
    intro m _
    apply mul_nonneg (by norm_num)
    rw [hΦE]
    exact reTr_nonneg E _ ((hBd.1 m).kronecker (hCd.1 m)) _
      (rho_psd n _ _ (tlab x).2.1 (tkey_ip x) m)
  have hge : (∑ x : TKey n, ∑ z ∈ F, w x.1.1 x.1.2.1 x.1.2.2 z * gz x.1.2.1 x.1.2.2 z) /
      Fintype.card (TKey n) ≤
      uiWin (opFamilyScheme (fun k : K' => pauliX (tlab k.1).1.1 * pauliZ (tlab k.1).1.2) p) A' := by
    unfold uiWin
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [Fintype.sum_option]
    have hnone : 0 ≤ (opFamilyScheme (fun k : K' => pauliX (tlab k.1).1.1 * pauliZ (tlab k.1).1.2) p).key
        (x, none) * ∑ m : ZMod 2, (1 / 2 : ℝ) *
        reTr ((A'.B (x, none) m ⊗ₖ A'.C (x, none) m) *
          A'.Φ ((opFamilyScheme (fun k : K' => pauliX (tlab k.1).1.1 * pauliZ (tlab k.1).1.2) p).enc
            (x, none) m)) :=
      mul_nonneg (hp0 ((x, none) : K')) (hgd x)
    have hsome : ∑ z : {z // z ∈ F}, (opFamilyScheme (fun k : K' => pauliX (tlab k.1).1.1 *
        pauliZ (tlab k.1).1.2) p).key (x, some z) * ∑ m : ZMod 2, (1 / 2 : ℝ) *
        reTr ((A'.B (x, some z) m ⊗ₖ A'.C (x, some z) m) *
          A'.Φ ((opFamilyScheme (fun k : K' => pauliX (tlab k.1).1.1 * pauliZ (tlab k.1).1.2) p).enc
            (x, some z) m)) =
        (∑ z ∈ F, w x.1.1 x.1.2.1 x.1.2.2 z * gz x.1.2.1 x.1.2.2 z) / Fintype.card (TKey n) := by
      rw [Finset.sum_div]
      rw [← Finset.sum_coe_sort F (fun z => w x.1.1 x.1.2.1 x.1.2.2 z * gz x.1.2.1 x.1.2.2 z /
        Fintype.card (TKey n))]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      show w x.1.1 x.1.2.1 x.1.2.2 z.1 / Fintype.card (TKey n) * gz x.1.2.1 x.1.2.2 z.1 = _
      ring
    linarith
  have hbound := lemma11_gen (2 * n) (fun k : CosetKey n => pauliX k.1.1 * pauliZ k.1.2)
    (theta_pauli n) (fun k : K' => tlab k.1) p hp0 hp1 A' hA'
  refine le_trans hge (le_trans hbound (le_of_eq ?_))
  have hcnt : ∀ l : CosetKey n,
      ((Finset.univ.filter (fun k : TKey n => tlab k = l)).card : ℝ) = c0 := by
    intro l
    rw [Finset.card_filter]
    push_cast
    have h1 := triple_sum n (fun _ u v => if (u, v) = l.1 then (1 : ℝ) else 0)
    have h2 := double_count n (fun u v => if (u, v) = l.1 then (1 : ℝ) else 0)
    rw [h1] at h2
    have e : ∀ x : TKey n, (if tlab x = l then (1 : ℝ) else 0) =
        (if (x.1.2.1, x.1.2.2) = l.1 then (1 : ℝ) else 0) := by
      intro x
      by_cases h : tlab x = l
      · rw [if_pos h, if_pos (show ((x.1.2.1, x.1.2.2) : F2V (2 * n) × F2V (2 * n)) = l.1 from
          congrArg Subtype.val h)]
      · rw [if_neg h, if_neg (show ¬ (((x.1.2.1, x.1.2.2) : F2V (2 * n) × F2V (2 * n)) = l.1) from
          fun h' => h (Subtype.ext h'))]
    rw [Finset.sum_congr rfl (fun x _ => e x), h2]
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl, mul_one, hconst]
    · intro k _ hk
      rw [if_neg (fun h' => hk (Subtype.ext h')), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq : ∀ l : CosetKey n, ∑ k ∈ Finset.univ.filter (fun k : K' => tlab k.1 = l), p k =
      c0 / Fintype.card (TKey n) := by
    intro l
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have e : ∀ x : TKey n, ∑ o : Option {z // z ∈ F}, (if tlab (x, o).1 = l then p (x, o) else 0) =
        if tlab x = l then 1 / (Fintype.card (TKey n) : ℝ) else 0 := by
      intro x
      by_cases h : tlab x = l
      · simp only [h, if_true]; exact hpx x
      · simp only [h, if_false, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun x _ => e x), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, hcnt l]
    ring
  simp only [hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold epsDCMOE
  rw [hTK]
  have hK : (0 : ℝ) < Fintype.card (CosetKey n) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨k0⟩
  have hck := card_key n hn
  congr 2
  rw [← hck]
  field_simp

end A4C3

open A4C3 in
/-- **Corollary 3** (arXiv:2608.18841v2): Theorem 20 still holds when `B` and `C` additionally
receive classical information `(z_B, z_C) ← Post(A, u, v)` after the split. -/
theorem solution (n : ℕ) (hn : 1 ≤ n) {ZB ZC : Type}
    (Post : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → PMF (ZB × ZC))
    (Adv : MoEAdvPost n ZB ZC) (hAdv : Adv.Valid) :
    dcmoeWinPost Post Adv ≤ 1 / 2 + epsDCMOE n := by
  classical
  obtain ⟨mm, E, _, hΦE⟩ := hAdv.1
  have hf0 : ∀ (A : Finset (F2V (2 * n))) (s t u v : F2V (2 * n)) (z : ZB × ZC),
      0 ≤ (Post A u v z).toReal * reTr ((Adv.B u v z.1 (ip u t + ip v s) ⊗ₖ
        Adv.C u v z.2 (ip u t + ip v s)) * Adv.Φ (cosetState A s t)) := by
    intro A s t u v z
    apply mul_nonneg ENNReal.toReal_nonneg
    rw [hΦE]
    exact reTr_nonneg E _ (((hAdv.2.1 u v z.1).1 _).kronecker ((hAdv.2.2 u v z.2).1 _)) _
      (ketbra_psd _)
  exact W5_tsum_le n (fun A s t u v z => (Post A u v z).toReal * reTr ((Adv.B u v z.1
    (ip u t + ip v s) ⊗ₖ Adv.C u v z.2 (ip u t + ip v s)) * Adv.Φ (cosetState A s t))) hf0 _
    (fun F => trunc_bound n hn Post Adv hAdv F)
