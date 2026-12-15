-- Prove2me | solution 1 for CondEntanglement.dual_partyProduct
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:42:15.071071+00:00
-- url     : https://prove2.me/submissions/32e50232-0d4f-458f-b4e6-00372dd671a0

import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_1d.hex_c6.Def_QAlgorithms_Papers_Independent_Claimed50_P33

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P33
open scoped Matrix Kronecker ComplexOrder ComplexConjugate

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

section EV
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma md_aeval_eigen (A : Matrix n n ℂ) (v : n → ℂ) (μ : ℝ)
    (hv : A.mulVec v = (μ : ℂ) • v) (q : Polynomial ℝ) :
    (Polynomial.aeval A q).mulVec v = ((q.eval μ : ℝ) : ℂ) • v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, Matrix.add_mulVec, hp, hq, add_smul]
  | monomial m c =>
    have hpow : ∀ m : ℕ, (A ^ m).mulVec v = ((μ ^ m : ℝ) : ℂ) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul]
        push_cast; ring_nf
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have : (algebraMap ℝ (Matrix n n ℂ) c * A ^ m).mulVec v = ((c * μ ^ m : ℝ) : ℂ) • v := by
      rw [← Matrix.mulVec_mulVec, hpow]
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, ← Complex.coe_smul c, smul_smul]
      push_cast; rfl
    exact this

lemma md_cfc_eigen (A : Matrix n n ℂ) (hA : A.IsHermitian) (v : n → ℂ) (μ : ℝ)
    (hv : A.mulVec v = (μ : ℂ) • v) (f : ℝ → ℝ) :
    (cfc f A).mulVec v = ((f μ : ℝ) : ℂ) • v := by
  classical
  have hsa : IsSelfAdjoint A := hA
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  let σ : Finset ℝ := insert μ hfin.toFinset
  let q : Polynomial ℝ := Lagrange.interpolate σ id f
  have hq : ∀ x ∈ σ, q.eval x = f x := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hx
  have h1 : cfc f A = cfc (fun x => q.eval x) A := by
    apply cfc_congr
    intro x hx
    exact (hq x (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hx))).symm
  rw [h1, cfc_polynomial q A hsa, md_aeval_eigen A v μ hv q,
    hq μ (Finset.mem_insert_self _ _)]
end EV

lemma md_trace_cfc {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (V : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (hWV : W * V = 1) (hVW : V * W = 1) (μ : κ → ℝ)
    (hv : ∀ j, A *ᵥ (fun i => V i j) = (μ j : ℂ) • (fun i => V i j)) (f : ℝ → ℝ) :
    Matrix.trace (cfc f A) = ∑ j, ((f (μ j) : ℝ) : ℂ) := by
  have hcol : cfc f A * V = V * Matrix.diagonal (fun j => ((f (μ j) : ℝ) : ℂ)) := by
    ext i j
    have := congrFun (md_cfc_eigen A hA (fun i => V i j) (μ j) (hv j) f) i
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, this, mul_comm]
  calc Matrix.trace (cfc f A) = Matrix.trace (cfc f A * V * W) := by
        rw [Matrix.mul_assoc, hVW, Matrix.mul_one]
    _ = Matrix.trace (V * Matrix.diagonal (fun j => ((f (μ j) : ℝ) : ℂ)) * W) := by rw [hcol]
    _ = Matrix.trace (W * V * Matrix.diagonal (fun j => ((f (μ j) : ℝ) : ℂ))) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ j, ((f (μ j) : ℝ) : ℂ) := by rw [hWV, Matrix.one_mul, Matrix.trace_diagonal]

/-- entropy from a diagonalisation -/
lemma md_vn_diag {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (V : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (hWV : W * V = 1) (hVW : V * W = 1) (μ : κ → ℝ)
    (hAV : A * V = V * Matrix.diagonal (fun j => ((μ j : ℝ) : ℂ))) :
    vnEntropy A = -∑ j, μ j * Real.logb 2 (μ j) := by
  have hv : ∀ j, A *ᵥ (fun i => V i j) = (μ j : ℂ) • (fun i => V i j) := by
    intro j; ext i
    have := congrFun (congrFun hAV i) j
    rw [Matrix.mul_diagonal] at this
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [this, mul_comm]
  unfold vnEntropy
  rw [md_trace_cfc A hA V W hWV hVW μ hv, Complex.re_sum]
  simp

lemma md_herm_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
  have e := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  have h2 := congrArg (· * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) e
  
  rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
  rfl

lemma md_xlogx_mul (x y : ℝ) :
    x * y * Real.logb 2 (x * y) = y * (x * Real.logb 2 x) + x * (y * Real.logb 2 y) := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  rcases eq_or_ne y 0 with hy | hy
  · simp [hy]
  rw [Real.logb_mul hx hy]; ring

lemma md_trace_re_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X.trace.re = ∑ i, hX.eigenvalues i := by
  rw [hX.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

lemma md_vn_kron {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (e : τ ≃ ι × κ) (Z : Matrix τ τ ℂ) (hZ : Z = (X ⊗ₖ Y).submatrix e e) :
    vnEntropy Z = Y.trace.re * vnEntropy X + X.trace.re * vnEntropy Y := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  set U2 : Matrix κ κ ℂ := (hY.eigenvectorUnitary : Matrix κ κ ℂ) with hU2def
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU2 : star U2 * U2 = 1 := Unitary.coe_star_mul_self _
  have hU2' : U2 * star U2 = 1 := Unitary.coe_mul_star_self _
  set V : Matrix τ (ι × κ) ℂ := (U ⊗ₖ U2).submatrix e id
  set W : Matrix (ι × κ) τ ℂ := (star U ⊗ₖ star U2).submatrix id e
  have hWV : W * V = 1 := by
    simp only [W, V]
    rw [← Matrix.submatrix_mul _ _ id e id e.bijective, ← Matrix.mul_kronecker_mul, hU, hU2,
      Matrix.one_kronecker_one]
    simp
  have hVW : V * W = 1 := by
    simp only [W, V]
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, ← Matrix.mul_kronecker_mul, hU', hU2',
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hZH : Z.IsHermitian := by
    rw [hZ]; unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, hX.eq, hY.eq]
  have hD := md_herm_diag X hX
  have hD2 := md_herm_diag Y hY
  have hZV : Z * V = V * Matrix.diagonal (fun p : ι × κ =>
      (((hX.eigenvalues p.1 * hY.eigenvalues p.2 : ℝ)) : ℂ)) := by
    rw [hZ]
    simp only [V]
    rw [← Matrix.submatrix_mul _ _ e e id e.bijective, ← Matrix.mul_kronecker_mul, hD, hD2,
      Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal]
    rw [Matrix.submatrix_mul _ _ e id id Function.bijective_id]
    congr 1
    ext p q
    simp [Matrix.diagonal_apply]
  rw [md_vn_diag Z hZH V W hWV hVW _ hZV, md_vn_diag X hX U (star U) hU hU' _ hD,
    md_vn_diag Y hY U2 (star U2) hU2 hU2' _ hD2, md_trace_re_eig X hX, md_trace_re_eig Y hY,
    Fintype.sum_prod_type]
  simp_rw [md_xlogx_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring


namespace CEAux

variable {n : ℕ} {D F : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (F i)]

def splitE : RegisterBasis (fun i => D i × F i) ≃ RegisterBasis D × RegisterBasis F where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun z := fun i => (z.1 i, z.2 i)
  left_inv x := by ext <;> rfl
  right_inv z := by ext <;> rfl

def subE (s : Finset (Fin n)) :
    (SubBasis (fun i => D i × F i) s × Unit) ≃ (SubBasis D s × Unit) × (SubBasis F s × Unit) where
  toFun a := ((fun i => (a.1 i).1, ()), (fun i => (a.1 i).2, ()))
  invFun z := (fun i => (z.1.1 i, z.2.1 i), ())
  left_inv a := by obtain ⟨a1, a2⟩ := a; ext <;> rfl
  right_inv z := by obtain ⟨⟨a, u⟩, ⟨b, v⟩⟩ := z; ext <;> rfl

lemma sum4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → γ → ℂ) (g : β → δ → ℂ) :
    (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d) = ∑ p : α × β, ∑ q : γ × δ, f p.1 q.1 * g p.2 q.2 := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma ite_aux {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ↔ Q ∧ R) (a b : ℂ) :
    (if P then a * b else 0) = (if Q then a else 0) * (if R then b else 0) := by
  by_cases hQ : Q <;> by_cases hR : R <;> simp [h, hQ, hR]

lemma rm_prod (ρ : Matrix (RegisterBasis D) (RegisterBasis D) ℂ)
    (σ : Matrix (RegisterBasis F) (RegisterBasis F) ℂ) (s : Finset (Fin n)) :
    registerMarginal (trivialExtension (partyProduct ρ σ)) s =
      ((registerMarginal (trivialExtension ρ) s) ⊗ₖ (registerMarginal (trivialExtension σ) s)).submatrix
        (subE s) (subE s) := by
  ext a b
  simp only [registerMarginal, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, trivialExtension, partyProduct, subE, Equiv.coe_fn_mk]
  refine Eq.trans ?_ (sum4 _ _).symm
  refine Fintype.sum_equiv splitE _ _ (fun x => ?_)
  refine Fintype.sum_equiv splitE _ _ (fun y => ?_)
  simp only [splitE, Equiv.coe_fn_mk]
  have hk : ((∀ (i : Fin n) (hi : i ∈ s), x i = a.1 ⟨i, hi⟩ ∧ y i = b.1 ⟨i, hi⟩) ∧ ∀ i ∉ s, x i = y i) ↔
      (((∀ (i : Fin n) (hi : i ∈ s), (x i).1 = (a.1 ⟨i, hi⟩).1 ∧ (y i).1 = (b.1 ⟨i, hi⟩).1) ∧ ∀ i ∉ s, (x i).1 = (y i).1) ∧
      ((∀ (i : Fin n) (hi : i ∈ s), (x i).2 = (a.1 ⟨i, hi⟩).2 ∧ (y i).2 = (b.1 ⟨i, hi⟩).2) ∧ ∀ i ∉ s, (x i).2 = (y i).2)) := by
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨⟨fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩, ⟨fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩⟩
      · exact congrArg Prod.fst (hA i hi).1
      · exact congrArg Prod.fst (hA i hi).2
      · exact congrArg Prod.fst (hB i hi)
      · exact congrArg Prod.snd (hA i hi).1
      · exact congrArg Prod.snd (hA i hi).2
      · exact congrArg Prod.snd (hB i hi)
    · rintro ⟨⟨hA, hB⟩, ⟨hC, hD⟩⟩
      refine ⟨fun i hi => ⟨Prod.ext (hA i hi).1 (hC i hi).1, Prod.ext (hA i hi).2 (hC i hi).2⟩, fun i hi => Prod.ext (hB i hi) (hD i hi)⟩
  convert ite_aux hk (ρ (fun i => (x i).1) fun i => (y i).1) (σ (fun i => (x i).2) fun i => (y i).2) <;> exact if_congr Iff.rfl rfl rfl

section margin
variable {G : Fin n → Type} [∀ i, Fintype (G i)]

lemma rm_herm (ρ : Matrix (RegisterBasis G) (RegisterBasis G) ℂ) (hρ : ρ.IsHermitian) (s : Finset (Fin n)) :
    (registerMarginal (trivialExtension ρ) s).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, registerMarginal, trivialExtension, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hh : star (ρ y x) = ρ x y := by
    have := congrFun (congrFun hρ.eq x) y
    simpa [Matrix.conjTranspose_apply] using this
  by_cases h : (∀ (i : Fin n) (hi : i ∈ s), x i = a.1 ⟨i, hi⟩ ∧ y i = b.1 ⟨i, hi⟩) ∧ ∀ i ∉ s, x i = y i
  · have h' : (∀ (i : Fin n) (hi : i ∈ s), y i = b.1 ⟨i, hi⟩ ∧ x i = a.1 ⟨i, hi⟩) ∧ ∀ i ∉ s, y i = x i :=
      ⟨fun i hi => ⟨(h.1 i hi).2, (h.1 i hi).1⟩, fun i hi => (h.2 i hi).symm⟩
    rw [if_pos h, if_pos h', hh]
  · have h' : ¬ ((∀ (i : Fin n) (hi : i ∈ s), y i = b.1 ⟨i, hi⟩ ∧ x i = a.1 ⟨i, hi⟩) ∧ ∀ i ∉ s, y i = x i) := by
      rintro ⟨h1, h2⟩
      exact h ⟨fun i hi => ⟨(h1 i hi).2, (h1 i hi).1⟩, fun i hi => (h2 i hi).symm⟩
    rw [if_neg h, if_neg h']
    simp

lemma key_sum (ρ : Matrix (RegisterBasis G) (RegisterBasis G) ℂ) (s : Finset (Fin n))
    (x y : RegisterBasis G) :
    (∑ a : SubBasis G s,
      if (∀ (i : Fin n) (hi : i ∈ s), x i = a ⟨i, hi⟩ ∧ y i = a ⟨i, hi⟩) ∧ ∀ i ∉ s, x i = y i
        then ρ x y else 0) = if x = y then ρ x y else 0 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, Finset.sum_eq_single (show SubBasis G s from fun i => x i.1)]
    · rw [if_pos]
      exact ⟨fun i hi => ⟨rfl, rfl⟩, fun i hi => rfl⟩
    · intro a _ ha
      rw [if_neg]
      rintro ⟨h1, _⟩
      apply ha
      funext i
      exact ((h1 i.1 i.2).1).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hxy
    funext (i : Fin n)
    by_cases hi : i ∈ s
    · exact ((h1 i hi).1).trans ((h1 i hi).2).symm
    · exact h2 i hi

lemma rm_trace (ρ : Matrix (RegisterBasis G) (RegisterBasis G) ℂ) (s : Finset (Fin n)) :
    (registerMarginal (trivialExtension ρ) s).trace = ρ.trace := by
  unfold Matrix.trace Matrix.diag registerMarginal trivialExtension
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [key_sum]
  simp

end margin


lemma H_prod {n : ℕ} {D F : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (F i)]
    (ρ : Matrix (RegisterBasis D) (RegisterBasis D) ℂ)
    (σ : Matrix (RegisterBasis F) (RegisterBasis F) ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (s : Finset (Fin n)) :
    entropyAt (trivialExtension (partyProduct ρ σ)) s =
      entropyAt (trivialExtension ρ) s + entropyAt (trivialExtension σ) s := by
  unfold entropyAt
  have h := md_vn_kron _ _ (rm_herm ρ hρ.1.isHermitian s) (rm_herm σ hσ.1.isHermitian s)
    (subE s) _ (rm_prod ρ σ s)
  rw [rm_trace, rm_trace, hρ.2, hσ.2] at h
  simp only [Complex.one_re, one_mul] at h
  convert h using 3

end CEAux

open CEAux in
theorem solution {n : ℕ} {D F : Fin n → Type} [∀ i, Fintype (D i)]
    [∀ i, Fintype (F i)]
    (ρ : Matrix (RegisterBasis D) (RegisterBasis D) ℂ)
    (σ : Matrix (RegisterBasis F) (RegisterBasis F) ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    info .dual (partyProduct ρ σ) (singleParties n) ∅ =
      info .dual ρ (singleParties n) ∅ + info .dual σ (singleParties n) ∅ := by
  simp only [info, conditionalMultipartiteInformation]
  simp only [H_prod ρ σ hρ hσ, Finset.sum_add_distrib, mul_add]
  ring
