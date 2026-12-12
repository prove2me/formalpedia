-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P08.formationMarginal
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:48:58.723516+00:00
-- url     : https://prove2.me/submissions/aed1fc61-b3c9-4071-a604-ab32433985ba

import Definitions.hex_6e.hex_0b.Def_QAlgorithms_Papers_Independent_Information100_P08
import Theorems.hex_bb.hex_70.Thm_QAlgorithms_Papers_Independent_Gap48_P20_strongSubadditivity

/-!
Appendix F of arXiv:2610.04831v1. The finite-matrix entropy identities below use
spectral calculus. For the Gram-matrix argument and the partial-trace form of
strong subadditivity, see the accepted Prove2Me proofs of P08.relocation and
Gap48.P20.strongSubadditivity respectively.
-/

noncomputable section

open Matrix Polynomial QAlgorithms Real
open QAlgorithms.Papers.Independent.Information100.P08
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace FormationMarginalProof

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section MatrixIdentities

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma map_cfc_mat (φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ) (f : ℝ → ℝ) (A : Matrix m m ℂ)
    (hA : A.IsHermitian) : φ (cfc f A) = cfc f (φ A) := by
  have hA' : IsSelfAdjoint A := hA
  have hφ : IsSelfAdjoint (φ A) := by
    rw [IsSelfAdjoint, ← map_star, hA'.star_eq]
  exact StarAlgHomClass.map_cfc φ f A (A.finite_real_spectrum.continuousOn f) (LinearMap.continuous_of_finiteDimensional φ.toAlgHom.toLinearMap) hA' hφ

/-- reindexing as a star-algebra equivalence. -/
private def reind (e : m ≃ n) : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ where
  toFun M := reindex e e M
  map_one' := by simp
  map_mul' M N := by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  map_zero' := by simp
  map_add' M N := by ext i j; simp
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    ext i j; simp [Matrix.one_apply]
  map_star' M := by
    simp [star_eq_conjTranspose, Matrix.reindex_apply, conjTranspose_submatrix]

@[simp] private lemma reind_apply (e : m ≃ n) (M : Matrix m m ℂ) : reind e M = reindex e e M := rfl

private lemma trace_reind (e : m ≃ n) (M : Matrix m m ℂ) : (reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

private lemma vn_reind {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (M : Matrix m m ℂ) (hM : M.IsHermitian) :
    QAlgorithms.vnEntropy (reindex e e M) = QAlgorithms.vnEntropy M := by
  unfold QAlgorithms.vnEntropy
  have h := map_cfc_mat (reind e) (fun x : ℝ => x * Real.logb 2 x) M hM
  simp only [reind_apply] at h
  rw [← h, trace_reind]

end MatrixIdentities

private lemma roots_prod {κ : Type*} [Fintype κ] (ν : κ → ℂ) :
    (∏ j, (X - C (ν j))).roots = Multiset.map ν Finset.univ.val := by
  rw [Finset.prod_eq_multiset_prod]
  have : Multiset.map (fun j => X - C (ν j)) Finset.univ.val =
      Multiset.map (fun a => X - C a) (Multiset.map ν Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

private lemma sum_of_prod_eq {κ κ' : Type*} [Fintype κ] [Fintype κ'] (ν : κ → ℂ) (ν' : κ' → ℂ)
    (h : ∏ j, (X - C (ν j)) = ∏ j, (X - C (ν' j))) (g : ℂ → ℝ) :
    ∑ j, g (ν j) = ∑ j, g (ν' j) := by
  have h1 := congrArg Polynomial.roots h
  rw [roots_prod, roots_prod] at h1
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have a1 : Multiset.map (fun j => g (ν j)) Finset.univ.val =
      Multiset.map g (Multiset.map ν Finset.univ.val) := by rw [Multiset.map_map]; rfl
  have a2 : Multiset.map (fun j => g (ν' j)) Finset.univ.val =
      Multiset.map g (Multiset.map ν' Finset.univ.val) := by rw [Multiset.map_map]; rfl
  rw [a1, a2, h1]

private lemma vn_eig {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    QAlgorithms.vnEntropy A = ∑ i, -(hA.eigenvalues i * Real.logb 2 (hA.eigenvalues i)) := by
  unfold QAlgorithms.vnEntropy
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal,
    Complex.re_sum, ← Finset.sum_neg_distrib]
  simp

/-- `S(M Mᴴ) = S(Mᴴ M)`. -/
private theorem vn_mul_conj {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : QAlgorithms.vnEntropy (M * Mᴴ) = QAlgorithms.vnEntropy (Mᴴ * M) := by
  have hP : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M
  have hQ : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  rw [vn_eig hP, vn_eig hQ]
  let g : ℂ → ℝ := fun z => -(z.re * Real.logb 2 z.re)
  let ν : Fin (Fintype.card n) ⊕ m → ℂ := Sum.elim (fun _ => 0) fun i => (hP.eigenvalues i : ℂ)
  let ν' : Fin (Fintype.card m) ⊕ n → ℂ := Sum.elim (fun _ => 0) fun i => (hQ.eigenvalues i : ℂ)
  have hprod : ∏ j, (X - C (ν j)) = ∏ j, (X - C (ν' j)) := by
    simp only [ν, ν', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, map_zero, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e1 := hP.charpoly_eq
    have e2 := hQ.charpoly_eq
    have := charpoly_mul_comm' Mᴴ M
    have c1 : (∏ i, (X - C ((hP.eigenvalues i : ℝ) : ℂ))) = (M * Mᴴ).charpoly := by
      rw [e1]; rfl
    have c2 : (∏ i, (X - C ((hQ.eigenvalues i : ℝ) : ℂ))) = (Mᴴ * M).charpoly := by
      rw [e2]; rfl
    rw [c1, c2]
    exact this.symm
  have := sum_of_prod_eq ν ν' hprod g
  simp only [ν, ν', g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Complex.zero_re,
    zero_mul, neg_zero, Finset.sum_const_zero, zero_add, Complex.ofReal_re] at this
  exact this

private lemma vn_transpose {n : Type*} [Fintype n] [DecidableEq n] {N : Matrix n n ℂ}
    (hN : N.IsHermitian) : QAlgorithms.vnEntropy Nᵀ = QAlgorithms.vnEntropy N := by
  have hT : Nᵀ.IsHermitian := hN.transpose
  rw [vn_eig hT, vn_eig hN]
  have hprod : ∏ j, (X - C ((hT.eigenvalues j : ℝ) : ℂ)) = ∏ j, (X - C ((hN.eigenvalues j : ℝ) : ℂ)) := by
    have e1 := hT.charpoly_eq
    have e2 := hN.charpoly_eq
    have c1 : (∏ i, (X - C ((hT.eigenvalues i : ℝ) : ℂ))) = Nᵀ.charpoly := by rw [e1]; rfl
    have c2 : (∏ i, (X - C ((hN.eigenvalues i : ℝ) : ℂ))) = N.charpoly := by rw [e2]; rfl
    rw [c1, c2, charpoly_transpose]
  have := sum_of_prod_eq _ _ hprod (fun z => -(z.re * Real.logb 2 z.re))
  simpa using this

/-- complementary marginals of a pure state have equal entropy. -/
private theorem vn_pure_marginals {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ψ : EuclideanSpace ℂ (m × n)) :
    QAlgorithms.vnEntropy (traceRight (QAlgorithms.pureDensity ψ)) =
      QAlgorithms.vnEntropy (traceLeft (QAlgorithms.pureDensity ψ)) := by
  let M : Matrix m n ℂ := of fun x y => ψ (x, y)
  have e1 : traceRight (QAlgorithms.pureDensity ψ) = M * Mᴴ := by
    ext x x'; simp [traceRight, QAlgorithms.pureDensity, M, mul_apply]
  have e2 : traceLeft (QAlgorithms.pureDensity ψ) = (Mᴴ * M)ᵀ := by
    ext y y'; simp [traceLeft, QAlgorithms.pureDensity, M, mul_apply, mul_comm]
  rw [e1, e2, vn_transpose (isHermitian_conjTranspose_mul_self M), vn_mul_conj]

private lemma pd_psd {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) : (pureDensity v).PosSemidef := by
  have : pureDensity v = Matrix.vecMulVec (v : ι → ℂ) (star (v : ι → ℂ)) := by
    ext i j; simp [pureDensity, Matrix.vecMulVec_apply]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

private lemma pd_trace {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    (pureDensity v).trace = 1 := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [hv] at h
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.of_apply, Complex.mul_conj]
  have : ∑ i, ((Complex.normSq (v i) : ℝ) : ℂ) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [this, ← h]; simp

private lemma trace_right_trace {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix (P × Q) (P × Q) ℂ) :
    trace (traceRight M) = trace M := by
  simp [trace, traceRight, Fintype.sum_prod_type]

private lemma vn_negMulLog_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    vnEntropy A = ∑ i, negMulLog (hA.eigenvalues i) / log 2 := by
  rw [vn_eig hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Real.logb, negMulLog]
  ring

private lemma eig_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (htr : trace A = 1) : ∑ i, hA.eigenvalues i = 1 := by
  have h := hA.trace_eq_sum_eigenvalues
  rw [htr] at h
  have h2 : ((∑ i, hA.eigenvalues i : ℝ) : ℂ) = 1 := by rw [h]; push_cast; rfl
  exact_mod_cast h2

private lemma vn_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : 0 ≤ vnEntropy ρ := by
  rw [vn_negMulLog_sum hρ.1.1]
  refine Finset.sum_nonneg fun i _ => div_nonneg (Real.negMulLog_nonneg (hρ.1.eigenvalues_nonneg i)
    ?_) (Real.log_nonneg (by norm_num))
  rw [← eig_sum hρ.1.1 hρ.2]
  exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)

private lemma psd_smul {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : M.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) : ((c : ℂ) • M).PosSemidef := by
  have := hM.smul (show (0 : ℂ) ≤ (c : ℂ) from by exact_mod_cast hc)
  exact this

private def leftTraceMap (A B : Type*) [Fintype A] :
    Matrix (A × B) (A × B) ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun := traceLeft
  map_add' X Y := by ext; simp [traceLeft, Finset.sum_add_distrib]
  map_smul' p X := by ext; simp [traceLeft, Finset.smul_sum]

private def rightTraceMap (A B : Type*) [Fintype B] :
    Matrix (A × B) (A × B) ℂ →ₗ[ℝ] Matrix A A ℂ where
  toFun := traceRight
  map_add' X Y := by ext; simp [traceRight, Finset.sum_add_distrib]
  map_smul' p X := by ext; simp [traceRight, Finset.smul_sum]

private lemma leftTrace_psd {A B : Type*} [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : X.PosSemidef) : (traceLeft X).PosSemidef := by
  have eq : traceLeft X = ∑ a : A, X.submatrix (fun b => (a, b)) (fun b => (a, b)) := by
    ext; simp [traceLeft, Matrix.sum_apply]
  rw [eq]
  exact Matrix.posSemidef_sum _ fun a _ => hX.submatrix _

private lemma rightTrace_psd {A B : Type*} [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : X.PosSemidef) : (traceRight X).PosSemidef := by
  have eq : traceRight X = ∑ b : B, X.submatrix (fun a => (a, b)) (fun a => (a, b)) := by
    ext; simp [traceRight, Matrix.sum_apply]
  rw [eq]
  exact Matrix.posSemidef_sum _ fun b _ => hX.submatrix _

private lemma trace_left_trace {A B : Type*} [Fintype A] [Fintype B]
    (X : Matrix (A × B) (A × B) ℂ) : (traceLeft X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma leftTrace_density {A B : Type*} [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : IsDensityMatrix X) : IsDensityMatrix (traceLeft X) :=
  ⟨leftTrace_psd hX.1, (trace_left_trace X).trans hX.2⟩

private lemma rightTrace_density {A B : Type*} [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : IsDensityMatrix X) : IsDensityMatrix (traceRight X) :=
  ⟨rightTrace_psd hX.1, (trace_right_trace X).trans hX.2⟩

private lemma real_smul_psd {I : Type*} [Fintype I] {X : Matrix I I ℂ}
    (hX : X.PosSemidef) {w : ℝ} (hw : 0 ≤ w) : (w • X).PosSemidef := by
  simpa only [Complex.coe_smul] using psd_smul hX hw

private lemma trace_real_smul {I : Type*} [Fintype I] (w : ℝ) (X : Matrix I I ℂ) :
    (w • X).trace.re = w * X.trace.re := by
  simp [Matrix.trace_smul, Complex.real_smul]

private lemma density_sum {I J : Type*} [Fintype I] [Fintype J]
    (p : J → ℝ) (X : J → Matrix I I ℂ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hX : ∀ j, IsDensityMatrix (X j)) : IsDensityMatrix (∑ j, p j • X j) := by
  refine ⟨Matrix.posSemidef_sum _ (fun j _ => real_smul_psd (hX j).1 (hp j)), ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, (hX _).2, Complex.real_smul, mul_one]
  exact_mod_cast ht

private lemma pure_density {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) :
    IsDensityMatrix (pureDensity v) := ⟨pd_psd v, pd_trace v hv⟩

private lemma trace_re_nonneg {I : Type*} [Fintype I] {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    0 ≤ X.trace.re := by
  exact (Complex.nonneg_iff.mp hX.trace_nonneg).1

private lemma trace_re_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {X : Matrix I I ℂ} (hX : X.PosSemidef) (hz : X.trace.re = 0) : X = 0 := by
  apply hX.trace_eq_zero_iff.mp
  have ht := Complex.nonneg_iff.mp hX.trace_nonneg
  exact Complex.ext hz ht.2.symm

private lemma vn_one {I : Type*} [Fintype I] [DecidableEq I] :
    vnEntropy (1 : Matrix I I ℂ) = 0 := by simp [vnEntropy, cfc_one]

private lemma vn_smul {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℝ) {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    vnEntropy (t • X) = t * vnEntropy X + Real.negMulLog t / Real.log 2 * X.trace.re := by
  have hf (x : ℝ) : -(t * x * Real.logb 2 (t * x)) =
      t * -(x * Real.logb 2 x) + Real.negMulLog t / Real.log 2 * x := by
    rw [show -(t * x * Real.logb 2 (t * x)) = Real.negMulLog (t * x) / Real.log 2 by
      simp only [Real.logb, Real.negMulLog]; ring]
    rw [Real.negMulLog_mul]
    simp only [Real.negMulLog, Real.logb]
    ring
  have hself : IsSelfAdjoint X := hX
  have hs : cfc (fun x : ℝ => t * x) X = t • X := by
    exact cfc_const_mul_id t X hself
  rw [vn_eig hX, hX.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold vnEntropy
  rw [← hs, ← cfc_comp (fun x : ℝ => x * Real.logb 2 x) (fun x : ℝ => t * x) X hself
    (X.finite_real_spectrum.image _ |>.continuousOn _) (X.finite_real_spectrum.continuousOn _)]
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal,
    Complex.re_sum, ← Finset.sum_neg_distrib]
  simp [Function.comp_def, hf]

private lemma vn_blocks {Z J : Type*} [Fintype Z] [Fintype J] [DecidableEq Z] [DecidableEq J]
    (M : J → Matrix Z Z ℂ) (hM : ∀ j, (M j).IsHermitian) :
    vnEntropy (blockDiagonal M) = ∑ j, vnEntropy (M j) := by
  let f : ℝ → ℝ := fun x => x * Real.logb 2 x
  classical
  let A := blockDiagonal M
  let S := A.finite_real_spectrum.toFinset ∪ Finset.univ.biUnion
    (fun j => (M j).finite_real_spectrum.toFinset)
  let P := Lagrange.interpolate S id f
  have heval (x : ℝ) (hx : x ∈ S) : P.eval x = f x :=
    Lagrange.eval_interpolate_at_node (v := id) (r := f) (Set.injOn_id _) hx
  have hp (W : Matrix Z Z ℂ) (hW : W.IsHermitian) (hs : ∀ x ∈ spectrum ℝ W, x ∈ S) :
      cfc f W = aeval W P := by
    exact (cfc_congr (g := fun x => P.eval x) fun x hx => (heval x (hs x hx)).symm).trans
      (cfc_polynomial P W (show IsSelfAdjoint W from hW))
  have hA : A.IsHermitian := Matrix.isHermitian_blockDiagonal_iff.mpr hM
  have hAeq : cfc f A = aeval A P := by
    exact (cfc_congr (g := fun x => P.eval x) fun x hx =>
      (heval x (Finset.mem_union_left _ (by simpa using hx))).symm).trans
      (cfc_polynomial P A (show IsSelfAdjoint A from hA))
  have hj (j : J) : cfc f (M j) = aeval (M j) P := hp _ (hM j) fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      by simpa using hx⟩)
  have hb (P : ℝ[X]) : aeval A P = blockDiagonal (fun j => aeval (M j) P) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq, ← blockDiagonal_add]
      rfl
    | monomial k c =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul, A]
      rw [← blockDiagonal_pow, ← blockDiagonal_smul]
      rfl
  change -(cfc f A).trace.re = ∑ j, -(cfc f (M j)).trace.re
  simp_rw [hAeq, hb P, hj]
  rw [Matrix.trace_blockDiagonal, Complex.re_sum, Finset.sum_neg_distrib]

private lemma block_psd {Z J : Type*} [Fintype Z] [Fintype J] [DecidableEq Z] [DecidableEq J]
    (M : J → Matrix Z Z ℂ) (hM : ∀ j, (M j).PosSemidef) : (blockDiagonal M).PosSemidef := by
  open scoped MatrixOrder in
  have hn (j : J) : (0 : Matrix Z Z ℂ) ≤ M j := nonneg_iff_posSemidef.mpr (hM j)
  open scoped MatrixOrder in
  let S := fun j => CFC.sqrt (M j)
  open scoped MatrixOrder in
  have hstar (j : J) : (S j)ᴴ = S j :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M j))).1.eq
  open scoped MatrixOrder in
  have hsq (j : J) : S j * S j = M j := CFC.sqrt_mul_sqrt_self _ (hn j)
  have eq : blockDiagonal M = blockDiagonal S * (blockDiagonal S)ᴴ := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hstar, hsq]
  rw [eq]
  exact posSemidef_self_mul_conjTranspose _

private def traceMiddle {A J B : Type*} [Fintype J]
    (X : Matrix (A × (J × B)) (A × (J × B)) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => ∑ r, X (i.1, (r, i.2)) (j.1, (r, j.2))

private lemma vn_decEq {I : Type*} [Fintype I] (X : Matrix I I ℂ) (d d' : DecidableEq I) :
    @vnEntropy I _ d X = @vnEntropy I _ d' X := by
  rw [Subsingleton.elim d d']

private lemma ssa {A J B : Type*} [Fintype A] [Fintype J] [Fintype B]
    [DecidableEq A] [DecidableEq J] [DecidableEq B] [Nonempty A] [Nonempty J] [Nonempty B]
    (X : Matrix (A × (J × B)) (A × (J × B)) ℂ) (hX : IsDensityMatrix X) :
    0 ≤ vnEntropy (traceMiddle X) + vnEntropy (traceLeft X) -
      vnEntropy (traceLeft (traceLeft X)) - vnEntropy X := by
  open QAlgorithms.Papers.Independent.Gap48.P20 in
  have h := strongSubadditivity X hX
  -- The official lemma specifies each partial trace by the kept and forgotten projections.
  open QAlgorithms.Papers.Independent.Gap48.P20 in
  have e1 : redistributionMarginal X (fun p => (p.1, p.2.2)) (fun p => p.2.1) = traceMiddle X := by
    ext a b
    simp only [redistributionMarginal, traceMiddle, Fintype.sum_prod_type, Prod.ext_iff]
    simp [ite_and]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single b.1, Finset.sum_eq_single x, Finset.sum_eq_single b.2]
    all_goals (intros; simp_all)
    all_goals (intros; simp_all [eq_comm])
  open QAlgorithms.Papers.Independent.Gap48.P20 in
  have e2 : redistributionMarginal X (fun p => p.2) (fun p => p.1) = traceLeft X := by
    ext a b
    simp only [redistributionMarginal, traceLeft, Matrix.of_apply, Fintype.sum_prod_type, Prod.ext_iff]
    simp [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
  open QAlgorithms.Papers.Independent.Gap48.P20 in
  have e3 : redistributionMarginal X (fun p => p.2.2) (fun p => (p.1, p.2.1)) =
      traceLeft (traceLeft X) := by
    ext a b
    simp only [redistributionMarginal, traceLeft, Matrix.of_apply, Fintype.sum_prod_type, Prod.ext_iff]
    simp [ite_and]
    rw [Finset.sum_comm (s := Finset.univ (α := J))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    all_goals (intros; simp_all)
    all_goals (intros; simp_all [eq_comm])
  simp only [QAlgorithms.Papers.Independent.Gap48.P20.subsystemEntropy, e1, e2, e3] at h
  rw [vn_decEq (traceMiddle X) _ (inferInstance : DecidableEq (A × B)),
    vn_decEq (traceLeft X) _ (inferInstance : DecidableEq (J × B)),
    vn_decEq (traceLeft (traceLeft X)) _ (inferInstance : DecidableEq B),
    vn_decEq X _ (inferInstance : DecidableEq (A × (J × B)))] at h
  exact h

private lemma vn_cond_concave {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq J] [Nonempty A] [Nonempty B]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (X : J → Matrix (A × B) (A × B) ℂ) (hX : ∀ j, IsDensityMatrix (X j)) :
    ∑ j, w j * (vnEntropy (X j) - vnEntropy (traceLeft (X j))) ≤
      vnEntropy (∑ j, w j • X j) - vnEntropy (∑ j, w j • traceLeft (X j)) := by
  have : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at ht
  let e : (A × B) × J ≃ A × (J × B) :=
    ⟨fun p => (p.1.1, (p.2, p.1.2)), fun q => ((q.1, q.2.2), q.2.1), fun _ => rfl, fun _ => rfl⟩
  let swap : B × J ≃ J × B := Equiv.prodComm B J
  let Bl := blockDiagonal fun j => w j • X j
  let τ := reindex e e Bl
  have hBl : Bl.PosSemidef := block_psd _ fun j => real_smul_psd (hX j).1 (hw j)
  have hτ : IsDensityMatrix τ := by
    refine ⟨hBl.submatrix _, ?_⟩
    change (reindex e e Bl).trace = _
    rw [trace_reind, Matrix.trace_blockDiagonal]
    simp only [Matrix.trace_smul, (hX _).2, Complex.real_smul, mul_one]
    exact_mod_cast ht
  have e1 : traceMiddle τ = ∑ j, w j • X j := by
    ext a b
    simp [τ, Bl, e, traceMiddle, blockDiagonal_apply, Matrix.sum_apply]
  have e2 : traceLeft τ = reindex swap swap (blockDiagonal fun j => w j • traceLeft (X j)) := by
    ext a b
    simp only [traceLeft, τ, reindex_apply, submatrix_apply, of_apply, Bl, blockDiagonal_apply,
      e, swap, Equiv.coe_fn_symm_mk, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, Matrix.smul_apply]
    split_ifs <;> simp [Finset.smul_sum]
  have e3 : traceLeft (traceLeft τ) = ∑ j, w j • traceLeft (X j) := by
    rw [e2]
    ext a b
    simp [traceLeft, swap, blockDiagonal_apply, Matrix.sum_apply]
  have h1 : vnEntropy τ = ∑ j, (w j * vnEntropy (X j) + Real.negMulLog (w j) / Real.log 2) := by
    rw [vn_reind _ _ hBl.1, vn_blocks _ (fun j => (real_smul_psd (hX j).1 (hw j)).1)]
    congr 1; funext j
    rw [vn_smul _ (hX j).1.1, (hX j).2, Complex.one_re, mul_one]
  have hY := fun j => leftTrace_density (hX j)
  have h2 : vnEntropy (traceLeft τ) =
      ∑ j, (w j * vnEntropy (traceLeft (X j)) + Real.negMulLog (w j) / Real.log 2) := by
    rw [e2, vn_reind _ _ (block_psd _ fun j => real_smul_psd (hY j).1 (hw j)).1,
      vn_blocks _ (fun j => (real_smul_psd (hY j).1 (hw j)).1)]
    congr 1; funext j
    rw [vn_smul _ (hY j).1.1, (hY j).2, Complex.one_re, mul_one]
  have h := ssa τ hτ
  rw [e1, e3, h1, h2] at h
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib] at *
  linarith

private lemma vn_concave {A J : Type*} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    [Nonempty A] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (X : J → Matrix A A ℂ) (hX : ∀ j, IsDensityMatrix (X j)) :
    ∑ j, w j * vnEntropy (X j) ≤ vnEntropy (∑ j, w j • X j) := by
  let e : A ≃ A × (PUnit : Type) := (Equiv.prodPUnit A).symm
  let R := Matrix.reindexLinearEquiv ℝ ℂ e e
  have hmat (M : Matrix A A ℂ) : (R M).trace = M.trace := trace_reind e M
  have hnorm (M : Matrix A A ℂ) (hM : IsDensityMatrix M) : IsDensityMatrix (R M) :=
    ⟨hM.1.submatrix _, (hmat M).trans hM.2⟩
  have hunit (M : Matrix A A ℂ) (hM : M.trace = 1) : traceLeft (R M) = 1 := by
    ext i j
    have eq : traceLeft (R M) i j = M.trace := rfl
    rw [eq, hM]; simp
  have h := vn_cond_concave w hw ht (fun j => R (X j)) (fun j => hnorm _ (hX j))
  have hv (j : J) : vnEntropy (R (X j)) = vnEntropy (X j) := vn_reind e _ (hX j).1.1
  have hs : (∑ j, w j • R (X j)) = R (∑ j, w j • X j) := by
    rw [map_sum]
    rfl
  have ht' : (∑ j, w j • (1 : Matrix PUnit PUnit ℂ)) = 1 := by
    rw [← Finset.sum_smul, ht, one_smul]
  simp only [hv, fun j => hunit _ (hX j).2, vn_one, sub_zero, hs] at h
  rw [show (∑ j, w j • (1 : Matrix PUnit PUnit ℂ)) = 1 from ht', vn_one, sub_zero] at h
  have hm := density_sum w X hw ht hX
  exact (vn_reind e _ hm.1.1) ▸ h


section Roof

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]

private def weight (v : EuclideanSpace ℂ I) : ℝ := ‖v‖ ^ 2

private def normalize (v : EuclideanSpace ℂ I) : EuclideanSpace ℂ I := by
  classical
  exact if v = 0 then EuclideanSpace.single (Classical.choice (inferInstance : Nonempty I)) 1
    else ((‖v‖ : ℂ)⁻¹) • v

private lemma normalize_norm (v : EuclideanSpace ℂ I) : ‖normalize v‖ = 1 := by
  classical
  unfold normalize
  split_ifs with h
  · simp
  · have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hne]

private lemma weight_pd (v : EuclideanSpace ℂ I) :
    weight v • pureDensity (normalize v) = pureDensity v := by
  classical
  unfold normalize weight
  split_ifs with h
  · subst v
    ext i j
    simp [pureDensity]
  · have hne : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    ext i j
    simp only [pureDensity, Matrix.smul_apply, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
      map_mul, map_inv₀, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_pow]
    field_simp

private lemma pd_trace_weight (v : EuclideanSpace ℂ I) : (pureDensity v).trace.re = weight v := by
  rw [← weight_pd v, trace_real_smul, pd_trace _ (normalize_norm v), Complex.one_re, mul_one]

private def fromVectors (v : J → EuclideanSpace ℂ I) (ht : ∑ j, weight (v j) = 1) :
    PureEnsemble I where
  size := Fintype.card J
  prob j := weight (v ((Fintype.equivFin J).symm j))
  vector j := normalize (v ((Fintype.equivFin J).symm j))
  nonneg _ := sq_nonneg _
  total := (Equiv.sum_comp (Fintype.equivFin J).symm (weight ∘ v)).trans ht
  normalized _ := normalize_norm _

private lemma fromVectors_avg (v : J → EuclideanSpace ℂ I) (ht : ∑ j, weight (v j) = 1) :
    pureAverage (fromVectors v ht) = ∑ j, pureDensity (v j) := by
  unfold pureAverage
  simp only [fromVectors, weight_pd]
  exact Equiv.sum_comp (Fintype.equivFin J).symm (pureDensity ∘ v)

private lemma weight_sum_of_trace (v : J → EuclideanSpace ℂ I)
    (ht : (∑ j, pureDensity (v j)).trace = 1) : ∑ j, weight (v j) = 1 := by
  have eq := congrArg Complex.re ht
  simpa only [Matrix.trace_sum, Complex.re_sum, pd_trace_weight, Complex.one_re] using eq

private lemma pure_ensemble_exists {ρ : Matrix I I ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ e : PureEnsemble I, pureAverage e = ρ := by
  obtain ⟨k, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ.1
  let w : Fin k → EuclideanSpace ℂ I := fun j => WithLp.toLp 2 (v j)
  have hs : (∑ j, pureDensity (w j)) = ρ := by
    rw [hv]
    rfl
  exact ⟨fromVectors w (weight_sum_of_trace w (hs ▸ hρ.2)), (fromVectors_avg ..).trans hs⟩

end Roof

section Formation

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [Nonempty (A × C)]

private def pureCost (e : PureEnsemble (A × C)) : ℝ :=
  ∑ j, e.prob j * vnEntropy (traceRight (pureDensity (e.vector j)))

private def feasibleCosts (ρ : Matrix (A × C) (A × C) ℂ) : Set ℝ :=
  {r | ∃ e : PureEnsemble (A × C), pureAverage e = ρ ∧ r = pureCost e}

private lemma feasible_bdd (ρ : Matrix (A × C) (A × C) ℂ) : BddBelow (feasibleCosts ρ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨e, -, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (e.nonneg j)
    (vn_nonneg (rightTrace_density (pure_density _ (e.normalized j))))

private lemma form_le_cost {ρ : Matrix (A × C) (A × C) ℂ}
    (e : PureEnsemble (A × C)) (he : pureAverage e = ρ) : formation ρ ≤ pureCost e :=
  csInf_le (feasible_bdd ρ) ⟨e, he, rfl⟩

private lemma le_form {ρ : Matrix (A × C) (A × C) ℂ} (hρ : IsDensityMatrix ρ) (l : ℝ)
    (h : ∀ e : PureEnsemble (A × C), pureAverage e = ρ → l ≤ pureCost e) : l ≤ formation ρ := by
  obtain ⟨e, he⟩ := pure_ensemble_exists hρ
  exact le_csInf (s := feasibleCosts ρ) ⟨_, e, he, rfl⟩ (by rintro _ ⟨f, hf, rfl⟩; exact h f hf)

private lemma form_le_vectors {J : Type} [Fintype J]
    (ρ : Matrix (A × C) (A × C) ℂ) (hρ : IsDensityMatrix ρ)
    (v : J → EuclideanSpace ℂ (A × C)) (hs : ∑ j, pureDensity (v j) = ρ) :
    formation ρ ≤ ∑ j, weight (v j) * vnEntropy (traceRight (pureDensity (normalize (v j)))) := by
  let t := weight_sum_of_trace v (hs ▸ hρ.2)
  have h := form_le_cost (fromVectors v t) ((fromVectors_avg ..).trans hs)
  unfold pureCost at h
  exact (Equiv.sum_comp (Fintype.equivFin J).symm
    (fun j => weight (v j) * vnEntropy (traceRight (pureDensity (normalize (v j)))))) ▸ h

private def joinPure {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ht : ∑ j, w j = 1) (e : J → PureEnsemble (A × C)) : PureEnsemble (A × C) where
  size := Fintype.card (Σ j, Fin (e j).size)
  prob k := let v := (Fintype.equivFin (Σ j, Fin (e j).size)).symm k; w v.1 * (e v.1).prob v.2
  vector k := let v := (Fintype.equivFin (Σ j, Fin (e j).size)).symm k; (e v.1).vector v.2
  nonneg _ := mul_nonneg (hw _) ((e _).nonneg _)
  total := by
    rw [Equiv.sum_comp (Fintype.equivFin (Σ j, Fin (e j).size)).symm
      (fun v => w v.1 * (e v.1).prob v.2), Fintype.sum_sigma]
    simp only [← Finset.mul_sum, (e _).total, mul_one, ht]
  normalized _ := (e _).normalized _

private lemma form_convex {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (X : J → Matrix (A × C) (A × C) ℂ) (hX : ∀ j, IsDensityMatrix (X j)) :
    formation (∑ j, w j • X j) ≤ ∑ j, w j * formation (X j) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hnear (j : J) : ∃ e, pureAverage e = X j ∧ pureCost e < formation (X j) + ε := by
    obtain ⟨e, he⟩ := pure_ensemble_exists (hX j)
    obtain ⟨r, ⟨f, hf, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (s := feasibleCosts (X j))
      ⟨pureCost e, e, he, rfl⟩ (lt_add_of_pos_right (formation (X j)) hε)
    exact ⟨f, hf, hr⟩
  choose e he hnear using hnear
  let g := joinPure w hw ht e
  have ha : pureAverage g = ∑ j, w j • X j := by
    change (∑ k : Fin (Fintype.card (Σ j, Fin (e j).size)),
      let v := (Fintype.equivFin (Σ j, Fin (e j).size)).symm k
      (w v.1 * (e v.1).prob v.2) • pureDensity ((e v.1).vector v.2)) = _
    rw [Equiv.sum_comp (Fintype.equivFin (Σ j, Fin (e j).size)).symm
      (fun v => (w v.1 * (e v.1).prob v.2) • pureDensity ((e v.1).vector v.2)), Fintype.sum_sigma]
    simp only [mul_smul, ← Finset.smul_sum]
    change (∑ j, w j • pureAverage (e j)) = _
    simp only [he]
  have hg : pureCost g = ∑ j, w j * pureCost (e j) := by
    change (∑ k : Fin (Fintype.card (Σ j, Fin (e j).size)),
      let v := (Fintype.equivFin (Σ j, Fin (e j).size)).symm k
      (w v.1 * (e v.1).prob v.2) * vnEntropy (traceRight (pureDensity ((e v.1).vector v.2)))) = _
    unfold pureCost
    rw [Equiv.sum_comp (Fintype.equivFin (Σ j, Fin (e j).size)).symm
      (fun v => (w v.1 * (e v.1).prob v.2) * vnEntropy (traceRight (pureDensity ((e v.1).vector v.2)))),
      Fintype.sum_sigma]
    simp only [mul_assoc, ← Finset.mul_sum]
  calc
    formation (∑ j, w j • X j) ≤ pureCost g := form_le_cost g ha
    _ = _ := hg
    _ ≤ ∑ j, w j * (formation (X j) + ε) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hnear j).le (hw j)
    _ = (∑ j, w j * formation (X j)) + ε := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht, one_mul]

end Formation


section NormalizedMatrices

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

private def normalizeMatrix (X : Matrix I I ℂ) : Matrix I I ℂ :=
  if 0 < X.trace.re then X.trace.re⁻¹ • X else pureDensity (normalize (0 : EuclideanSpace ℂ I))

private lemma normalizeMatrix_density {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    IsDensityMatrix (normalizeMatrix X) := by
  unfold normalizeMatrix
  split_ifs with h
  · refine ⟨real_smul_psd hX (inv_nonneg.mpr h.le), ?_⟩
    have ht : X.trace = (X.trace.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm
    have hne : (X.trace.re : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv]
    nth_rw 2 [ht]
    exact inv_mul_cancel₀ hne
  · exact pure_density _ (normalize_norm _)

private lemma trace_smul_normalizeMatrix {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    X.trace.re • normalizeMatrix X = X := by
  unfold normalizeMatrix
  split_ifs with h
  · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  · have hz := le_antisymm (le_of_not_gt h) (trace_re_nonneg hX)
    rw [hz, zero_smul, trace_re_eq_zero hX hz]

private lemma wvn_sum_le {J : Type*} [Fintype J] [DecidableEq J]
    (X : J → Matrix I I ℂ) (hX : ∀ j, (X j).PosSemidef) :
    (∑ j, (X j).trace.re * vnEntropy (normalizeMatrix (X j))) ≤
      (∑ j, X j).trace.re * vnEntropy (normalizeMatrix (∑ j, X j)) := by
  let q := (∑ j, X j).trace.re
  have hq : q = ∑ j, (X j).trace.re := by simp [q, Matrix.trace_sum, Complex.re_sum]
  have hq0 : 0 ≤ q := by rw [hq]; exact Finset.sum_nonneg fun j _ => trace_re_nonneg (hX j)
  change _ ≤ q * _
  by_cases h : 0 < q
  · let p := fun j => q⁻¹ * (X j).trace.re
    have hp (j : J) : 0 ≤ p j := mul_nonneg (inv_nonneg.mpr h.le) (trace_re_nonneg (hX j))
    have ht : ∑ j, p j = 1 := by simp only [p, ← Finset.mul_sum, ← hq, inv_mul_cancel₀ h.ne']
    have hs : ∑ j, p j • normalizeMatrix (X j) = normalizeMatrix (∑ j, X j) := by
      simp only [p, mul_smul, trace_smul_normalizeMatrix (hX _), ← Finset.smul_sum]
      unfold normalizeMatrix
      rw [if_pos h]
    have hc := vn_concave p hp ht _ (fun j => normalizeMatrix_density (hX j))
    have hl := mul_le_mul_of_nonneg_left hc hq0
    rw [hs, Finset.mul_sum] at hl
    simpa only [p, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul] using hl
  · have hz : q = 0 := le_antisymm (le_of_not_gt h) hq0
    have htr (j : J) : (X j).trace.re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => trace_re_nonneg (hX j))).mp
        (hq ▸ hz) j (Finset.mem_univ _)
    simp only [hz, htr, zero_mul, Finset.sum_const_zero, le_refl]

end NormalizedMatrices

section Measurements

variable {T D : Type} [Fintype T] [Fintype D] [DecidableEq T] [DecidableEq D]

/-- Contract with the conjugate of a column of a square root of a POVM effect. -/
private def contract (u : D → ℂ) : Matrix T (T × D) ℂ :=
  Matrix.of fun t p => if t = p.1 then conj (u p.2) else 0

private lemma contract_matrix (ρ : Matrix (T × D) (T × D) ℂ) (u : D → ℂ) (t t' : T) :
    (contract (T := T) u * ρ * (contract (T := T) u)ᴴ) t t' =
      ∑ d : D, ∑ d' : D, (u d * conj (u d')) * ρ (t,d') (t',d) := by
  simp only [Matrix.mul_apply, contract, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, RCLike.star_def]
  simp only [apply_ite (starRingEnd ℂ), starRingEnd_self_apply, map_zero,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
  ring

private def columnVector (v : EuclideanSpace ℂ (T × D)) (u : D → ℂ) : EuclideanSpace ℂ T :=
  WithLp.toLp 2 fun t => ∑ d, conj (u d) * v (t,d)

private lemma contract_pure (v : EuclideanSpace ℂ (T × D)) (u : D → ℂ) :
    contract (T := T) u * pureDensity v * (contract (T := T) u)ᴴ = pureDensity (columnVector v u) := by
  ext i j
  rw [contract_matrix]
  simp only [pureDensity, Matrix.of_apply, columnVector, PiLp.toLp_apply, map_sum, map_mul,
    starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
  ring

open scoped MatrixOrder in
private def effectRoot (M : Matrix D D ℂ) : Matrix D D ℂ := CFC.sqrt M

open scoped MatrixOrder in
private lemma effectRoot_mul (M : Matrix D D ℂ) (hM : M.PosSemidef) :
    effectRoot M * (effectRoot M)ᴴ = M := by
  unfold effectRoot
  have h : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).1.eq
  rw [h]
  exact CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM)

private lemma measuredBranch_columns (ρ : Matrix (T × D) (T × D) ℂ)
    (M : Matrix D D ℂ) (U : Matrix D D ℂ) (hU : U * Uᴴ = M) :
    measuredBranch ρ M = ∑ k : D, contract (T := T) (fun d => U d k) * ρ * (contract (T := T) (fun d => U d k))ᴴ := by
  ext i j
  simp only [Matrix.sum_apply, contract_matrix]
  simp only [measuredBranch, ← hU, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  calc
    _ = ∑ k : D, ∑ d : D, ∑ d' : D, U d k * star (U d' k) * ρ (i, d') (j, d) := by
      let f (d' d k : D) := U d k * star (U d' k) * ρ (i, d') (j, d)
      change (∑ d, ∑ d', ∑ k, f d' d k) = ∑ k, ∑ d, ∑ d', f d' d k
      calc
        _ = ∑ d, ∑ k, ∑ d', f d' d k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := rfl

private lemma measuredBranch_psd {ρ : Matrix (T × D) (T × D) ℂ} {M : Matrix D D ℂ}
    (hρ : ρ.PosSemidef) (hM : M.PosSemidef) : (measuredBranch ρ M).PosSemidef := by
  rw [measuredBranch_columns ρ M _ (effectRoot_mul _ hM)]
  exact Matrix.posSemidef_sum _ fun j _ => hρ.mul_mul_conjTranspose_same _

private lemma measuredBranch_sum {J : Type*} [Fintype J]
    (ρ : Matrix (T × D) (T × D) ℂ) (M : J → Matrix D D ℂ) (hM : ∑ j, M j = 1) :
    ∑ j, measuredBranch ρ (M j) = traceRight ρ := by
  have hh (a b : D) : ∑ j, M j a b = (1 : Matrix D D ℂ) a b := by
    rw [← Matrix.sum_apply, hM]
  ext i j
  simp only [Matrix.sum_apply, measuredBranch, traceRight]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := J)), ← Finset.sum_mul, hh]
  simp [Matrix.one_apply, ite_mul]

end Measurements

section PairMarginals

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

private def firstPairMap : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ →ₗ[ℝ]
    Matrix (A × C) (A × C) ℂ where
  toFun := firstPair
  map_add' X Y := by ext; simp [firstPair, Finset.sum_add_distrib]
  map_smul' r X := by ext; simp [firstPair, Finset.smul_sum]

private def secondPairMap : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ →ₗ[ℝ]
    Matrix (B × D) (B × D) ℂ where
  toFun := secondPair
  map_add' X Y := by ext; simp [secondPair, Finset.sum_add_distrib]
  map_smul' r X := by ext; simp [secondPair, Finset.smul_sum]

private def pairShuffle : ((A × B) × (C × D)) ≃ ((A × C) × (B × D)) :=
  ⟨fun x => ((x.1.1, x.2.1),(x.1.2,x.2.2)), fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),
    fun _ => rfl, fun _ => rfl⟩

private lemma reindex_density {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) {X : Matrix I I ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (reindex e e X) := by
  classical
  exact ⟨hX.1.submatrix _, (trace_reind e X).trans hX.2⟩

private lemma firstPair_density {X : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ}
    (hX : IsDensityMatrix X) : IsDensityMatrix (firstPair X) := by
  have eq : firstPair X = traceRight (reindex pairShuffle pairShuffle X) := by
    ext i j; simp only [firstPair, traceRight, Fintype.sum_prod_type]; rfl
  rw [eq]
  exact rightTrace_density (reindex_density _ hX)

private lemma secondPair_density {X : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ}
    (hX : IsDensityMatrix X) : IsDensityMatrix (secondPair X) := by
  have eq : secondPair X = traceLeft (reindex pairShuffle pairShuffle X) := by
    ext i j; simp only [secondPair, traceLeft, Matrix.of_apply, Fintype.sum_prod_type]; rfl
  rw [eq]
  exact leftTrace_density (reindex_density _ hX)

end PairMarginals

section Discard

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty A] [Nonempty C]

private def discardB : Matrix ((A × B) × C) ((A × B) × C) ℂ →ₗ[ℝ] Matrix (A × C) (A × C) ℂ where
  toFun X := Matrix.of fun i j => ∑ b, X ((i.1, b), i.2) ((j.1, b), j.2)
  map_add' X Y := by ext; simp [Matrix.add_apply, Finset.sum_add_distrib, Matrix.of_apply]
  map_smul' r X := by ext; simp [Matrix.smul_apply, Finset.smul_sum, Matrix.of_apply]

private lemma discardB_apply (X : Matrix ((A × B) × C) ((A × B) × C) ℂ) (i j : A × C) :
    discardB X i j = ∑ b, X ((i.1,b),i.2) ((j.1,b),j.2) := rfl

private def discardSwap : ((A × B) × C) ≃ ((A × C) × B) :=
  ⟨fun x => ((x.1.1,x.2),x.1.2), fun x => ((x.1.1,x.2),x.1.2), fun _ => rfl, fun _ => rfl⟩

private lemma discard_density {X : Matrix ((A × B) × C) ((A × B) × C) ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (discardB X) :=
  rightTrace_density (reindex_density (discardSwap (A := A) (B := B) (C := C)) hX)

private lemma form_discard_pure (v : EuclideanSpace ℂ ((A × B) × C)) (hv : ‖v‖ = 1) :
    formation (discardB (pureDensity v)) ≤ vnEntropy (traceRight (pureDensity v)) := by
  let u (b : B) : EuclideanSpace ℂ (A × C) := WithLp.toLp 2 fun p => v ((p.1,b),p.2)
  have huv : (∑ b, pureDensity (u b)) = discardB (pureDensity v) := by
    ext i j
    simp only [Matrix.sum_apply, pureDensity, Matrix.of_apply, discardB_apply, u, PiLp.toLp_apply]
  have hD := discard_density (pure_density v hv)
  have ht := weight_sum_of_trace u (huv ▸ hD.2)
  have hsplit : (∑ b, weight (u b) • traceLeft (pureDensity (normalize (u b)))) =
      traceLeft (pureDensity v) := by
    change (∑ b, weight (u b) • leftTraceMap A C (pureDensity (normalize (u b)))) = _
    simp only [← map_smul, weight_pd, ← map_sum, huv]
    ext i j
    change traceLeft (discardB (pureDensity v)) i j = _
    simp only [traceLeft, Matrix.of_apply, Fintype.sum_prod_type, discardB_apply]
  have hS := vn_concave (weight ∘ u) (fun _ => sq_nonneg _) ht
    (fun b => traceLeft (pureDensity (normalize (u b))))
    (fun b => leftTrace_density (pure_density _ (normalize_norm (u b))))
  simp only [Function.comp_apply] at hS
  rw [hsplit] at hS
  have hF := form_le_vectors _ hD u huv
  simp_rw [vn_pure_marginals] at hF ⊢
  exact hF.trans hS

end Discard

section MeasuredCorrelation

variable {B D : Type} [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
  [Nonempty B] [Nonempty D]

private def branchCost (X : Matrix B B ℂ) : ℝ :=
  X.trace.re * vnEntropy (normalizeMatrix X)

private lemma branchCost_eq (X : Matrix B B ℂ) (hX : X.PosSemidef) :
    branchCost X = (if 0 < X.trace.re then X.trace.re * vnEntropy (X.trace.re⁻¹ • X) else 0) := by
  unfold branchCost normalizeMatrix
  by_cases h : 0 < X.trace.re
  · simp [h]
  · have hz := le_antisymm (le_of_not_gt h) (trace_re_nonneg hX)
    simp [hz]

private lemma branchCost_scale (w : ℝ) (hw : 0 ≤ w) (X : Matrix B B ℂ) (hX : IsDensityMatrix X) :
    branchCost (w • X) = w * vnEntropy X := by
  have htr : (w • X).trace.re = w := by rw [trace_real_smul, hX.2, Complex.one_re, mul_one]
  rw [branchCost_eq _ (real_smul_psd hX.1 hw), htr]
  by_cases h : 0 < w
  · rw [if_pos h, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  · have hz := le_antisymm (le_of_not_gt h) hw
    simp [hz]

private def povmCost (ρ : Matrix (B × D) (B × D) ℂ) {J : Type*} [Fintype J]
    (M : J → Matrix D D ℂ) : ℝ :=
  vnEntropy (traceRight ρ) - ∑ j, branchCost (measuredBranch ρ (M j))

private def correlationCosts (ρ : Matrix (B × D) (B × D) ℂ) : Set ℝ :=
  {r | ∃ k : ℕ, ∃ M : Fin k → Matrix D D ℂ, IsPOVM M ∧ r = povmCost ρ M}

private lemma correlation_eq (ρ : Matrix (B × D) (B × D) ℂ) (hρ : ρ.PosSemidef) :
    measuredCorrelation ρ = sSup (correlationCosts ρ) := by
  unfold measuredCorrelation
  congr 1
  ext r
  constructor <;> rintro ⟨k, M, hM, rfl⟩ <;> refine ⟨k, M, hM, ?_⟩ <;>
    simp only [povmCost, fun j => branchCost_eq _ (measuredBranch_psd hρ (hM.1 j))]

private lemma corr_costs_nonempty (ρ : Matrix (B × D) (B × D) ℂ) : (correlationCosts ρ).Nonempty := by
  let M : Fin 1 → Matrix D D ℂ := fun _ => 1
  exact ⟨_, 1, M, ⟨fun _ => Matrix.PosSemidef.one, by simp [M]⟩, rfl⟩

end MeasuredCorrelation

section CoarseBranches

variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]

private lemma branchCost_nonneg {X : Matrix A A ℂ} (hX : X.PosSemidef) : 0 ≤ branchCost X :=
  mul_nonneg (trace_re_nonneg hX) (vn_nonneg (normalizeMatrix_density hX))

private lemma conditional_branch_bound {J : Type} [Fintype J] [DecidableEq J]
    (X : J → Matrix (A × B) (A × B) ℂ) (hX : ∀ j, (X j).PosSemidef)
    (havg : IsDensityMatrix (∑ j, X j)) :
    (∑ j, branchCost (X j)) + vnEntropy (traceLeft (∑ j, X j)) -
      (∑ j, branchCost (traceLeft (X j))) ≤ vnEntropy (∑ j, X j) := by
  let p := fun j => (X j).trace.re
  let Y := fun j => normalizeMatrix (X j)
  have hp (j : J) : 0 ≤ p j := trace_re_nonneg (hX j)
  have ht : ∑ j, p j = 1 := by
    simpa only [p, Matrix.trace_sum, Complex.re_sum, Complex.one_re] using congrArg Complex.re havg.2
  have hY (j : J) : IsDensityMatrix (Y j) := normalizeMatrix_density (hX j)
  have eq (j : J) : p j • Y j = X j := trace_smul_normalizeMatrix (hX j)
  have eqB (j : J) : p j • traceLeft (Y j) = traceLeft (X j) := by
    change p j • leftTraceMap A B (Y j) = leftTraceMap A B (X j)
    rw [← map_smul, eq]
  have hc := vn_cond_concave p hp ht Y hY
  simp only [eq, eqB, mul_sub, Finset.sum_sub_distrib] at hc
  have lhs (j : J) : branchCost (X j) = p j * vnEntropy (Y j) := rfl
  have rhs (j : J) : branchCost (traceLeft (X j)) = p j * vnEntropy (traceLeft (Y j)) := by
    rw [← eqB j, branchCost_scale _ (hp j) _ (leftTrace_density (hY j))]
  have equ : ∑ j, traceLeft (X j) = traceLeft (∑ j, X j) :=
    (map_sum (leftTraceMap A B) X Finset.univ).symm
  simp only [lhs, rhs, ← equ]
  linarith

private lemma branch_refinement {J : Type} [Fintype J] [DecidableEq J]
    (p : J → ℝ) (Y : J → Matrix A A ℂ) (hp : ∀ j, 0 ≤ p j) (hY : ∀ j, IsDensityMatrix (Y j)) :
    (∑ j, p j * vnEntropy (Y j)) ≤ branchCost (∑ j, p j • Y j) := by
  let Z := fun j => p j • Y j
  have hc := wvn_sum_le Z (fun j => real_smul_psd (hY j).1 (hp j))
  change (∑ j, branchCost (Z j)) ≤ branchCost (∑ j, Z j) at hc
  simpa only [Z, fun j => branchCost_scale (p j) (hp j) (Y j) (hY j)] using hc

end CoarseBranches

section PureInequality

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

private def reassocVector (v : EuclideanSpace ℂ ((A × B) × (C × D))) :
    EuclideanSpace ℂ (((A × B) × C) × D) :=
  WithLp.toLp 2 fun p => v (p.1.1,(p.1.2,p.2))

private lemma measured_grouped {J : Type} [Fintype J]
    (v : EuclideanSpace ℂ ((A × B) × (C × D))) (M : J → Matrix D D ℂ) (x : J) :
    traceLeft (traceRight (measuredBranch (pureDensity (reassocVector v)) (M x))) =
      measuredBranch (secondPair (pureDensity v)) (M x) := by
  ext i j
  simp only [traceLeft, traceRight, Matrix.of_apply, measuredBranch, secondPair, pureDensity,
    reassocVector, PiLp.toLp_apply]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := C)) (t := Finset.univ (α := D))]
  rw [Finset.sum_comm (s := Finset.univ (α := A)) (t := Finset.univ (α := D))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := A)) (t := Finset.univ (α := D))]

private lemma pure_povm_bound {J : Type} [Fintype J] [DecidableEq J]
    (v : EuclideanSpace ℂ ((A × B) × (C × D))) (hv : ‖v‖ = 1)
    (M : J → Matrix D D ℂ) (hM : IsPOVM M) :
    formation (firstPair (pureDensity v)) + povmCost (secondPair (pureDensity v)) M ≤
      vnEntropy (traceRight (pureDensity v)) := by
  -- Each coarse outcome is the sum of its rank-one columns.
  let W (x : J) := measuredBranch (pureDensity (reassocVector v)) (M x)
  let X (x : J) := traceRight (W x)
  let z (x : J) (k : D) := columnVector (reassocVector v) (fun d => effectRoot (M x) d k)
  let p (x : J) (k : D) := weight (z x k)
  let y (x : J) (k : D) := normalize (z x k)
  have zW (x : J) : (∑ k, pureDensity (z x k)) = W x := by
    simpa only [W, z, contract_pure] using
      (measuredBranch_columns (pureDensity (reassocVector v)) (M x) _ (effectRoot_mul _ (hM.1 x))).symm
  have hW : ∑ x, W x = traceRight (pureDensity (reassocVector v)) := measuredBranch_sum _ M hM.2
  have hX (x : J) : (X x).PosSemidef := rightTrace_psd (measuredBranch_psd (pd_psd _) (hM.1 x))
  have hp (x : J) (k : D) : 0 ≤ p x k := sq_nonneg _
  have hY (x : J) (k : D) : IsDensityMatrix (pureDensity (y x k)) := pure_density _ (normalize_norm _)
  have hy (x : J) (k : D) : p x k • pureDensity (y x k) = pureDensity (z x k) := weight_pd _
  have hSumX : ∑ x, X x = traceRight (pureDensity v) := by
    change (∑ x, rightTraceMap (A × B) C (W x)) = _
    rw [← map_sum, hW]
    ext i j
    change traceRight (traceRight (pureDensity (reassocVector v))) i j = _
    simp only [traceRight, pureDensity, Matrix.of_apply, Fintype.sum_prod_type,
      reassocVector, PiLp.toLp_apply]
  have hSumD : (∑ x, ∑ k, p x k • discardB (pureDensity (y x k))) = firstPair (pureDensity v) := by
    simp only [← map_smul, hy, ← map_sum, zW, hW]
    ext i j
    simp only [discardB_apply, firstPair, traceRight, pureDensity, Matrix.of_apply,
      reassocVector, PiLp.toLp_apply]
  have hSump : ∑ x : J × D, p x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have h := congrArg (fun R : Matrix (A × C) (A × C) ℂ => R.trace.re) hSumD
    have hs (x : J) (k : D) : (p x k • discardB (pureDensity (y x k))).trace.re = p x k := by
      rw [trace_real_smul, (discard_density (hY x k)).2, Complex.one_re, mul_one]
    simpa only [Matrix.trace_sum, Complex.re_sum, hs, (firstPair_density (pure_density v hv)).2,
      Complex.one_re] using h
  -- Discarding B₂ in each pure refinement leaves an ensemble for the first pair.
  have hform := form_convex (fun x : J × D => p x.1 x.2) (fun x => hp x.1 x.2) hSump
    (fun x => discardB (pureDensity (y x.1 x.2))) (fun x => discard_density (hY x.1 x.2))
  rw [Fintype.sum_prod_type, hSumD, Fintype.sum_prod_type] at hform
  have hcoarse (x : J) :
      (∑ k, p x k * vnEntropy (traceRight (pureDensity (y x k)))) ≤ branchCost (X x) := by
    have eq : (∑ k, p x k • traceRight (pureDensity (y x k))) = X x := by
      change (∑ k, p x k • rightTraceMap (A × B) C (pureDensity (y x k))) = _
      simp only [← map_smul, hy, ← map_sum, zW, X]
      rfl
    rw [← eq]
    exact branch_refinement (p x) _ (hp x) (fun k => rightTrace_density (hY x k))
  have hsum : formation (firstPair (pureDensity v)) ≤ ∑ x, branchCost (X x) := by
    refine hform.trans (Finset.sum_le_sum fun x _ => (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (form_discard_pure _ (normalize_norm (z x k))) (hp x k)).trans (hcoarse x))
  have grouped (x : J) : traceLeft (X x) = measuredBranch (secondPair (pureDensity v)) (M x) :=
    measured_grouped v M x
  have hB : traceLeft (∑ x, X x) = traceRight (secondPair (pureDensity v)) := by
    change leftTraceMap A B (∑ x, X x) = _
    rw [map_sum]
    change (∑ x, traceLeft (X x)) = _
    simp only [grouped, measuredBranch_sum _ M hM.2]
  -- The coarse outcome loses Holevo information when B₁ is discarded.
  have hcond := conditional_branch_bound X hX (hSumX ▸ rightTrace_density (pure_density v hv))
  rw [hB, hSumX] at hcond
  simp only [grouped] at hcond
  unfold povmCost
  linarith

private lemma pure_inequality (v : EuclideanSpace ℂ ((A × B) × (C × D))) (hv : ‖v‖ = 1) :
    formation (firstPair (pureDensity v)) + measuredCorrelation (secondPair (pureDensity v)) ≤
      vnEntropy (traceRight (pureDensity v)) := by
  let ρ := secondPair (pureDensity v)
  have hρ := secondPair_density (pure_density v hv)
  rw [correlation_eq ρ hρ.1, ← le_sub_iff_add_le']
  refine csSup_le (corr_costs_nonempty ρ) ?_
  rintro _ ⟨k, M, hM, rfl⟩
  exact le_sub_iff_add_le'.2 (pure_povm_bound v hv M hM)

end PureInequality

section FinalRoof

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

private lemma corr_nonneg (ρ : Matrix (B × D) (B × D) ℂ) (hρ : IsDensityMatrix ρ) :
    0 ≤ measuredCorrelation ρ := by
  rw [correlation_eq ρ hρ.1]
  have hb : BddAbove (correlationCosts ρ) := by
    refine ⟨vnEntropy (traceRight ρ), ?_⟩
    rintro _ ⟨k, M, hM, rfl⟩
    exact sub_le_self _ (Finset.sum_nonneg fun x _ => branchCost_nonneg (measuredBranch_psd hρ.1 (hM.1 x)))
  let M : Fin 1 → Matrix D D ℂ := fun _ => 1
  have hM : IsPOVM M := ⟨fun _ => Matrix.PosSemidef.one, by simp [M]⟩
  apply le_csSup hb
  have h0 : povmCost ρ M = 0 := by
    unfold povmCost
    rw [Fin.sum_univ_one]
    have eq : measuredBranch ρ (M 0) = traceRight ρ := by
      simpa only [Fin.sum_univ_one] using measuredBranch_sum ρ M hM.2
    have hcost : branchCost (traceRight ρ) = vnEntropy (traceRight ρ) := by
      simpa only [one_smul, one_mul] using
        branchCost_scale 1 zero_le_one _ (rightTrace_density hρ)
    rw [eq, hcost, sub_self]
  exact ⟨1, M, hM, h0.symm⟩

private lemma formationMarginal_main
    (σ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ) (hσ : IsDensityMatrix σ) :
    formation (firstPair σ) + environmentRoof (secondPair σ) ≤ formation σ := by
  -- Both marginal roofs are bounded by averages over an arbitrary pure ensemble.
  refine le_form hσ _ fun e he => ?_
  let P (j : Fin e.size) := pureDensity (e.vector j)
  have hP (j : Fin e.size) : IsDensityMatrix (P j) := pure_density _ (e.normalized j)
  have he₁ : ∑ j, e.prob j • firstPair (P j) = firstPair σ := by
    change ∑ j, e.prob j • firstPairMap (P j) = firstPairMap σ
    simp only [← map_smul, ← map_sum]
    exact congrArg firstPairMap he
  have h₁ := form_convex e.prob e.nonneg e.total (fun j => firstPair (P j))
    (fun j => firstPair_density (hP j))
  rw [he₁] at h₁
  let m : Ensemble (B × D) :=
    ⟨e.size, e.prob, fun j => secondPair (P j), e.nonneg, e.total, fun j => secondPair_density (hP j)⟩
  have he₂ : ensembleAverage m = secondPair σ := by
    change ∑ j, e.prob j • secondPairMap (P j) = secondPairMap σ
    simp only [← map_smul, ← map_sum]
    exact congrArg secondPairMap he
  have hb : BddBelow {r | ∃ f : Ensemble (B × D), ensembleAverage f = secondPair σ ∧
      r = ∑ j, f.prob j * measuredCorrelation (f.state j)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, -, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (f.nonneg j) (corr_nonneg _ (f.density j))
  have h₂ : environmentRoof (secondPair σ) ≤ ∑ j, e.prob j * measuredCorrelation (secondPair (P j)) :=
    csInf_le hb ⟨m, he₂, rfl⟩
  calc
    _ ≤ (∑ j, e.prob j * formation (firstPair (P j))) +
        (∑ j, e.prob j * measuredCorrelation (secondPair (P j))) := add_le_add h₁ h₂
    _ = ∑ j, e.prob j * (formation (firstPair (P j)) + measuredCorrelation (secondPair (P j))) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ pureCost e := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (pure_inequality _ (e.normalized j)) (e.nonneg j)

end FinalRoof

end FormationMarginalProof

attribute [local instance] Classical.propDecidable

theorem solution {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (sigma : Matrix ((Fin a × Fin b) × (Fin c × Fin d))
      ((Fin a × Fin b) × (Fin c × Fin d)) ℂ) (hsigma : IsDensityMatrix sigma) :
    formation (firstPair sigma) + environmentRoof (secondPair sigma) ≤ formation sigma := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact FormationMarginalProof.formationMarginal_main sigma hsigma
