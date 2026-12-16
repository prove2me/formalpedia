-- Prove2me | solution 1 for BenyOreshkov.AQEC.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T19:19:05.700337+00:00
-- url     : https://prove2.me/submissions/d77b4e6e-cb39-4b2f-afef-d74bc625dc99

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_23.hex_4d.Def_BenyOreshkov_AQEC_purif
import Definitions.hex_65.hex_a3.Def_BenyOreshkov_AQEC_stinespringMap
import Definitions.hex_ee.hex_51.Def_BenyOreshkov_AQEC_entFid
import Definitions.hex_9a.hex_b4.Def_BenyOreshkov_AQEC_gOp
import Definitions.hex_b4.hex_b4.Def_PeresTerno_kraus_basics

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace UHL

open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

/-- **The trace of a functional calculus**, via eigenvalues. -/
theorem trace_cfc_eq {i2 : Type} [Fintype i2] [DecidableEq i2] (f : ℝ → ℝ)
    {A : Matrix i2 i2 ℂ} (hA : A.IsHermitian) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.trace_diagonal]

/-- The real form: `traceNorm`-style sums of a real function of the eigenvalues. -/
theorem trace_cfc_re {i2 : Type} [Fintype i2] [DecidableEq i2] (f : ℝ → ℝ)
    {A : Matrix i2 i2 ℂ} (hA : A.IsHermitian) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [trace_cfc_eq f hA, Complex.re_sum]
  simp

/-- The characteristic polynomial of a Hermitian matrix, as a product of linear factors. -/
theorem charpoly_eq_prod {i2 : Type} [Fintype i2] [DecidableEq i2]
    {A : Matrix i2 i2 ℂ} (hA : A.IsHermitian) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
  have h := Matrix.IsHermitian.charpoly_cfc_eq hA (f := id)
  rw [cfc_id ℝ A] at h
  simpa using h

/-- The eigenvalue multiset of a Hermitian matrix is the root multiset of its charpoly. -/
theorem roots_charpoly_eq {i2 : Type} [Fintype i2] [DecidableEq i2]
    {A : Matrix i2 i2 ℂ} (hA : A.IsHermitian) :
    A.charpoly.roots
      = (Finset.univ : Finset i2).val.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
  classical
  rw [charpoly_eq_prod hA, Finset.prod_eq_multiset_prod]
  rw [show (Finset.univ : Finset i2).val.map
        (fun i => Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ))
      = Multiset.map (fun a : ℂ => Polynomial.X - Polynomial.C a)
        ((Finset.univ : Finset i2).val.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) from by
      rw [Multiset.map_map]; rfl]
  exact Polynomial.roots_multiset_prod_X_sub_C _

/-- **The spectral core.**  If two Hermitian matrices have characteristic polynomials that agree
up to powers of `X`, then every `g` with `g 0 = 0` has the same sum over their eigenvalues. -/
theorem sum_eigen_of_charpoly_pow_eq {al be : Type} [Fintype al] [DecidableEq al]
    [Fintype be] [DecidableEq be] {A : Matrix al al ℂ} {B : Matrix be be ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℕ)
    (h : (Polynomial.X : Polynomial ℂ) ^ a * A.charpoly
      = (Polynomial.X : Polynomial ℂ) ^ b * B.charpoly)
    (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ i, g (hA.eigenvalues i) = ∑ i, g (hB.eigenvalues i) := by
  classical
  set phi : ℂ → ℝ := fun z => g z.re with hphi
  have hzero : phi 0 = 0 := by rw [hphi]; simpa using hg
  have hne1 : ((Polynomial.X : Polynomial ℂ) ^ a * A.charpoly) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hne2 : ((Polynomial.X : Polynomial ℂ) ^ b * B.charpoly) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hroots : a • ({0} : Multiset ℂ) + A.charpoly.roots
      = b • ({0} : Multiset ℂ) + B.charpoly.roots := by
    have e1 := Polynomial.roots_mul hne1
    have e2 := Polynomial.roots_mul hne2
    rw [Polynomial.roots_pow, Polynomial.roots_X] at e1 e2
    rw [← e1, ← e2, h]
  have hz : ∀ k : ℕ, (((k • ({0} : Multiset ℂ)).map phi).sum) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih]; simp [hzero]
  have hsum := congrArg (fun t : Multiset ℂ => (t.map phi).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, hz, zero_add] at hsum
  rw [roots_charpoly_eq hA, roots_charpoly_eq hB] at hsum
  simp only [Multiset.map_map, Function.comp] at hsum
  have hL : ∀ (i3 : Type) [Fintype i3] (e : i3 → ℝ),
      (((Finset.univ : Finset i3).val.map (fun i => phi (((e i : ℝ) : ℂ)))).sum)
        = ∑ i, g (e i) := by
    intro i3 _ e
    rw [← Finset.sum_eq_multiset_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hphi]; simp)
  rw [hL al hA.eigenvalues, hL be hB.eigenvalues] at hsum
  exact hsum

/-- **Sylvester's identity, spectral form.**  `Yᴴ * Y` and `Y * Yᴴ` have the same nonzero
spectrum, so any `g` with `g 0 = 0` sums to the same value over the eigenvalues of each. -/
theorem sum_eigen_comm {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Y : Matrix m n ℂ) (g : ℝ → ℝ) (hg : g 0 = 0)
    (h1 : (Yᴴ * Y).IsHermitian) (h2 : (Y * Yᴴ).IsHermitian) :
    ∑ i, g (h1.eigenvalues i) = ∑ i, g (h2.eigenvalues i) :=
  sum_eigen_of_charpoly_pow_eq h1 h2 (Fintype.card m) (Fintype.card n)
    (Matrix.charpoly_mul_comm' Yᴴ Y) g hg

/-- **Padding with a zero block does not change the spectrum away from zero.** -/
theorem sum_eigen_fromBlocks {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {B : Matrix q q ℂ} (hB : B.IsHermitian)
    (hP : (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0 B).IsHermitian)
    (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ i, g (hP.eigenvalues i) = ∑ i, g (hB.eigenvalues i) := by
  classical
  refine sum_eigen_of_charpoly_pow_eq hP hB 0 (Fintype.card p) ?_ g hg
  rw [pow_zero, one_mul, Matrix.charpoly_fromBlocks_zero₁₂]
  congr 1
  have : (0 : Matrix p p ℂ).charpoly = (Polynomial.X : Polynomial ℂ) ^ Fintype.card p := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    simp [Matrix.det_diagonal]
  rw [this]

/-- **Fact (A).**  `tr √(Yᴴ Y) = tr √(Y Yᴴ)` for rectangular `Y`: the two have the same nonzero
singular values.  This is the form the fidelity identity needs, with both sides square but on
different index types. -/
theorem trace_cfc_sqrt_comm {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Y : Matrix m n ℂ) :
    (cfc Real.sqrt (Yᴴ * Y)).trace.re = (cfc Real.sqrt (Y * Yᴴ)).trace.re := by
  classical
  have h1 : (Yᴴ * Y).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Y
  have h2 : (Y * Yᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Y
  rw [trace_cfc_re Real.sqrt h1, trace_cfc_re Real.sqrt h2]
  exact sum_eigen_comm Y Real.sqrt Real.sqrt_zero h1 h2

/-- The square corollary: the trace norm is invariant under the adjoint. -/
theorem traceNorm_conjTranspose {i2 : Type} [Fintype i2] [DecidableEq i2] (Y : Matrix i2 i2 ℂ) :
    QAlgorithms.traceNorm Yᴴ = QAlgorithms.traceNorm Y := by
  rw [QAlgorithms.traceNorm, QAlgorithms.traceNorm, Matrix.conjTranspose_conjTranspose]
  exact (trace_cfc_sqrt_comm Y).symm

/-- `tr √` of a matrix padded by a zero block is unchanged. -/
theorem trace_cfc_sqrt_fromBlocks {p q : Type} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] {B : Matrix q q ℂ} (hB : B.IsHermitian) :
    (cfc Real.sqrt (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0 B)).trace.re
      = (cfc Real.sqrt B).trace.re := by
  classical
  have hP : (Matrix.fromBlocks (0 : Matrix p p ℂ) 0 0 B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hB.eq]
    simp
  rw [trace_cfc_re Real.sqrt hP, trace_cfc_re Real.sqrt hB]
  exact sum_eigen_fromBlocks hB hP Real.sqrt Real.sqrt_zero

/-- Transposition does not change the spectrum. -/
theorem trace_cfc_sqrt_transpose {i2 : Type} [Fintype i2] [DecidableEq i2] {A : Matrix i2 i2 ℂ}
    (hA : A.IsHermitian) : (cfc Real.sqrt Aᵀ).trace.re = (cfc Real.sqrt A).trace.re := by
  classical
  have hT : (Aᵀ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [← Matrix.conjTranspose_apply, hA.eq]
  rw [trace_cfc_re Real.sqrt hT, trace_cfc_re Real.sqrt hA]
  refine sum_eigen_of_charpoly_pow_eq hT hA 0 0 ?_ Real.sqrt Real.sqrt_zero
  rw [pow_zero, one_mul, one_mul, Matrix.charpoly_transpose]

/-- `star v ⬝ᵥ v` as a sum of squared moduli. -/
theorem dot_star_self {p : Type} [Fintype p] (v : p → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]

/-- **Contractions, in a usable form.** -/
theorem contraction_iff {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℂ) :
    Aᴴ * A ≤ 1 ↔ ∀ x : q → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 := by
  classical
  have hq : ∀ x : q → ℂ, star x ⬝ᵥ ((1 - Aᴴ * A) *ᵥ x)
      = ((((∑ j, ‖x j‖ ^ 2) - (∑ i, ‖(A *ᵥ x) i‖ ^ 2) : ℝ)) : ℂ) := by
    intro x
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, dot_star_self]
    have h2 : star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = ((∑ i, ‖(A *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        dot_star_self]
    rw [h2, ← Complex.ofReal_sub]
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
  constructor
  · intro h x
    have hx := h.dotProduct_mulVec_nonneg x
    rw [hq x] at hx
    have := (Complex.le_def.mp hx).1
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp
    · rw [hq x, Complex.le_def]
      refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
      simp only [Complex.zero_re, Complex.ofReal_re]
      linarith [h x]

/-! ### Bridge to `WildeQIT.traceNorm` -/

theorem cfc_sqrt_eq_CFC_sqrt {i2 : Type} [Fintype i2] [DecidableEq i2] (X : Matrix i2 i2 ℂ)
    (hX : (0 : Matrix i2 i2 ℂ) ≤ X) :
    cfc Real.sqrt X = CFC.sqrt X := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real NNReal.sqrt X hX]
  refine cfc_congr ?_
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hX hx
  simp only []
  rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]

/-- The library's trace norm and `WildeQIT`'s are the same function. -/
theorem traceNorm_eq_wilde {i2 : Type} [Fintype i2] [DecidableEq i2] (M : Matrix i2 i2 ℂ) :
    QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  rw [QAlgorithms.traceNorm, WildeQIT.traceNorm,
    cfc_sqrt_eq_CFC_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self M).nonneg]

section RectDual

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem trace_fromBlocks (P : Matrix b b ℂ) (Q : Matrix b a ℂ) (R : Matrix a b ℂ)
    (T : Matrix a a ℂ) : (Matrix.fromBlocks P Q R T).trace = P.trace + T.trace := by
  rw [Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.diag_apply]

/-- `M` padded into a square matrix on `b ⊕ a`, with `Mᵀ` in the off-diagonal block. -/
def pad (M : Matrix a b ℂ) : Matrix (b ⊕ a) (b ⊕ a) ℂ :=
  Matrix.fromBlocks 0 Mᵀ 0 0

/-- A contraction `C : a → b` padded into a contraction on `b ⊕ a`. -/
def padC (C : Matrix a b ℂ) : Matrix (b ⊕ a) (b ⊕ a) ℂ :=
  Matrix.fromBlocks 0 0 C 0

theorem pad_mul_trace (M : Matrix a b ℂ) (V11 : Matrix b b ℂ) (V12 : Matrix b a ℂ)
    (V21 : Matrix a b ℂ) (V22 : Matrix a a ℂ) :
    (pad M * Matrix.fromBlocks V11 V12 V21 V22).trace = (Mᵀ * V21).trace := by
  rw [pad, Matrix.fromBlocks_multiply, trace_fromBlocks]
  simp

theorem overlap_eq (M : Matrix a b ℂ) (C : Matrix a b ℂ) :
    (Mᵀ * C).trace = ∑ i, ∑ j, C i j * M i j := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))

theorem traceNorm_pad (M : Matrix a b ℂ) :
    QAlgorithms.traceNorm (pad M) = (cfc Real.sqrt (Mᴴ * M)).trace.re := by
  classical
  have hblk : (pad M)ᴴ * pad M
      = Matrix.fromBlocks (0 : Matrix b b ℂ) 0 0 ((Mᵀ)ᴴ * Mᵀ) := by
    rw [pad, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp
  have hT : (Mᵀ)ᴴ * Mᵀ = (M * Mᴴ)ᵀ := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      RCLike.star_def]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hherm : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  rw [QAlgorithms.traceNorm, hblk, trace_cfc_sqrt_fromBlocks
    (by rw [hT]; exact (by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [← Matrix.conjTranspose_apply, hherm.eq] : ((M * Mᴴ)ᵀ).IsHermitian)),
    hT, trace_cfc_sqrt_transpose hherm]
  exact (trace_cfc_sqrt_comm M).symm

theorem traceNorm_pad_wilde (M : Matrix a b ℂ) :
    WildeQIT.traceNorm (pad M) = (cfc Real.sqrt (Mᴴ * M)).trace.re := by
  rw [← traceNorm_eq_wilde, traceNorm_pad]

theorem padC_contraction {C : Matrix a b ℂ} (hC : Cᴴ * C ≤ 1) :
    (padC C)ᴴ * padC C ≤ 1 := by
  classical
  rw [contraction_iff]
  intro x
  have hx : x = Sum.elim (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)) := by
    funext s; cases s <;> rfl
  rw [hx, padC, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ j, ‖(C *ᵥ (fun i => x (Sum.inl i))) j‖ ^ 2 ≤ ∑ i, ‖x (Sum.inl i)‖ ^ 2 := by
    simpa using (contraction_iff C).mp hC (fun i => x (Sum.inl i))
  have h2 : (0 : ℝ) ≤ ∑ j, ‖x (Sum.inr j)‖ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
  linarith

theorem unitary_block_contraction
    (U : Matrix (b ⊕ a) (b ⊕ a) ℂ) (hU : Uᴴ * U = 1) :
    (U.toBlocks₂₁)ᴴ * U.toBlocks₂₁ ≤ 1 := by
  classical
  have hUb : U = Matrix.fromBlocks U.toBlocks₁₁ U.toBlocks₁₂ U.toBlocks₂₁ U.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks U).symm
  rw [hUb, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at hU
  have h11 := (Matrix.fromBlocks_inj.mp hU).1
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
  have hsub : (1 : Matrix b b ℂ) - (U.toBlocks₂₁)ᴴ * U.toBlocks₂₁
      = (U.toBlocks₁₁)ᴴ * U.toBlocks₁₁ := by
    rw [← h11]; abel
  rw [hsub]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Fact (B): trace-norm duality for rectangular matrices, in bilinear form.**  The largest
value of `|Σ_{ij} C_{ij} M_{ij}|` over contractions `C` of the same shape as `M` is
`tr √(Mᴴ M)`, and it is attained. -/
theorem rect_dual (M : Matrix a b ℂ) :
    IsGreatest {t : ℝ | ∃ C : Matrix a b ℂ, Cᴴ * C ≤ 1 ∧ t = ‖∑ i, ∑ j, C i j * M i j‖}
      ((cfc Real.sqrt (Mᴴ * M)).trace.re) := by
  classical
  obtain ⟨⟨⟨U, hUmem, hUval⟩, -⟩, hub⟩ := BenyOreshkov.AQEC.traceNorm_dual (pad M)
  have hUU : Uᴴ * U = 1 := by
    have := hUmem
    rw [Matrix.mem_unitaryGroup_iff'] at this
    rwa [Matrix.star_eq_conjTranspose] at this
  constructor
  · refine ⟨U.toBlocks₂₁, unitary_block_contraction U hUU, ?_⟩
    have hb : (pad M * U).trace = (Mᵀ * U.toBlocks₂₁).trace := by
      conv_lhs => rw [show U = Matrix.fromBlocks U.toBlocks₁₁ U.toBlocks₁₂ U.toBlocks₂₁
        U.toBlocks₂₂ from (Matrix.fromBlocks_toBlocks U).symm]
      exact pad_mul_trace M _ _ _ _
    rw [← traceNorm_pad_wilde M, hUval, hb, overlap_eq M U.toBlocks₂₁]
  · rintro t ⟨C, hC, rfl⟩
    have hb : (pad M * padC C).trace = (Mᵀ * C).trace := by
      rw [padC]; exact pad_mul_trace M 0 0 C 0
    rw [← overlap_eq M C, ← hb, ← traceNorm_pad_wilde M]
    exact hub (padC C) (padC_contraction hC)

end RectDual

section Uhlmann

variable {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- The amplitude matrix of a bipartite vector. -/
def amp (psi : X × Y → ℂ) : Matrix X Y ℂ := Matrix.of fun x y => psi (x, y)

/-- The reduced operator of a (possibly unnormalised) pure state is `Ψ Ψᴴ`. -/
theorem partialTraceRight_vecMulVec (psi : X × Y → ℂ) :
    WildeQIT.partialTraceRight (Matrix.vecMulVec psi (star psi)) = amp psi * (amp psi)ᴴ := by
  ext x x'
  rw [WildeQIT.partialTraceRight, Matrix.mul_apply]
  simp [Matrix.vecMulVec_apply, amp, Matrix.conjTranspose_apply, Pi.star_apply, RCLike.star_def]

/-- `cfc √` of a positive semidefinite matrix is positive semidefinite. -/
theorem cfc_sqrt_posSemidef {i2 : Type} [Fintype i2] [DecidableEq i2] {R : Matrix i2 i2 ℂ}
    (hR : R.PosSemidef) : (cfc Real.sqrt R).PosSemidef := by
  rw [cfc_sqrt_eq_CFC_sqrt R hR.nonneg]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)

/-- `√R · √R = R`. -/
theorem cfc_sqrt_mul_self {i2 : Type} [Fintype i2] [DecidableEq i2] {R : Matrix i2 i2 ℂ}
    (hR : R.PosSemidef) : cfc Real.sqrt R * cfc Real.sqrt R = R := by
  rw [← cfc_mul Real.sqrt Real.sqrt R (by fun_prop) (by fun_prop)]
  rw [show cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) R = cfc (id : ℝ → ℝ) R from by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hR.nonneg hx
    simp only [id]
    exact Real.mul_self_sqrt hx0]
  exact cfc_id ℝ R

/-- **The fidelity identity.**  `√F(ΨΨᴴ, ΦΦᴴ) = tr √(MᴴM)` for `M = Ψᴴ Φ`. -/
theorem rootFidelity_eq (Psi : Matrix X Y ℂ) (Phi : Matrix X Y' ℂ) :
    QAlgorithms.rootFidelity (Psi * Psiᴴ) (Phi * Phiᴴ)
      = (cfc Real.sqrt ((Psiᴴ * Phi)ᴴ * (Psiᴴ * Phi))).trace.re := by
  classical
  have hrho : (Psi * Psiᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Psi
  set S : Matrix X X ℂ := cfc Real.sqrt (Psi * Psiᴴ) with hSdef
  have hS : Sᴴ = S := (cfc_sqrt_posSemidef hrho).1.eq
  have hSS : S * S = Psi * Psiᴴ := cfc_sqrt_mul_self hrho
  have h1 : (S * Phi)ᴴ * (S * Phi) = (Psiᴴ * Phi)ᴴ * (Psiᴴ * Phi) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS,
      Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S S Phi, hSS]
    simp only [← Matrix.mul_assoc]
  have h2 : (S * Phi) * (S * Phi)ᴴ = S * (Phi * Phiᴴ) * S := by
    rw [Matrix.conjTranspose_mul, hS]
    simp only [← Matrix.mul_assoc]
  rw [QAlgorithms.rootFidelity, ← hSdef, ← h2, ← h1]
  exact (trace_cfc_sqrt_comm (S * Phi)).symm

/-- **Uhlmann's theorem, contraction form.** -/
theorem uhlmann_main (psi : X × Y → ℂ) (phi : X × Y' → ℂ) :
    IsGreatest
      {t : ℝ | ∃ C : Matrix Y Y' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ x, ∑ y, ∑ y', star (psi (x, y)) * C y y' * phi (x, y')‖}
      (QAlgorithms.rootFidelity (WildeQIT.partialTraceRight (Matrix.vecMulVec psi (star psi)))
        (WildeQIT.partialTraceRight (Matrix.vecMulVec phi (star phi)))) := by
  classical
  rw [partialTraceRight_vecMulVec, partialTraceRight_vecMulVec, rootFidelity_eq]
  have hov : ∀ C : Matrix Y Y' ℂ,
      (∑ x, ∑ y, ∑ y', star (psi (x, y)) * C y y' * phi (x, y'))
        = ∑ y, ∑ y', C y y' * ((amp psi)ᴴ * amp phi) y y' := by
    intro C
    have hterm : ∀ (y : Y) (y' : Y'), C y y' * ((amp psi)ᴴ * amp phi) y y'
        = ∑ x, star (psi (x, y)) * C y y' * phi (x, y') := by
      intro y y'
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [amp, Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def]
      ring
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => hterm y y'))]
    have hL : (∑ x, ∑ y, ∑ y', star (psi (x, y)) * C y y' * phi (x, y'))
        = ∑ x, ∑ q : Y × Y', star (psi (x, q.1)) * C q.1 q.2 * phi (x, q.2) := by
      simp [Fintype.sum_prod_type]
    have hR : (∑ y, ∑ y', ∑ x, star (psi (x, y)) * C y y' * phi (x, y'))
        = ∑ q : Y × Y', ∑ x, star (psi (x, q.1)) * C q.1 q.2 * phi (x, q.2) := by
      simp [Fintype.sum_prod_type]
    rw [hL, hR, Finset.sum_comm]
  have hset : {t : ℝ | ∃ C : Matrix Y Y' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ x, ∑ y, ∑ y', star (psi (x, y)) * C y y' * phi (x, y')‖}
      = {t : ℝ | ∃ C : Matrix Y Y' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ y, ∑ y', C y y' * ((amp psi)ᴴ * amp phi) y y'‖} := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨C, hC, rfl⟩; exact ⟨C, hC, by rw [hov C]⟩
    · rintro ⟨C, hC, rfl⟩; exact ⟨C, hC, by rw [hov C]⟩
  rw [hset]
  exact rect_dual ((amp psi)ᴴ * amp phi)

end Uhlmann

end UHL

namespace EQ4

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
open QAlgorithms
open BenyOreshkov.AQEC

/-- Conjugating a rank-one operator by `V` keeps it rank one. -/
theorem vmv_entry {A Y K : Type} [Fintype A] [Fintype Y] [Fintype K] (V : Matrix (Y × K) A ℂ)
    (u w : A → ℂ) (p q : Y × K) :
    (V * Matrix.vecMulVec u (star w) * Vᴴ) p q
      = (∑ a, V p a * u a) * conj (∑ a, V q a * w a) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, RCLike.star_def, map_sum, map_mul]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a' _ => by ring)

/-- A block of the canonical purification is rank one. -/
theorem purif_block {A : Type} [Fintype A] [DecidableEq A] (rho : Matrix A A ℂ) (r r' : A) :
    (Matrix.of fun a a' => purif rho (r, a) (r', a') : Matrix A A ℂ)
      = Matrix.vecMulVec (fun a => CFC.sqrt rho a r) (star (fun a => CFC.sqrt rho a r')) := by
  ext a a'
  simp [purif, Matrix.vecMulVec_apply, Pi.star_apply]

/-- The purification amplitudes produced by a Stinespring operator `V : A → Y ⊗ K`. -/
def psiOf {A Y K : Type} [Fintype A] [DecidableEq A] [Fintype Y] [Fintype K]
    (V : Matrix (Y × K) A ℂ) (rho : Matrix A A ℂ) : (A × Y) × K → ℂ :=
  fun p => ∑ a, V (p.1.2, p.2) a * CFC.sqrt rho a p.1.1

/-- **Key lemma.**  A Stinespring channel applied to the canonical purification of `ρ` is the
reduced operator of an explicit pure state. -/
theorem idTensor_stinespring_purif {A Y K : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [Fintype K] [DecidableEq K] (V : Matrix (Y × K) A ℂ) (rho : Matrix A A ℂ) :
    idTensorSuperop (R := A) (stinespringMap V) (purif rho)
      = WildeQIT.partialTraceRight
          (Matrix.vecMulVec (psiOf V rho) (star (psiOf V rho))) := by
  ext p q
  have hL : idTensorSuperop (R := A) (stinespringMap V) (purif rho) p q
      = ∑ k, (V * (Matrix.of fun i i' => purif rho (p.1, i) (q.1, i')) * Vᴴ)
          (p.2, k) (q.2, k) := rfl
  have hR : WildeQIT.partialTraceRight
        (Matrix.vecMulVec (psiOf V rho) (star (psiOf V rho))) p q
      = ∑ k, Matrix.vecMulVec (psiOf V rho) (star (psiOf V rho)) (p, k) (q, k) := rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [purif_block rho p.1 q.1, vmv_entry]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, psiOf]

/-- The Stinespring operator of a composition of two Stinespring channels. -/
def vComp {A B E B' K : Type} [Fintype B] (VN : Matrix (B × E) A ℂ) (W : Matrix (B' × K) B ℂ) :
    Matrix (B' × (E × K)) A ℂ :=
  Matrix.of fun p a => ∑ b, W (p.1, p.2.2) b * VN (b, p.2.1) a

/-- Swap the outer and inner pair of four nested sums. -/
theorem four_sum_swap {M : Type} [AddCommMonoid M] {A1 A2 B1 B2 : Type}
    [Fintype A1] [Fintype A2] [Fintype B1] [Fintype B2] (f : A1 → A2 → B1 → B2 → M) :
    (∑ x, ∑ y, ∑ u, ∑ v, f x y u v) = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := by
  classical
  have h1 : (∑ x, ∑ y, ∑ u, ∑ v, f x y u v)
      = ∑ p : A1 × A2, ∑ q : B1 × B2, f p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
  have h2 : (∑ u, ∑ v, ∑ x, ∑ y, f x y u v)
      = ∑ q : B1 × B2, ∑ p : A1 × A2, f p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

/-- Conjugation by `vComp` factors through conjugation by `VN`. -/
theorem vComp_conj_entry {A B E B' K : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype B']
    [Fintype K] (VN : Matrix (B × E) A ℂ) (W : Matrix (B' × K) B ℂ) (rho : Matrix A A ℂ)
    (P Q : B' × (E × K)) :
    (vComp VN W * rho * (vComp VN W)ᴴ) P Q
      = ∑ b, ∑ b', W (P.1, P.2.2) b * conj (W (Q.1, Q.2.2) b')
          * (VN * rho * VNᴴ) (b, P.2.1) (b', Q.2.1) := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vComp, Matrix.of_apply,
    RCLike.star_def, map_sum, map_mul]
  have hL : (∑ j, (∑ j1, (∑ b, W (P.1, P.2.2) b * VN (b, P.2.1) j1) * rho j1 j) *
        ∑ x, conj (W (Q.1, Q.2.2) x) * conj (VN (x, Q.2.1) j))
      = ∑ j, ∑ j1, ∑ b, ∑ x,
          W (P.1, P.2.2) b * VN (b, P.2.1) j1 * rho j1 j *
            (conj (W (Q.1, Q.2.2) x) * conj (VN (x, Q.2.1) j)) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j1 _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
  have hR : (∑ b, ∑ b', W (P.1, P.2.2) b * conj (W (Q.1, Q.2.2) b') *
        ∑ j, (∑ j1, VN (b, P.2.1) j1 * rho j1 j) * conj (VN (b', Q.2.1) j))
      = ∑ b, ∑ b', ∑ j, ∑ j1,
          W (P.1, P.2.2) b * VN (b, P.2.1) j1 * rho j1 j *
            (conj (W (Q.1, Q.2.2) b') * conj (VN (b', Q.2.1) j)) := by
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j1 _ => by ring)
  rw [hL, hR]
  exact four_sum_swap _

/-- Reorder four nested sums from `(k, b', b, e)` to `(e, k, b, b')`. -/
theorem sum4_reorder {M : Type} [AddCommMonoid M] {K E B1 B2 : Type}
    [Fintype K] [Fintype E] [Fintype B1] [Fintype B2] (f : K → E → B1 → B2 → M) :
    (∑ k, ∑ b', ∑ b, ∑ e, f k e b b') = ∑ e, ∑ k, ∑ b, ∑ b', f k e b b' := by
  classical
  have h1 : (∑ k, ∑ b', ∑ b, ∑ e, f k e b b')
      = ∑ p : (K × B2) × (B1 × E), f p.1.1 p.2.2 p.2.1 p.1.2 := by
    simp [Fintype.sum_prod_type]
  have h2 : (∑ e, ∑ k, ∑ b, ∑ b', f k e b b')
      = ∑ q : (E × K) × (B1 × B2), f q.1.2 q.1.1 q.2.1 q.2.2 := by
    simp [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    ⟨fun p => ((p.2.2, p.1.1), (p.2.1, p.1.2)), fun q => ((q.1.2, q.2.2), (q.2.1, q.1.1)),
      fun p => rfl, fun q => rfl⟩ _ _ (fun p => rfl)

/-- **Composing two Stinespring channels is a single Stinespring channel.**  Pure algebra: no
isometry hypothesis is used. -/
theorem stinespring_comp {A B E B' K : Type} [Fintype A] [Fintype B] [Fintype E]
    [Fintype B'] [Fintype K] (VN : Matrix (B × E) A ℂ) (W : Matrix (B' × K) B ℂ)
    (rho : Matrix A A ℂ) :
    stinespringMap W (stinespringMap VN rho) = stinespringMap (vComp VN W) rho := by
  classical
  ext b1 b2
  have hL : stinespringMap W (stinespringMap VN rho) b1 b2
      = ∑ k, ∑ b', (∑ b, W (b1, k) b * ∑ e, (VN * rho * VNᴴ) (b, e) (b', e))
          * conj (W (b2, k) b') := by
    have h0 : stinespringMap W (stinespringMap VN rho) b1 b2
        = ∑ k, (W * stinespringMap VN rho * Wᴴ) (b1, k) (b2, k) := rfl
    have hinner : ∀ (b bb : B), stinespringMap VN rho b bb
        = ∑ e, (VN * rho * VNᴴ) (b, e) (bb, e) := fun _ _ => rfl
    rw [h0]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    rw [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    congr 1
  have hR : stinespringMap (vComp VN W) rho b1 b2
      = ∑ e, ∑ k, ∑ b, ∑ b', W (b1, k) b * conj (W (b2, k) b')
          * (VN * rho * VNᴴ) (b, e) (b', e) := by
    have h0 : stinespringMap (vComp VN W) rho b1 b2
        = ∑ p : E × K, (vComp VN W * rho * (vComp VN W)ᴴ) (b1, p) (b2, p) := rfl
    rw [h0, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun k _ => ?_))
    exact vComp_conj_entry VN W rho (b1, (e, k)) (b2, (e, k))
  rw [hL, hR]
  have hL2 : (∑ k, ∑ b', (∑ b, W (b1, k) b * ∑ e, (VN * rho * VNᴴ) (b, e) (b', e))
        * conj (W (b2, k) b'))
      = ∑ k, ∑ b', ∑ b, ∑ e, W (b1, k) b * conj (W (b2, k) b')
          * (VN * rho * VNᴴ) (b, e) (b', e) := by
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun b' _ => ?_))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  rw [hL2]
  exact sum4_reorder (fun k e b b' => W (b1, k) b * conj (W (b2, k) b')
    * (VN * rho * VNᴴ) (b, e) (b', e))

/-- Rotate three nested sums. -/
theorem sum3_rot {M : Type} [AddCommMonoid M] {A1 A2 A3 : Type} [Fintype A1] [Fintype A2]
    [Fintype A3] (f : A1 → A2 → A3 → M) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z := by
  classical
  have h1 : (∑ x, ∑ y, ∑ z, f x y z) = ∑ p : A1 × A2, ∑ z, f p.1 p.2 z := by
    simp [Fintype.sum_prod_type]
  have h2 : (∑ z, ∑ x, ∑ y, f x y z) = ∑ z, ∑ p : A1 × A2, f p.1 p.2 z := by
    simp [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

/-- The columns of `√ρ`. -/
def sqCol {A : Type} [Fintype A] [DecidableEq A] (rho : Matrix A A ℂ) (r : A) : A → ℂ :=
  fun a => CFC.sqrt rho a r

theorem sqrt_herm {A : Type} [Fintype A] [DecidableEq A] {rho : Matrix A A ℂ}
    (hrho : rho.PosSemidef) : (CFC.sqrt rho)ᴴ = CFC.sqrt rho := by
  rw [← UHL.cfc_sqrt_eq_CFC_sqrt rho hrho.nonneg]
  exact (UHL.cfc_sqrt_posSemidef hrho).1.eq

theorem sqrt_factor {A : Type} [Fintype A] [DecidableEq A] {rho : Matrix A A ℂ}
    (hrho : rho.PosSemidef) : CFC.sqrt rho * (CFC.sqrt rho)ᴴ = rho := by
  rw [sqrt_herm hrho, ← UHL.cfc_sqrt_eq_CFC_sqrt rho hrho.nonneg]
  exact UHL.cfc_sqrt_mul_self hrho

/-- **`tr(X ρ)` as a sum of sesquilinear forms over the columns of `√ρ`.** -/
theorem trace_mul_density {A : Type} [Fintype A] [DecidableEq A] (X : Matrix A A ℂ)
    {rho : Matrix A A ℂ} (hrho : rho.PosSemidef) :
    (X * rho).trace = ∑ r, star (sqCol rho r) ⬝ᵥ (X *ᵥ sqCol rho r) := by
  classical
  have hfac := sqrt_factor hrho
  have hentry : ∀ a1 a : A, rho a1 a = ∑ r, CFC.sqrt rho a1 r * conj (CFC.sqrt rho a r) := by
    intro a1 a
    conv_lhs => rw [← hfac]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun r _ => by
      rw [Matrix.conjTranspose_apply, RCLike.star_def])
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hL : (∑ a, ∑ a1, X a a1 * rho a1 a)
      = ∑ a, ∑ a1, ∑ r, X a a1 * (CFC.sqrt rho a1 r * conj (CFC.sqrt rho a r)) := by
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a1 _ => ?_))
    rw [hentry a1 a, Finset.mul_sum]
  have hR : (∑ r, star (sqCol rho r) ⬝ᵥ (X *ᵥ sqCol rho r))
      = ∑ r, ∑ a, ∑ a1, X a a1 * (CFC.sqrt rho a1 r * conj (CFC.sqrt rho a r)) := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [dotProduct]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a1 _ => by
      simp only [Pi.star_apply, RCLike.star_def, sqCol]
      ring)
  rw [hL, hR]
  exact sum3_rot (fun a a1 r => X a a1 * (CFC.sqrt rho a1 r * conj (CFC.sqrt rho a r)))

/-- The overlap operator of Eq. (4). -/
def gMat {B E B' E' K : Type} [Fintype K] (W : Matrix (B' × K) B ℂ) (C : Matrix (E × K) E' ℂ) :
    Matrix (B' × E') (B × E) ℂ :=
  Matrix.of fun p q => ∑ k, star (C (q.2, k) p.2) * W (p.1, k) q.1

theorem gOp_eq {A B E B' E' K : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype B']
    [Fintype E'] [Fintype K] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (W : Matrix (B' × K) B ℂ) (C : Matrix (E × K) E' ℂ) :
    gOp VN VM W C = VMᴴ * gMat W C * VN := rfl

/-- Folding the `b`-sum of `vComp` back into the purification amplitudes. -/
theorem psi_fold {A B E B' K : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    [Fintype B'] [Fintype K] (VN : Matrix (B × E) A ℂ) (W : Matrix (B' × K) B ℂ)
    (rho : Matrix A A ℂ) (r : A) (b' : B') (e : E) (k : K) :
    psiOf (vComp VN W) rho ((r, b'), (e, k))
      = ∑ b, W (b', k) b * (VN *ᵥ sqCol rho r) (b, e) := by
  classical
  have hv : ∀ b, (VN *ᵥ sqCol rho r) (b, e) = ∑ a, VN (b, e) a * CFC.sqrt rho a r :=
    fun b => rfl
  rw [psiOf]
  simp only [vComp, Matrix.of_apply]
  have hL : (∑ a, (∑ b, W (b', k) b * VN (b, e) a) * CFC.sqrt rho a r)
      = ∑ a, ∑ b, W (b', k) b * VN (b, e) a * CFC.sqrt rho a r := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
  have hR : (∑ b, W (b', k) b * (VN *ᵥ sqCol rho r) (b, e))
      = ∑ b, ∑ a, W (b', k) b * VN (b, e) a * CFC.sqrt rho a r := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hv b, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [hL, hR, Finset.sum_comm]

/-- Pushing `gMat` through the purification vector. -/
theorem gMat_mulVec {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    [Fintype B'] [Fintype E'] [Fintype K] (VN : Matrix (B × E) A ℂ) (W : Matrix (B' × K) B ℂ)
    (C : Matrix (E × K) E' ℂ) (rho : Matrix A A ℂ) (r : A) (p : B' × E') :
    (gMat W C *ᵥ (VN *ᵥ sqCol rho r)) p
      = ∑ e, ∑ k, star (C (e, k) p.2) * psiOf (vComp VN W) rho ((r, p.1), (e, k)) := by
  classical
  have h0 : (gMat W C *ᵥ (VN *ᵥ sqCol rho r)) p
      = ∑ q : B × E, gMat W C p q * (VN *ᵥ sqCol rho r) q := rfl
  have hg : ∀ (b : B) (e : E), gMat W C p (b, e)
      = ∑ k, star (C (e, k) p.2) * W (p.1, k) b := fun _ _ => rfl
  rw [h0, Fintype.sum_prod_type]
  have hL : (∑ b, ∑ e, gMat W C p (b, e) * (VN *ᵥ sqCol rho r) (b, e))
      = ∑ b, ∑ e, ∑ k, star (C (e, k) p.2) * W (p.1, k) b
          * (VN *ᵥ sqCol rho r) (b, e) := by
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [hg b e, Finset.sum_mul]
  have hR : (∑ e, ∑ k, star (C (e, k) p.2) * psiOf (vComp VN W) rho ((r, p.1), (e, k)))
      = ∑ e, ∑ k, ∑ b, star (C (e, k) p.2) * W (p.1, k) b
          * (VN *ᵥ sqCol rho r) (b, e) := by
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [psi_fold, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  rw [hL, hR]
  exact (sum3_rot (fun e k b => star (C (e, k) p.2) * W (p.1, k) b
    * (VN *ᵥ sqCol rho r) (b, e))).symm

/-- Move the adjoint of `VM` across the pairing. -/
theorem dot_conjT_mul {A P Q : Type} [Fintype A] [Fintype P] [Fintype Q]
    (VM : Matrix P A ℂ) (Z : Matrix P Q ℂ) (VN : Matrix Q A ℂ) (u : A → ℂ) :
    star u ⬝ᵥ ((VMᴴ * Z * VN) *ᵥ u) = star (VM *ᵥ u) ⬝ᵥ (Z *ᵥ (VN *ᵥ u)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec]

/-- **The overlap identity.**  `tr(g_ρ(W,C) ρ)` is the conjugate of Uhlmann's overlap for the
two Stinespring purifications. -/
theorem gOp_trace_eq {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    [Fintype B'] [Fintype E'] [Fintype K]
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) (W : Matrix (B' × K) B ℂ)
    (C : Matrix (E × K) E' ℂ) {rho : Matrix A A ℂ} (hrho : rho.PosSemidef) :
    (gOp VN VM W C * rho).trace
      = conj (∑ x : A × B', ∑ y : E × K, ∑ y' : E',
          star (psiOf (vComp VN W) rho (x, y)) * C y y' * psiOf VM rho (x, y')) := by
  classical
  rw [gOp_eq, trace_mul_density _ hrho]
  have hterm : ∀ r : A, star (sqCol rho r) ⬝ᵥ ((VMᴴ * gMat W C * VN) *ᵥ sqCol rho r)
      = ∑ b', ∑ e', ∑ e, ∑ k,
          star (psiOf VM rho ((r, b'), e')) * (star (C (e, k) e')
            * psiOf (vComp VN W) rho ((r, b'), (e, k))) := by
    intro r
    have hphi : ∀ (b' : B') (e' : E'), (VM *ᵥ sqCol rho r) (b', e')
        = psiOf VM rho ((r, b'), e') := fun _ _ => rfl
    rw [dot_conjT_mul, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun e' _ => ?_))
    rw [gMat_mulVec]
    simp only [Pi.star_apply, hphi]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => by rw [Finset.mul_sum])
  rw [Finset.sum_congr rfl (fun r (_ : r ∈ Finset.univ) => hterm r)]
  have hRHS : conj (∑ x : A × B', ∑ y : E × K, ∑ y' : E',
        star (psiOf (vComp VN W) rho (x, y)) * C y y' * psiOf VM rho (x, y'))
      = ∑ r, ∑ b', ∑ e, ∑ k, ∑ e',
          star (psiOf VM rho ((r, b'), e')) * (star (C (e, k) e')
            * psiOf (vComp VN W) rho ((r, b'), (e, k))) := by
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun b' _ => ?_))
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [map_sum]
    refine Finset.sum_congr rfl (fun e' _ => ?_)
    simp only [map_mul, RCLike.star_def, Complex.conj_conj]
    ring
  rw [hRHS]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun b' _ => ?_))
  exact (sum3_rot (fun e k e' => star (psiOf VM rho ((r, b'), e')) * (star (C (e, k) e')
    * psiOf (vComp VN W) rho ((r, b'), (e, k))))).symm

/-- **Eq. (4) of Bény-Oreshkov.**  `F_ρ(RN, M)` is the largest overlap `|g_ρ(W,C)|` over
contractions `C`, and it is attained.  The isometry hypotheses are not needed, and of `ρ` only
positive semidefiniteness is used. -/
theorem eq_4_main {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E'] [DecidableEq E']
    {r : ℕ} (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (W : Matrix (B' × Fin r) B ℂ) (rho : Matrix A A ℂ) (hrho : rho.PosSemidef) :
    IsGreatest
      {t : ℝ | ∃ C : Matrix (E × Fin r) E' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖(gOp VN VM W C * rho).trace‖}
      (entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)) := by
  classical
  have hcomp : (stinespringMap W ∘ stinespringMap VN) = stinespringMap (vComp VN W) := by
    funext x
    exact stinespring_comp VN W x
  have hval : entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)
      = QAlgorithms.rootFidelity
          (WildeQIT.partialTraceRight (Matrix.vecMulVec (psiOf (vComp VN W) rho)
            (star (psiOf (vComp VN W) rho))))
          (WildeQIT.partialTraceRight (Matrix.vecMulVec (psiOf VM rho)
            (star (psiOf VM rho)))) := by
    rw [entFid, hcomp, idTensor_stinespring_purif, idTensor_stinespring_purif]
  have hset : {t : ℝ | ∃ C : Matrix (E × Fin r) E' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖(gOp VN VM W C * rho).trace‖}
      = {t : ℝ | ∃ C : Matrix (E × Fin r) E' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ x : A × B', ∑ y : E × Fin r, ∑ y' : E',
            star (psiOf (vComp VN W) rho (x, y)) * C y y' * psiOf VM rho (x, y')‖} := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨C, hC, rfl⟩
      exact ⟨C, hC, by rw [gOp_trace_eq VN VM W C hrho, RCLike.norm_conj]⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨C, hC, by rw [gOp_trace_eq VN VM W C hrho, RCLike.norm_conj]⟩
  rw [hval, hset]
  exact UHL.uhlmann_main (psiOf (vComp VN W) rho) (psiOf VM rho)

end EQ4

end

-- ===== the target theorem, at top level =====

noncomputable section

open Matrix QAlgorithms WildeQIT BenyOreshkov.AQEC

open scoped MatrixOrder

/-- Eq. (4): the entanglement fidelity of a Stinespring recovery is a maximised overlap. -/
theorem solution {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E'] [DecidableEq E']
    {r : ℕ} (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) (hVN : VNᴴ * VN = 1)
    (hVM : VMᴴ * VM = 1) (W : Matrix (B' × Fin r) B ℂ) (hW : Wᴴ * W = 1) (ρ : Matrix A A ℂ)
    (hρ : PeresTerno.IsDensityMatrix ρ) :
    IsGreatest
      {t : ℝ | ∃ C : Matrix (E × Fin r) E' ℂ, Cᴴ * C ≤ 1 ∧ t = ‖(gOp VN VM W C * ρ).trace‖}
      (entFid ρ (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)) :=
  EQ4.eq_4_main VN VM W ρ hρ.1

end
