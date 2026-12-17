-- Prove2me | solution 1 for BenyOreshkov.AQEC.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:30:54.369144+00:00
-- url     : https://prove2.me/submissions/b512ffea-e3df-4167-9212-188ea1cc82af

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_23.hex_4d.Def_BenyOreshkov_AQEC_purif
import Definitions.hex_65.hex_a3.Def_BenyOreshkov_AQEC_stinespringMap
import Definitions.hex_ee.hex_51.Def_BenyOreshkov_AQEC_entFid
import Definitions.hex_9a.hex_b4.Def_BenyOreshkov_AQEC_gOp
import Definitions.hex_b4.hex_b4.Def_PeresTerno_kraus_basics
import Definitions.hex_b2.hex_74.Def_BenyOreshkov_AQEC_worstFid
import Definitions.hex_63.hex_26.Def_BenyOreshkov_AQEC_IsComplementaryPair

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

end

noncomputable section

namespace MiniMax

open scoped Topology Pointwise

/-- The downward closure of the joint image `x ↦ (F i x)`, written as a compact set plus the
negative orthant so that closedness is immediate. -/
def lowerShadow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Set E) {iota : Type} [Fintype iota] [DecidableEq iota]
    (F : iota → E → ℝ) : Set (iota → ℝ) :=
  (fun x => (fun i => F i x)) '' X + {v : iota → ℝ | ∀ i, v i ≤ 0}

theorem mem_lowerShadow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {iota : Type} [Fintype iota] [DecidableEq iota]
    {F : iota → E → ℝ} {u : iota → ℝ} :
    u ∈ lowerShadow X F ↔ ∃ x ∈ X, ∀ i, u i ≤ F i x := by
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, v, hv, rfl⟩
    exact ⟨x, hx, fun i => by
      simp only [Pi.add_apply]
      linarith [hv i]⟩
  · rintro ⟨x, hx, hle⟩
    refine ⟨(fun i => F i x), ⟨x, hx, rfl⟩, u - (fun i => F i x), fun i => ?_, ?_⟩
    · simp only [Pi.sub_apply]
      linarith [hle i]
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring

theorem isClosed_lowerShadow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (hXc : IsCompact X) {iota : Type} [Fintype iota] [DecidableEq iota] {F : iota → E → ℝ} (hcont : ∀ i, ContinuousOn (F i) X) :
    IsClosed (lowerShadow X F) := by
  have himg : IsCompact ((fun x => (fun i => F i x)) '' X) :=
    hXc.image_of_continuousOn (continuousOn_pi.mpr hcont)
  have horth : IsClosed {v : iota → ℝ | ∀ i, v i ≤ 0} := by
    have hset : {v : iota → ℝ | ∀ i, v i ≤ 0} = ⋂ i, {v : iota → ℝ | v i ≤ 0} := by
      ext v; simp [Set.mem_iInter]
    rw [hset]
    exact isClosed_iInter (fun i => isClosed_le (continuous_apply i) continuous_const)
  exact horth.add_left_of_isCompact himg

theorem convex_lowerShadow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    {iota : Type} [Fintype iota] [DecidableEq iota] {F : iota → E → ℝ}
    (hmix : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ X,
      ∀ i, t * F i x + (1 - t) * F i y ≤ F i z) :
    Convex ℝ (lowerShadow X F) := by
  rintro u hu w hw a b ha hb hab
  rw [mem_lowerShadow] at hu hw ⊢
  obtain ⟨x, hx, hux⟩ := hu
  obtain ⟨y, hy, hwy⟩ := hw
  have hb' : b = 1 - a := by linarith
  obtain ⟨z, hz, hzge⟩ := hmix x hx y hy a ⟨ha, by linarith⟩
  refine ⟨z, hz, fun i => ?_⟩
  have hkey := hzge i
  rw [← hb'] at hkey
  have h1 : a * u i ≤ a * F i x := mul_le_mul_of_nonneg_left (hux i) ha
  have h2 : b * w i ≤ b * F i y := mul_le_mul_of_nonneg_left (hwy i) hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **The core minimax lemma.**  If for every probability vector `lam` some `x ∈ X` achieves
`c ≤ ∑ lam i * F i x`, then a *single* `x ∈ X` achieves `c ≤ F i x` for every `i`.
Proved by separating the point `(c,…,c)` from the lower shadow. -/
theorem finite_concave_minimax {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hXc : IsCompact X) (hXne : X.Nonempty) {iota : Type} [Fintype iota]
    [DecidableEq iota] {F : iota → E → ℝ}
    (hmix : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ X,
      ∀ i, t * F i x + (1 - t) * F i y ≤ F i z)
    (hcont : ∀ i, ContinuousOn (F i) X) (c : ℝ)
    (hc : ∀ lam : iota → ℝ, (∀ i, 0 ≤ lam i) → ∑ i, lam i = 1 →
      ∃ x ∈ X, c ≤ ∑ i, lam i * F i x) :
    ∃ x ∈ X, ∀ i, c ≤ F i x := by
  classical
  by_contra hcon
  push_neg at hcon
  have hnotmem : (fun _ : iota => c) ∉ lowerShadow X F := by
    rw [mem_lowerShadow]
    rintro ⟨x, hx, hle⟩
    obtain ⟨i, hi⟩ := hcon x hx
    exact absurd (hle i) (not_le.mpr hi)
  obtain ⟨phi, u, hA, hpt⟩ := geometric_hahn_banach_closed_point
    (convex_lowerShadow hmix) (isClosed_lowerShadow hXc hcont) hnotmem
  set lam : iota → ℝ := fun i => phi (Pi.single i 1) with hlamdef
  have hlam_app : ∀ i, lam i = phi (Pi.single i 1) := fun _ => rfl
  have hrep : ∀ v : iota → ℝ, phi v = ∑ i, v i * lam i := by
    intro v
    have hv : v = ∑ i, v i • (Pi.single i (1:ℝ)) := by
      funext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply, Finset.sum_ite_eq']
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul, hlamdef])
  obtain ⟨x0, hx0⟩ := hXne
  have hw0 : (fun j => F j x0) ∈ lowerShadow X F :=
    mem_lowerShadow.mpr ⟨x0, hx0, fun j => le_refl _⟩
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    by_contra hneg
    push_neg at hneg
    have hphiw : phi (fun j => F j x0) < u := hA _ hw0
    set t : ℝ := (u - phi (fun j => F j x0) + 1) / (-lam i) with ht
    have hli : lam i ≠ 0 := ne_of_lt hneg
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact div_nonneg (by linarith) (by linarith)
    have hmem : ((fun j => F j x0) - t • Pi.single i (1:ℝ)) ∈ lowerShadow X F := by
      rw [mem_lowerShadow]
      refine ⟨x0, hx0, fun j => ?_⟩
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hji : j = i
      · rw [if_pos hji, mul_one]
        linarith
      · rw [if_neg hji, mul_zero, sub_zero]
    have hlt := hA _ hmem
    rw [map_sub, map_smul, smul_eq_mul, ← hlam_app i] at hlt
    have hcalc : t * lam i = -(u - phi (fun j => F j x0) + 1) := by
      rw [ht]
      field_simp
    rw [hcalc] at hlt
    linarith
  have hsum_pos : 0 < ∑ i, lam i := by
    rcases lt_or_eq_of_le (Finset.sum_nonneg (fun i _ => hlam_nonneg i)) with h | h
    · exact h
    · exfalso
      have hallzero : ∀ i, lam i = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hlam_nonneg j)).mp h.symm i
          (Finset.mem_univ i)
      have hphi0 : ∀ v : iota → ℝ, phi v = 0 := by
        intro v; rw [hrep]; simp [hallzero]
      have h1 : phi (fun j => F j x0) < u := hA _ hw0
      rw [hphi0] at h1
      rw [hphi0] at hpt
      linarith
  obtain ⟨x, hx, hxc⟩ := hc (fun i => lam i / ∑ j, lam j)
    (fun i => div_nonneg (hlam_nonneg i) hsum_pos.le)
    (by rw [← Finset.sum_div, div_self hsum_pos.ne'])
  have hmemx : (fun j => F j x) ∈ lowerShadow X F :=
    mem_lowerShadow.mpr ⟨x, hx, fun j => le_refl _⟩
  have h1 := hA _ hmemx
  rw [hrep] at h1
  have h1' : ∑ i, lam i * F i x < u := by
    calc ∑ i, lam i * F i x = ∑ i, F i x * lam i :=
          Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      _ < u := h1
  have hpt' : u < c * ∑ j, lam j := by
    rw [hrep] at hpt
    simpa [Finset.mul_sum] using hpt
  have hxc' : c * (∑ j, lam j) ≤ ∑ i, lam i * F i x := by
    have hdiv : (∑ i, lam i / (∑ j, lam j) * F i x)
        = (∑ i, lam i * F i x) / (∑ j, lam j) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hdiv, le_div_iff₀ hsum_pos] at hxc
    linarith
  linarith

/-- A super-level set of a function continuous on a closed set is closed. -/
theorem isClosed_superlevel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (hXcl : IsClosed X) {g : E → ℝ} (hg : ContinuousOn g X) (c : ℝ) :
    IsClosed (X ∩ {x | c ≤ g x}) := by
  obtain ⟨v, hv, heq⟩ := (continuousOn_iff_isClosed.mp hg) (Set.Ici c) isClosed_Ici
  have hset : X ∩ {x | c ≤ g x} = v ∩ X := by
    rw [Set.inter_comm]
    exact heq
  rw [hset]
  exact hv.inter hXcl

/-- **Minimax theorem (Kneser form).**  `X` compact convex, `Y` convex, `f` concave and
continuous in the first variable and convex in the second.  If for *each* `y` some `x` achieves
`c ≤ f x y`, then a *single* `x` achieves `c ≤ f x y` for every `y`.  Equivalently
`c ≤ inf_y sup_x f` implies `c ≤ sup_x inf_y f`, i.e. the two orders of optimisation agree.
No topology is required on `Y`. -/
theorem minimax_exists {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup G] [Module ℝ G] {X : Set E} {Y : Set G}
    (hXc : IsCompact X) (hXne : X.Nonempty) (hYconv : Convex ℝ Y)
    (f : E → G → ℝ)
    (hmix : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ x3 ∈ X,
      ∀ y ∈ Y, t * f x1 y + (1 - t) * f x2 y ≤ f x3 y)
    (hconv : ∀ x ∈ X, ConvexOn ℝ Y (fun y => f x y))
    (hcont : ∀ y ∈ Y, ContinuousOn (fun x => f x y) X)
    (c : ℝ) (hc : ∀ y ∈ Y, ∃ x ∈ X, c ≤ f x y) :
    ∃ x ∈ X, ∀ y ∈ Y, c ≤ f x y := by
  classical
  set T : ↥Y → Set E := fun y => X ∩ {x | c ≤ f x y.1} with hT
  have hTclosed : ∀ y : ↥Y, IsClosed (T y) := fun y =>
    isClosed_superlevel hXc.isClosed (hcont y.1 y.2) c
  have hFIP : ∀ u : Finset ↥Y, (X ∩ ⋂ y ∈ u, T y).Nonempty := by
    intro u
    have hkey : ∃ x ∈ X, ∀ i : ↥u, c ≤ f x i.1.1 := by
      refine finite_concave_minimax hXc hXne
        (F := fun (i : ↥u) (x : E) => f x i.1.1) ?_ ?_ c ?_
      · intro x1 hx1 x2 hx2 t ht
        obtain ⟨x3, hx3, h3⟩ := hmix x1 hx1 x2 hx2 t ht
        exact ⟨x3, hx3, fun i => h3 i.1.1 i.1.2⟩
      · intro i
        exact hcont i.1.1 i.1.2
      · intro lam hlam0 hlam1
        have hybarY : (∑ i : ↥u, lam i • i.1.1) ∈ Y :=
          hYconv.sum_mem (fun i _ => hlam0 i) hlam1 (fun i _ => i.1.2)
        obtain ⟨x, hx, hcx⟩ := hc _ hybarY
        refine ⟨x, hx, ?_⟩
        have hJ := (hconv x hx).map_sum_le (t := (Finset.univ : Finset ↥u)) (w := lam)
          (p := fun (i : ↥u) => i.1.1) (fun i _ => hlam0 i) hlam1 (fun i _ => i.1.2)
        simp only [smul_eq_mul] at hJ
        linarith
    obtain ⟨x, hx, hxall⟩ := hkey
    refine ⟨x, hx, ?_⟩
    simp only [Set.mem_iInter]
    intro y hy
    exact ⟨hx, hxall ⟨y, hy⟩⟩
  obtain ⟨x, hx, hxall⟩ := hXc.inter_iInter_nonempty T hTclosed hFIP
  exact ⟨x, hx, fun y hy => (Set.mem_iInter.mp hxall ⟨y, hy⟩).2⟩

end MiniMax

end

noncomputable section

namespace EQ4

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Elementwise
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
theorem eq_4_gen {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E'] [DecidableEq E']
    [Fintype K] [DecidableEq K] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (W : Matrix (B' × K) B ℂ) (rho : Matrix A A ℂ) (hrho : rho.PosSemidef) :
    IsGreatest
      {t : ℝ | ∃ C : Matrix (E × K) E' ℂ, Cᴴ * C ≤ 1 ∧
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
  have hset : {t : ℝ | ∃ C : Matrix (E × K) E' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖(gOp VN VM W C * rho).trace‖}
      = {t : ℝ | ∃ C : Matrix (E × K) E' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ x : A × B', ∑ y : E × K, ∑ y' : E',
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

/-- The `Fin r` specialisation, matching the published statement of Eq. (4). -/
theorem eq_4_main {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E'] [DecidableEq E']
    {r : ℕ} (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (W : Matrix (B' × Fin r) B ℂ) (rho : Matrix A A ℂ) (hrho : rho.PosSemidef) :
    IsGreatest
      {t : ℝ | ∃ C : Matrix (E × Fin r) E' ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖(gOp VN VM W C * rho).trace‖}
      (entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)) :=
  eq_4_gen VN VM W rho hrho

/-- **Every Stinespring map of an isometry is a channel**, for an arbitrary finite environment.
(The easy direction of `isChannel_iff_stinespring`, with `K` not restricted to `Fin r`.) -/
theorem isChannel_stinespring {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype K]
    (V : Matrix (Y × K) X ℂ) (hV : Vᴴ * V = 1) : IsChannel (stinespringMap V) := by
  classical
  set sg : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm with hsg
  set E : Fin (Fintype.card K) → Matrix Y X ℂ :=
    fun i => Matrix.of fun (y : Y) (x : X) => V (y, sg i) x with hE
  refine ⟨Fintype.card K, E, ?_, ?_⟩
  · ext a a'
    have h1 : (∑ i, (E i)ᴴ * E i) a a'
        = ∑ i, ∑ y : Y, conj (V (y, sg i) a) * V (y, sg i) a' := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun y _ => by
        rw [Matrix.conjTranspose_apply, RCLike.star_def, hE]
        rfl)
    have h2 : (∑ i, ∑ y : Y, conj (V (y, sg i) a) * V (y, sg i) a')
        = ∑ k : K, ∑ y : Y, conj (V (y, k) a) * V (y, k) a' :=
      Equiv.sum_comp sg (fun k => ∑ y : Y, conj (V (y, k) a) * V (y, k) a')
    have h3 : (Vᴴ * V) a a' = ∑ k : K, ∑ y : Y, conj (V (y, k) a) * V (y, k) a' := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun y _ => by
        rw [Matrix.conjTranspose_apply, RCLike.star_def]))
    rw [h1, h2, ← h3, hV]
  · intro rho
    ext b1 b2
    have hL : stinespringMap V rho b1 b2 = ∑ k : K, (V * rho * Vᴴ) (b1, k) (b2, k) := rfl
    have hR : krausApply E rho b1 b2 = ∑ i, (E i * rho * (E i)ᴴ) b1 b2 := by
      rw [krausApply, Matrix.sum_apply]
    rw [hL, hR, ← Equiv.sum_comp sg (fun k => (V * rho * Vᴴ) (b1, k) (b2, k))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hE, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]

/-- An isometry out of a nonempty space forces a nonempty target. -/
theorem nonempty_of_isometry {A Y : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Y]
    (V : Matrix Y A ℂ) (hV : Vᴴ * V = 1) : Nonempty Y := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨a⟩ := ‹Nonempty A›
  haveI := h
  have h0 : (Vᴴ * V : Matrix A A ℂ) a a = 0 := by
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty]
  rw [hV, Matrix.one_apply_eq] at h0
  exact one_ne_zero h0

/-- Zero-padding a contraction along an enlarged environment. -/
def padEnv {E E' K B : Type} (C : Matrix (E × K) E' ℂ) : Matrix (E × (K ⊕ B)) E' ℂ :=
  Matrix.of fun q e' => Sum.elim (fun k => C (q.1, k) e') (fun _ => 0) q.2

theorem padEnv_conjT_mul {E E' K B : Type} [Fintype E] [Fintype E'] [Fintype K] [Fintype B]
    [DecidableEq E'] (C : Matrix (E × K) E' ℂ) :
    (padEnv (B := B) C)ᴴ * padEnv (B := B) C = Cᴴ * C := by
  classical
  ext e1 e2
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.sum_sum_type]
  have h2 : (∑ b : B, (padEnv (B := B) C)ᴴ e1 (e, Sum.inr b)
      * padEnv (B := B) C (e, Sum.inr b) e2) = 0 := by
    refine Finset.sum_eq_zero (fun b _ => ?_)
    show _ * (0 : ℂ) = 0
    ring
  rw [h2, add_zero]
  rfl

theorem padEnv_contraction {E E' K B : Type} [Fintype E] [Fintype E'] [Fintype K] [Fintype B]
    [DecidableEq E'] {C : Matrix (E × K) E' ℂ} (hC : Cᴴ * C ≤ 1) :
    (padEnv (B := B) C)ᴴ * padEnv (B := B) C ≤ 1 := by
  rw [padEnv_conjT_mul]; exact hC

/-- **The Halmos dilation**: a contraction `W : B → B' ⊗ K` becomes an isometry
`B → B' ⊗ (K ⊕ B)` by appending `√(1 - WᴴW)` in a fresh environment slot. -/
def dilate {B B' K : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype K]
    (W : Matrix (B' × K) B ℂ) (b0 : B') : Matrix (B' × (K ⊕ B)) B ℂ :=
  Matrix.of fun p b => Sum.elim (fun k => W (p.1, k) b)
    (fun b2 => if p.1 = b0 then (CFC.sqrt (1 - Wᴴ * W) : Matrix B B ℂ) b2 b else 0) p.2

theorem dilate_isometry {B B' K : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype K] {W : Matrix (B' × K) B ℂ} (hW : Wᴴ * W ≤ 1) (b0 : B') :
    (dilate W b0)ᴴ * dilate W b0 = 1 := by
  classical
  have hps : (1 - Wᴴ * W).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hW)
  set D : Matrix B B ℂ := (CFC.sqrt (1 - Wᴴ * W) : Matrix B B ℂ) with hD
  have hDD : D * D = 1 - Wᴴ * W := by
    rw [hD, ← UHL.cfc_sqrt_eq_CFC_sqrt _ hps.nonneg]
    exact UHL.cfc_sqrt_mul_self hps
  have hDh : Dᴴ = D := by rw [hD]; exact sqrt_herm hps
  have e1 : ∀ (b' : B') (k : K) (x : B), dilate W b0 (b', Sum.inl k) x = W (b', k) x :=
    fun _ _ _ => rfl
  have e2 : ∀ (b' : B') (b2 x : B), dilate W b0 (b', Sum.inr b2) x
      = if b' = b0 then D b2 x else 0 := fun _ _ _ => rfl
  ext a a'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  have hsplit : ∀ b' : B',
      (∑ s : K ⊕ B, conj (dilate W b0 (b', s) a) * dilate W b0 (b', s) a')
      = (∑ k : K, conj (W (b', k) a) * W (b', k) a')
        + (if b' = b0 then ∑ b2 : B, conj (D b2 a) * D b2 a' else 0) := by
    intro b'
    rw [Fintype.sum_sum_type]
    have hi : (∑ k : K, conj (dilate W b0 (b', Sum.inl k) a)
          * dilate W b0 (b', Sum.inl k) a')
        = ∑ k : K, conj (W (b', k) a) * W (b', k) a' :=
      Finset.sum_congr rfl (fun k _ => by rw [e1, e1])
    have hj : (∑ b2 : B, conj (dilate W b0 (b', Sum.inr b2) a)
          * dilate W b0 (b', Sum.inr b2) a')
        = if b' = b0 then ∑ b2 : B, conj (D b2 a) * D b2 a' else 0 := by
      by_cases hb : b' = b0
      · rw [if_pos hb]
        exact Finset.sum_congr rfl (fun b2 _ => by rw [e2, e2, if_pos hb, if_pos hb])
      · rw [if_neg hb]
        exact Finset.sum_eq_zero (fun b2 _ => by rw [e2, if_neg hb, map_zero, zero_mul])
    rw [hi, hj]
  rw [Finset.sum_congr rfl (fun b' (_ : b' ∈ Finset.univ) => hsplit b'), Finset.sum_add_distrib]
  have hA : (∑ b' : B', ∑ k : K, conj (W (b', k) a) * W (b', k) a') = (Wᴴ * W) a a' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun k _ => by
      rw [Matrix.conjTranspose_apply, RCLike.star_def]))
  have hDa : (∑ b2 : B, conj (D b2 a) * D b2 a') = (1 - Wᴴ * W : Matrix B B ℂ) a a' := by
    have h1 : (∑ b2 : B, conj (D b2 a) * D b2 a') = (Dᴴ * D) a a' := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun b2 _ => by
        rw [Matrix.conjTranspose_apply, RCLike.star_def])
    rw [h1, hDh, hDD]
  have hB : (∑ b' : B', if b' = b0 then ∑ b2 : B, conj (D b2 a) * D b2 a' else 0)
      = (1 - Wᴴ * W : Matrix B B ℂ) a a' := by
    refine (Finset.sum_eq_single b0 (fun b' _ hne => by rw [if_neg hne])
      (fun h => absurd (Finset.mem_univ b0) h)).trans ?_
    rw [if_pos rfl, hDa]
  rw [hA, hB, Matrix.sub_apply]
  ring

theorem gMat_dilate {B E B' E' K : Type} [Fintype B] [DecidableEq B] [Fintype B']
    [DecidableEq B'] [Fintype K] (W : Matrix (B' × K) B ℂ) (C : Matrix (E × K) E' ℂ)
    (b0 : B') : gMat (dilate W b0) (padEnv (B := B) C) = gMat W C := by
  classical
  ext p q
  have h0 : gMat (dilate W b0) (padEnv (B := B) C) p q
      = ∑ s : K ⊕ B, star (padEnv (B := B) C (q.2, s) p.2)
          * dilate W b0 (p.1, s) q.1 := rfl
  have h1 : gMat W C p q = ∑ k : K, star (C (q.2, k) p.2) * W (p.1, k) q.1 := rfl
  rw [h0, h1, Fintype.sum_sum_type]
  have hz : (∑ b2 : B, star (padEnv (B := B) C (q.2, Sum.inr b2) p.2)
      * dilate W b0 (p.1, Sum.inr b2) q.1) = 0 := by
    refine Finset.sum_eq_zero (fun b2 _ => ?_)
    show star (0 : ℂ) * _ = 0
    rw [star_zero, zero_mul]
  rw [hz, add_zero]
  exact Finset.sum_congr rfl (fun k _ => rfl)

theorem gOp_dilate {A B E B' E' K : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype E]
    [Fintype B'] [DecidableEq B'] [Fintype E'] [Fintype K] (VN : Matrix (B × E) A ℂ)
    (VM : Matrix (B' × E') A ℂ) (W : Matrix (B' × K) B ℂ) (C : Matrix (E × K) E' ℂ)
    (b0 : B') :
    gOp VN VM (dilate W b0) (padEnv (B := B) C) = gOp VN VM W C := by
  rw [gOp_eq, gOp_eq, gMat_dilate]

/-- **The unit-ball relaxation.**  For a contraction `W` there is a genuine channel `R` whose
entanglement fidelity dominates every overlap `|g_ρ(W, C)|`.  The channel is the Halmos
dilation of `W`; one `R` serves every `ρ` and every `C`. -/
theorem unit_ball_main {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] {r : ℕ} (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (hVM : VMᴴ * VM = 1) (W : Matrix (B' × Fin r) B ℂ) (hW : Wᴴ * W ≤ 1) :
    ∃ R : Superop B B', IsChannel R ∧
      ∀ rho : Matrix A A ℂ, PeresTerno.IsDensityMatrix rho →
        ∀ C : Matrix (E × Fin r) E' ℂ, Cᴴ * C ≤ 1 →
          ‖(gOp VN VM W C * rho).trace‖
            ≤ entFid rho (R ∘ stinespringMap VN) (stinespringMap VM) := by
  classical
  obtain ⟨p0⟩ : Nonempty (B' × E') := nonempty_of_isometry VM hVM
  refine ⟨stinespringMap (dilate W p0.1),
    isChannel_stinespring _ (dilate_isometry hW p0.1), ?_⟩
  intro rho hrho C hC
  exact (eq_4_gen VN VM (dilate W p0.1) rho hrho.1).2
    ⟨padEnv (B := B) C, padEnv_contraction hC, by rw [gOp_dilate]⟩

/-- Swap the two output factors of a dilation. -/
def swapIdx {X Y K : Type} (V : Matrix (Y × K) X ℂ) : Matrix (K × Y) X ℂ :=
  Matrix.of fun p x => V (p.2, p.1) x

/-- **The complementary map is a Stinespring map of the swapped dilation.** -/
theorem stinespringComp_eq {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]
    (V : Matrix (Y × K) X ℂ) : stinespringComp V = stinespringMap (swapIdx V) := by
  funext rho
  ext k1 k2
  have hL : stinespringComp V rho k1 k2 = ∑ y : Y, (V * rho * Vᴴ) (y, k1) (y, k2) := rfl
  have hR : stinespringMap (swapIdx V) rho k1 k2
      = ∑ y : Y, (swapIdx V * rho * (swapIdx V)ᴴ) (k1, y) (k2, y) := rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapIdx, Matrix.of_apply]

/-- **Fidelity is symmetric.**  Immediate from `tr √(YᴴY) = tr √(YYᴴ)` with `Y = ΨᴴΦ`. -/
theorem rootFidelity_symm {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] (Psi : Matrix X Y ℂ) (Phi : Matrix X Y' ℂ) :
    QAlgorithms.rootFidelity (Psi * Psiᴴ) (Phi * Phiᴴ)
      = QAlgorithms.rootFidelity (Phi * Phiᴴ) (Psi * Psiᴴ) := by
  rw [UHL.rootFidelity_eq, UHL.rootFidelity_eq]
  have h : Phiᴴ * Psi = (Psiᴴ * Phi)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Matrix.conjTranspose_conjTranspose]
  exact UHL.trace_cfc_sqrt_comm (Psiᴴ * Phi)

/-- Permute five nested sums: `(1,2,3,4,5) ↦ (4,1,5,3,2)`. -/
theorem sum5_perm {M : Type} [AddCommMonoid M] {I1 I2 I3 I4 I5 : Type} [Fintype I1] [Fintype I2]
    [Fintype I3] [Fintype I4] [Fintype I5] (f : I1 → I2 → I3 → I4 → I5 → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ d, ∑ a, ∑ e, ∑ c, ∑ b, f a b c d e := by
  classical
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ p : I1 × I2 × I3 × I4 × I5, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp [Fintype.sum_prod_type]
  have h2 : (∑ d, ∑ a, ∑ e, ∑ c, ∑ b, f a b c d e)
      = ∑ q : I4 × I1 × I5 × I3 × I2, f q.2.1 q.2.2.2.2 q.2.2.2.1 q.1 q.2.2.1 := by
    simp [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.1, p.1, p.2.2.2.2, p.2.2.1, p.2.1),
     fun q => (q.2.1, q.2.2.2.2, q.2.2.2.1, q.1, q.2.2.1),
     fun p => rfl, fun q => rfl⟩ _ _ (fun p => rfl)

theorem psiN_refl {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    (VN : Matrix (B × E) A ℂ) (rho : Matrix A A ℂ) (r : A) (e : E) (b : B) :
    psiOf (swapIdx VN) rho ((r, e), b) = (VN *ᵥ sqCol rho r) (b, e) := rfl

/-- The reflected folding lemma: `φ₂` absorbs the `e'`-sum against `C`. -/
theorem psi_fold_refl {A B' E E' K : Type} [Fintype A] [DecidableEq A] [Fintype B']
    [Fintype E'] [Fintype E] [Fintype K] (VM : Matrix (B' × E') A ℂ) (C : Matrix (E × K) E' ℂ)
    (rho : Matrix A A ℂ) (r : A) (e : E) (b' : B') (k : K) :
    psiOf (vComp (swapIdx VM) C) rho ((r, e), (b', k))
      = ∑ e' : E', C (e, k) e' * (VM *ᵥ sqCol rho r) (b', e') := by
  classical
  have hv : ∀ e' : E', (VM *ᵥ sqCol rho r) (b', e') = ∑ a, VM (b', e') a * CFC.sqrt rho a r :=
    fun _ => rfl
  rw [psiOf]
  simp only [vComp, swapIdx, Matrix.of_apply]
  have hL : (∑ a, (∑ e' : E', C (e, k) e' * VM (b', e') a) * CFC.sqrt rho a r)
      = ∑ a, ∑ e' : E', C (e, k) e' * VM (b', e') a * CFC.sqrt rho a r := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
  have hR : (∑ e' : E', C (e, k) e' * (VM *ᵥ sqCol rho r) (b', e'))
      = ∑ e' : E', ∑ a, C (e, k) e' * VM (b', e') a * CFC.sqrt rho a r := by
    refine Finset.sum_congr rfl (fun e' _ => ?_)
    rw [hv e', Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [hL, hR, Finset.sum_comm]

theorem gMat_mulVec_raw {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    [Fintype B'] [Fintype E'] [Fintype K] (VN : Matrix (B × E) A ℂ) (W : Matrix (B' × K) B ℂ)
    (C : Matrix (E × K) E' ℂ) (rho : Matrix A A ℂ) (r : A) (p : B' × E') :
    (gMat W C *ᵥ (VN *ᵥ sqCol rho r)) p
      = ∑ b, ∑ e, ∑ k, star (C (e, k) p.2) * W (p.1, k) b
          * (VN *ᵥ sqCol rho r) (b, e) := by
  classical
  have h0 : (gMat W C *ᵥ (VN *ᵥ sqCol rho r)) p
      = ∑ q : B × E, gMat W C p q * (VN *ᵥ sqCol rho r) q := rfl
  rw [h0, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun e _ => ?_))
  have hg : gMat W C p (b, e) = ∑ k, star (C (e, k) p.2) * W (p.1, k) b := rfl
  rw [hg, Finset.sum_mul]

/-- **The reflected overlap identity.** The same `gOp` trace, read as the Uhlmann overlap of the
two *complementary* purifications, with `W` as the contraction. -/
theorem gOp_trace_eq_refl {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [Fintype E] [Fintype B'] [Fintype E'] [Fintype K]
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) (W : Matrix (B' × K) B ℂ)
    (C : Matrix (E × K) E' ℂ) {rho : Matrix A A ℂ} (hrho : rho.PosSemidef) :
    (gOp VN VM W C * rho).trace
      = ∑ x : A × E, ∑ y' : B' × K, ∑ y : B,
          star (psiOf (vComp (swapIdx VM) C) rho (x, y')) * W y' y
            * psiOf (swapIdx VN) rho (x, y) := by
  classical
  rw [gOp_eq, trace_mul_density _ hrho]
  have hterm : ∀ r : A, star (sqCol rho r) ⬝ᵥ ((VMᴴ * gMat W C * VN) *ᵥ sqCol rho r)
      = ∑ b', ∑ e', ∑ b, ∑ e, ∑ k,
          conj ((VM *ᵥ sqCol rho r) (b', e')) * (star (C (e, k) e') * W (b', k) b
            * (VN *ᵥ sqCol rho r) (b, e)) := by
    intro r
    rw [dot_conjT_mul, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun e' _ => ?_))
    rw [gMat_mulVec_raw]
    simp only [Pi.star_apply, RCLike.star_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => by rw [Finset.mul_sum])
  rw [Finset.sum_congr rfl (fun r (_ : r ∈ Finset.univ) => hterm r)]
  have hRHS : (∑ x : A × E, ∑ y' : B' × K, ∑ y : B,
        star (psiOf (vComp (swapIdx VM) C) rho (x, y')) * W y' y
          * psiOf (swapIdx VN) rho (x, y))
      = ∑ r : A, ∑ e : E, ∑ b' : B', ∑ k : K, ∑ b : B, ∑ e' : E',
          conj ((VM *ᵥ sqCol rho r) (b', e')) * (star (C (e, k) e') * W (b', k) b
            * (VN *ᵥ sqCol rho r) (b, e)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun k _ => ?_))
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [psi_fold_refl, psiN_refl, star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e' _ => ?_)
    simp only [RCLike.star_def, map_mul]
    ring
  rw [hRHS]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact sum5_perm (fun b' e' b e k => conj ((VM *ᵥ sqCol rho r) (b', e'))
    * (star (C (e, k) e') * W (b', k) b * (VN *ᵥ sqCol rho r) (b, e)))

/-- **The reflected form of Eq. (4).**  Fixing the isometry `C` (the recovery `R'`), the
entanglement fidelity `F_ρ(N̂, R'M̂)` is the largest `|g_ρ(W, C)|` over contractions `W`. -/
theorem eq_4_reflected_gen {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] [Fintype K] [DecidableEq K]
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) (C : Matrix (E × K) E' ℂ)
    (rho : Matrix A A ℂ) (hrho : rho.PosSemidef) :
    IsGreatest
      {t : ℝ | ∃ W : Matrix (B' × K) B ℂ, Wᴴ * W ≤ 1 ∧
        t = ‖(gOp VN VM W C * rho).trace‖}
      (entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)) := by
  classical
  have hcomp : (stinespringMap C ∘ stinespringComp VM)
      = stinespringMap (vComp (swapIdx VM) C) := by
    rw [stinespringComp_eq]
    funext x
    exact stinespring_comp (swapIdx VM) C x
  have hval : entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)
      = QAlgorithms.rootFidelity
          (UHL.amp (psiOf (swapIdx VN) rho) * (UHL.amp (psiOf (swapIdx VN) rho))ᴴ)
          (UHL.amp (psiOf (vComp (swapIdx VM) C) rho)
            * (UHL.amp (psiOf (vComp (swapIdx VM) C) rho))ᴴ) := by
    rw [entFid, hcomp, stinespringComp_eq, idTensor_stinespring_purif,
      idTensor_stinespring_purif, UHL.partialTraceRight_vecMulVec,
      UHL.partialTraceRight_vecMulVec]
  have hset : {t : ℝ | ∃ W : Matrix (B' × K) B ℂ, Wᴴ * W ≤ 1 ∧
        t = ‖(gOp VN VM W C * rho).trace‖}
      = {t : ℝ | ∃ W : Matrix (B' × K) B ℂ, Wᴴ * W ≤ 1 ∧
        t = ‖∑ x : A × E, ∑ y' : B' × K, ∑ y : B,
            star (psiOf (vComp (swapIdx VM) C) rho (x, y')) * W y' y
              * psiOf (swapIdx VN) rho (x, y)‖} := by
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact ⟨W, hW, by rw [gOp_trace_eq_refl VN VM W C hrho]⟩
    · rintro ⟨W, hW, rfl⟩
      exact ⟨W, hW, by rw [gOp_trace_eq_refl VN VM W C hrho]⟩
  rw [hval, rootFidelity_symm, hset]
  have h := UHL.uhlmann_main (psiOf (vComp (swapIdx VM) C) rho) (psiOf (swapIdx VN) rho)
  rw [UHL.partialTraceRight_vecMulVec, UHL.partialTraceRight_vecMulVec] at h
  exact h

theorem amp_sqrt {n : Type} [Fintype n] [DecidableEq n] (rho : Matrix n n ℂ) :
    UHL.amp (fun p : n × n => CFC.sqrt rho p.1 p.2) = (CFC.sqrt rho : Matrix n n ℂ) := rfl

/-- **Uhlmann for positive semidefinite matrices.**  `rootFidelity rho sigma` is the greatest
pairing `|⟨C, √rho √sigma⟩|` over contractions `C`, and it is attained. -/
theorem uhlmann_psd {n : Type} [Fintype n] [DecidableEq n] {rho sigma : Matrix n n ℂ}
    (hrho : rho.PosSemidef) (hsigma : sigma.PosSemidef) :
    IsGreatest
      {t : ℝ | ∃ C : Matrix n n ℂ, Cᴴ * C ≤ 1 ∧
        t = ‖∑ x : n, ∑ y : n, ∑ y' : n,
          star ((CFC.sqrt rho : Matrix n n ℂ) x y) * C y y'
            * (CFC.sqrt sigma : Matrix n n ℂ) x y'‖}
      (QAlgorithms.rootFidelity rho sigma) := by
  have h := UHL.uhlmann_main (fun p : n × n => (CFC.sqrt rho : Matrix n n ℂ) p.1 p.2)
      (fun p : n × n => (CFC.sqrt sigma : Matrix n n ℂ) p.1 p.2)
  rw [UHL.partialTraceRight_vecMulVec, UHL.partialTraceRight_vecMulVec, amp_sqrt, amp_sqrt,
    sqrt_factor hrho, sqrt_factor hsigma] at h
  exact h

/-- The purification amplitude of a mixture `p rho1 + (1-p) rho2`, on the doubled purifying
system `n ⊕ n`. -/
def mixAmp {n : Type} [Fintype n] [DecidableEq n] (rho1 rho2 : Matrix n n ℂ) (p : ℝ) :
    n × (n ⊕ n) → ℂ :=
  fun q => Sum.elim
    (fun y => ((Real.sqrt p : ℝ) : ℂ) * (CFC.sqrt rho1 : Matrix n n ℂ) q.1 y)
    (fun y => ((Real.sqrt (1 - p) : ℝ) : ℂ) * (CFC.sqrt rho2 : Matrix n n ℂ) q.1 y) q.2

theorem sqrt_col_sum {n : Type} [Fintype n] [DecidableEq n] {rho : Matrix n n ℂ}
    (hrho : rho.PosSemidef) (x x' : n) :
    (∑ y : n, (CFC.sqrt rho : Matrix n n ℂ) x y
      * conj ((CFC.sqrt rho : Matrix n n ℂ) x' y)) = rho x x' := by
  have hfac : (CFC.sqrt rho * (CFC.sqrt rho)ᴴ : Matrix n n ℂ) = rho := sqrt_factor hrho
  conv_rhs => rw [← hfac]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun y _ => by rw [Matrix.conjTranspose_apply, RCLike.star_def])

theorem amp_mix {n : Type} [Fintype n] [DecidableEq n] {rho1 rho2 : Matrix n n ℂ}
    (hrho1 : rho1.PosSemidef) (hrho2 : rho2.PosSemidef) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    UHL.amp (mixAmp rho1 rho2 p) * (UHL.amp (mixAmp rho1 rho2 p))ᴴ
      = ((p : ℝ) : ℂ) • rho1 + (((1 - p : ℝ)) : ℂ) • rho2 := by
  classical
  have hsp : ((Real.sqrt p : ℝ) : ℂ) * conj ((Real.sqrt p : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hsq : ((Real.sqrt (1 - p) : ℝ) : ℂ) * conj ((Real.sqrt (1 - p) : ℝ) : ℂ)
      = (((1 - p : ℝ)) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hb1 : (∑ y : n, UHL.amp (mixAmp rho1 rho2 p) x (Sum.inl y)
        * (UHL.amp (mixAmp rho1 rho2 p))ᴴ (Sum.inl y) x')
      = ((p : ℝ) : ℂ) * rho1 x x' := by
    have hstep : ∀ y : n, UHL.amp (mixAmp rho1 rho2 p) x (Sum.inl y)
        * (UHL.amp (mixAmp rho1 rho2 p))ᴴ (Sum.inl y) x'
        = (((Real.sqrt p : ℝ) : ℂ) * conj ((Real.sqrt p : ℝ) : ℂ))
          * ((CFC.sqrt rho1 : Matrix n n ℂ) x y
            * conj ((CFC.sqrt rho1 : Matrix n n ℂ) x' y)) := by
      intro y
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, UHL.amp, Matrix.of_apply,
        mixAmp, Sum.elim_inl, map_mul]
      ring
    rw [Finset.sum_congr rfl (fun y _ => hstep y), ← Finset.mul_sum, hsp,
      sqrt_col_sum hrho1 x x']
  have hb2 : (∑ y : n, UHL.amp (mixAmp rho1 rho2 p) x (Sum.inr y)
        * (UHL.amp (mixAmp rho1 rho2 p))ᴴ (Sum.inr y) x')
      = (((1 - p : ℝ)) : ℂ) * rho2 x x' := by
    have hstep : ∀ y : n, UHL.amp (mixAmp rho1 rho2 p) x (Sum.inr y)
        * (UHL.amp (mixAmp rho1 rho2 p))ᴴ (Sum.inr y) x'
        = (((Real.sqrt (1 - p) : ℝ) : ℂ) * conj ((Real.sqrt (1 - p) : ℝ) : ℂ))
          * ((CFC.sqrt rho2 : Matrix n n ℂ) x y
            * conj ((CFC.sqrt rho2 : Matrix n n ℂ) x' y)) := by
      intro y
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, UHL.amp, Matrix.of_apply,
        mixAmp, Sum.elim_inr, map_mul]
      ring
    rw [Finset.sum_congr rfl (fun y _ => hstep y), ← Finset.mul_sum, hsq,
      sqrt_col_sum hrho2 x x']
  rw [hb1, hb2, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]

/-- A block-diagonal matrix of contractions is a contraction. -/
theorem fromBlocks_diag_contraction {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {C1 : Matrix a a ℂ} {C2 : Matrix b b ℂ}
    (h1 : C1ᴴ * C1 ≤ 1) (h2 : C2ᴴ * C2 ≤ 1) :
    (Matrix.fromBlocks C1 0 0 C2)ᴴ * Matrix.fromBlocks C1 0 0 C2 ≤ 1 := by
  classical
  rw [UHL.contraction_iff]
  intro x
  have hx : x = Sum.elim (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)) := by
    funext s; cases s <;> rfl
  rw [hx, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have k1 := (UHL.contraction_iff C1).mp h1 (fun i => x (Sum.inl i))
  have k2 := (UHL.contraction_iff C2).mp h2 (fun j => x (Sum.inr j))
  simp only [Sum.elim_inl, Sum.elim_inr]
  linarith

/-- The Uhlmann overlap functional. -/
def ovl {n : Type} [Fintype n] [DecidableEq n] (rho sigma : Matrix n n ℂ)
    (C : Matrix n n ℂ) : ℂ :=
  ∑ x : n, ∑ y : n, ∑ y' : n, star ((CFC.sqrt rho : Matrix n n ℂ) x y) * C y y'
    * (CFC.sqrt sigma : Matrix n n ℂ) x y'

theorem ovl_smul {n : Type} [Fintype n] [DecidableEq n] (rho sigma : Matrix n n ℂ)
    (u : ℂ) (C : Matrix n n ℂ) : ovl rho sigma (u • C) = u * ovl rho sigma C := by
  rw [ovl, ovl, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y' _ => by
    rw [Matrix.smul_apply, smul_eq_mul]; ring)

/-- **The optimal contraction can be phase-aligned** so that the overlap is the fidelity
itself, as a nonnegative real. -/
theorem exists_real_overlap {n : Type} [Fintype n] [DecidableEq n] {rho sigma : Matrix n n ℂ}
    (hrho : rho.PosSemidef) (hsigma : sigma.PosSemidef) :
    ∃ C : Matrix n n ℂ, Cᴴ * C ≤ 1 ∧
      ovl rho sigma C = ((QAlgorithms.rootFidelity rho sigma : ℝ) : ℂ) := by
  classical
  obtain ⟨C, hC, hval⟩ := (uhlmann_psd hrho hsigma).1
  have hval' : QAlgorithms.rootFidelity rho sigma = ‖ovl rho sigma C‖ := hval
  by_cases hz : ovl rho sigma C = 0
  · exact ⟨C, hC, by rw [hz, hval', hz, norm_zero, Complex.ofReal_zero]⟩
  · set z : ℂ := ovl rho sigma C with hzdef
    have hnormpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    set u : ℂ := (starRingEnd ℂ) z / ((‖z‖ : ℝ) : ℂ) with hu
    have hnz : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnormpos.ne'
    have huz : u * z = ((‖z‖ : ℝ) : ℂ) := by
      rw [hu]
      field_simp
      rw [RCLike.conj_mul]
      norm_cast
    have hunorm : ‖u‖ = 1 := by
      rw [hu, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hnormpos.le]
      exact div_self hnormpos.ne'
    refine ⟨u • C, ?_, ?_⟩
    · have hcu : (starRingEnd ℂ) u * u = 1 := by
        rw [RCLike.conj_mul, hunorm]; norm_num
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        RCLike.star_def, hcu, one_smul]
      exact hC
    · rw [ovl_smul, ← hzdef, huz, hval']

/-- **The mixture overlap separates** across a block-diagonal contraction. -/
theorem mix_overlap {n : Type} [Fintype n] [DecidableEq n]
    (rho1 rho2 sigma1 sigma2 : Matrix n n ℂ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C1 C2 : Matrix n n ℂ) :
    (∑ x : n, ∑ s : n ⊕ n, ∑ s' : n ⊕ n,
        star (mixAmp rho1 rho2 p (x, s)) * (Matrix.fromBlocks C1 0 0 C2) s s'
          * mixAmp sigma1 sigma2 p (x, s'))
      = ((p : ℝ) : ℂ) * ovl rho1 sigma1 C1
        + (((1 - p : ℝ)) : ℂ) * ovl rho2 sigma2 C2 := by
  classical
  have e12 : ∀ (y y' : n), (Matrix.fromBlocks C1 0 0 C2) (Sum.inl y) (Sum.inr y') = 0 :=
    fun _ _ => rfl
  have e21 : ∀ (y y' : n), (Matrix.fromBlocks C1 0 0 C2) (Sum.inr y) (Sum.inl y') = 0 :=
    fun _ _ => rfl
  have e11 : ∀ (y y' : n), (Matrix.fromBlocks C1 0 0 C2) (Sum.inl y) (Sum.inl y') = C1 y y' :=
    fun _ _ => rfl
  have e22 : ∀ (y y' : n), (Matrix.fromBlocks C1 0 0 C2) (Sum.inr y) (Sum.inr y') = C2 y y' :=
    fun _ _ => rfl
  have mr1 : ∀ (x y : n), mixAmp rho1 rho2 p (x, Sum.inl y)
      = ((Real.sqrt p : ℝ) : ℂ) * (CFC.sqrt rho1 : Matrix n n ℂ) x y := fun _ _ => rfl
  have mr2 : ∀ (x y : n), mixAmp rho1 rho2 p (x, Sum.inr y)
      = ((Real.sqrt (1 - p) : ℝ) : ℂ) * (CFC.sqrt rho2 : Matrix n n ℂ) x y := fun _ _ => rfl
  have ms1 : ∀ (x y : n), mixAmp sigma1 sigma2 p (x, Sum.inl y)
      = ((Real.sqrt p : ℝ) : ℂ) * (CFC.sqrt sigma1 : Matrix n n ℂ) x y := fun _ _ => rfl
  have ms2 : ∀ (x y : n), mixAmp sigma1 sigma2 p (x, Sum.inr y)
      = ((Real.sqrt (1 - p) : ℝ) : ℂ) * (CFC.sqrt sigma2 : Matrix n n ℂ) x y := fun _ _ => rfl
  have hcp : star (((Real.sqrt p : ℝ) : ℂ)) = ((Real.sqrt p : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hcq : star (((Real.sqrt (1 - p) : ℝ) : ℂ)) = ((Real.sqrt (1 - p) : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hpp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have hqq : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ)
      = (((1 - p : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  rw [ovl, ovl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Fintype.sum_sum_type]
  have hA : (∑ y : n, ∑ s' : n ⊕ n,
        star (mixAmp rho1 rho2 p (x, Sum.inl y))
          * (Matrix.fromBlocks C1 0 0 C2) (Sum.inl y) s'
          * mixAmp sigma1 sigma2 p (x, s'))
      = ((p : ℝ) : ℂ) * ∑ y : n, ∑ y' : n,
          star ((CFC.sqrt rho1 : Matrix n n ℂ) x y) * C1 y y'
            * (CFC.sqrt sigma1 : Matrix n n ℂ) x y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Fintype.sum_sum_type]
    have hz : (∑ y' : n, star (mixAmp rho1 rho2 p (x, Sum.inl y))
        * (Matrix.fromBlocks C1 0 0 C2) (Sum.inl y) (Sum.inr y')
        * mixAmp sigma1 sigma2 p (x, Sum.inr y')) = 0 := by
      refine Finset.sum_eq_zero (fun y' _ => ?_)
      rw [e12, mul_zero, zero_mul]
    rw [hz, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y' _ => ?_)
    rw [mr1, ms1, e11, star_mul', hcp, ← hpp]
    ring
  have hB : (∑ y : n, ∑ s' : n ⊕ n,
        star (mixAmp rho1 rho2 p (x, Sum.inr y))
          * (Matrix.fromBlocks C1 0 0 C2) (Sum.inr y) s'
          * mixAmp sigma1 sigma2 p (x, s'))
      = (((1 - p : ℝ)) : ℂ) * ∑ y : n, ∑ y' : n,
          star ((CFC.sqrt rho2 : Matrix n n ℂ) x y) * C2 y y'
            * (CFC.sqrt sigma2 : Matrix n n ℂ) x y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Fintype.sum_sum_type]
    have hz : (∑ y' : n, star (mixAmp rho1 rho2 p (x, Sum.inr y))
        * (Matrix.fromBlocks C1 0 0 C2) (Sum.inr y) (Sum.inl y')
        * mixAmp sigma1 sigma2 p (x, Sum.inl y')) = 0 := by
      refine Finset.sum_eq_zero (fun y' _ => ?_)
      rw [e21, mul_zero, zero_mul]
    rw [hz, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y' _ => ?_)
    rw [mr2, ms2, e22, star_mul', hcq, ← hqq]
    ring
  rw [hA, hB]

theorem rootFidelity_nonneg {n : Type} [Fintype n] [DecidableEq n] {rho sigma : Matrix n n ℂ}
    (hrho : rho.PosSemidef) (hsigma : sigma.PosSemidef) :
    0 ≤ QAlgorithms.rootFidelity rho sigma := by
  refine (uhlmann_psd hrho hsigma).2 ⟨0, ?_, ?_⟩
  · rw [Matrix.conjTranspose_zero, Matrix.zero_mul, ← sub_nonneg, sub_zero,
      Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one
  · have : (∑ x : n, ∑ y : n, ∑ y' : n,
        star ((CFC.sqrt rho : Matrix n n ℂ) x y) * (0 : Matrix n n ℂ) y y'
          * (CFC.sqrt sigma : Matrix n n ℂ) x y') = 0 := by
      refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ =>
        Finset.sum_eq_zero (fun y' _ => ?_)))
      rw [Matrix.zero_apply, mul_zero, zero_mul]
    rw [this, norm_zero]

/-- **Joint concavity of the root fidelity.**  Proved from Uhlmann's theorem by combining the
two optimal contractions block-diagonally on the doubled purifying system. -/
theorem rootFidelity_concave {n : Type} [Fintype n] [DecidableEq n]
    {rho1 rho2 sigma1 sigma2 : Matrix n n ℂ}
    (hrho1 : rho1.PosSemidef) (hrho2 : rho2.PosSemidef)
    (hsigma1 : sigma1.PosSemidef) (hsigma2 : sigma2.PosSemidef)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * QAlgorithms.rootFidelity rho1 sigma1 + (1 - p) * QAlgorithms.rootFidelity rho2 sigma2
      ≤ QAlgorithms.rootFidelity (((p : ℝ) : ℂ) • rho1 + (((1 - p : ℝ)) : ℂ) • rho2)
          (((p : ℝ) : ℂ) • sigma1 + (((1 - p : ℝ)) : ℂ) • sigma2) := by
  classical
  obtain ⟨C1, hC1, hv1⟩ := exists_real_overlap hrho1 hsigma1
  obtain ⟨C2, hC2, hv2⟩ := exists_real_overlap hrho2 hsigma2
  have h := UHL.uhlmann_main (mixAmp rho1 rho2 p) (mixAmp sigma1 sigma2 p)
  rw [UHL.partialTraceRight_vecMulVec, UHL.partialTraceRight_vecMulVec,
    amp_mix hrho1 hrho2 hp0 hp1, amp_mix hsigma1 hsigma2 hp0 hp1] at h
  refine h.2 ⟨Matrix.fromBlocks C1 0 0 C2, fromBlocks_diag_contraction hC1 hC2, ?_⟩
  rw [mix_overlap rho1 rho2 sigma1 sigma2 hp0 hp1 C1 C2, hv1, hv2,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg]
  nlinarith [rootFidelity_nonneg hrho1 hsigma1, rootFidelity_nonneg hrho2 hsigma2]

/-! ### Choi matrices and the Kraus rank bound

A channel `B → B'` is determined by its Choi matrix, which lives in the *fixed* finite space
`Matrix (B × B') (B × B') ℂ`.  Taking the columns of its positive square root turns any channel
into a Kraus family indexed by `B × B'`, with no spectral theory: `sqrt_factor` does all the work.
-/

/-- Full reversal of a triple sum. -/
theorem sum3_rev {M : Type} [AddCommMonoid M] {A1 A2 A3 : Type} [Fintype A1] [Fintype A2]
    [Fintype A3] (f : A1 → A2 → A3 → M) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ y, ∑ x, f x y z := by
  classical
  have h1 : (∑ x, ∑ y, ∑ z, f x y z) = ∑ p : A1 × A2 × A3, f p.1 p.2.1 p.2.2 := by
    simp [Fintype.sum_prod_type]
  have h2 : (∑ z, ∑ y, ∑ x, f x y z) = ∑ q : A3 × A2 × A1, f q.2.2 q.2.1 q.1 := by
    simp [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.2.1, p.1), fun q => (q.2.2, q.2.1, q.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

/-- The Choi matrix of a Kraus family, indexed by `B × B'`. -/
def choiOf {K B B' : Type} [Fintype K] [Fintype B] [Fintype B']
    (E : K → Matrix B' B ℂ) : Matrix (B × B') (B × B') ℂ :=
  Matrix.of fun x y => ∑ j, E j x.2 x.1 * star (E j y.2 y.1)

/-- The superoperator determined by a Choi matrix.  Linear in `J`. -/
def choiApply {B B' : Type} [Fintype B] [Fintype B']
    (J : Matrix (B × B') (B × B') ℂ) : Superop B B' :=
  fun rho => Matrix.of fun y1 y2 => ∑ b1, ∑ b2, rho b1 b2 * J (b1, y1) (b2, y2)

/-- A Kraus family acts through its Choi matrix alone. -/
theorem krausApply_eq_choiApply {K B B' : Type} [Fintype K] [Fintype B] [Fintype B']
    (E : K → Matrix B' B ℂ) (rho : Matrix B B ℂ) :
    krausApply E rho = choiApply (choiOf E) rho := by
  classical
  ext y1 y2
  have hL : (krausApply E rho) y1 y2
      = ∑ j, ∑ b2, ∑ b1, E j y1 b1 * rho b1 b2 * star (E j y2 b2) := by
    simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, Finset.sum_mul]
  have hR : (choiApply (choiOf E) rho) y1 y2
      = ∑ b1, ∑ b2, ∑ j, E j y1 b1 * rho b1 b2 * star (E j y2 b2) := by
    simp only [choiApply, choiOf, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b1 _ => Finset.sum_congr rfl (fun b2 _ => ?_))
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hL, hR, sum3_rev]

/-- Choi matrices are positive semidefinite. -/
theorem choiOf_posSemidef {K B B' : Type} [Fintype K] [Fintype B] [Fintype B']
    (E : K → Matrix B' B ℂ) : (choiOf E).PosSemidef := by
  have h : choiOf E = (Matrix.of fun (x : B × B') (j : K) => E j x.2 x.1) *
      (Matrix.of fun (x : B × B') (j : K) => E j x.2 x.1)ᴴ := by
    ext x y
    simp [choiOf, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Trace preservation, read off the Choi matrix. -/
def ChoiTP {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B']
    (J : Matrix (B × B') (B × B') ℂ) : Prop :=
  ∀ b1 b2, ∑ y : B', J (b1, y) (b2, y) = (1 : Matrix B B ℂ) b2 b1

theorem choiTP_of_isKrausFamily {K B B' : Type} [Fintype K] [Fintype B] [DecidableEq B]
    [Fintype B'] (E : K → Matrix B' B ℂ) (hE : IsKrausFamily E) : ChoiTP (choiOf E) := by
  classical
  intro b1 b2
  have h1 : (∑ j, (E j)ᴴ * E j) b2 b1 = (1 : Matrix B B ℂ) b2 b1 := by rw [hE]
  rw [← h1]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    choiOf, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- The Kraus family read off the columns of the positive square root of a Choi matrix.
Indexed by `B × B'`: this is the rank bound. -/
def krausOfChoi {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (J : Matrix (B × B') (B × B') ℂ) : (B × B') → Matrix B' B ℂ :=
  fun c => Matrix.of fun y b => (CFC.sqrt J : Matrix (B × B') (B × B') ℂ) (b, y) c

theorem choiOf_krausOfChoi {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B']
    [DecidableEq B'] {J : Matrix (B × B') (B × B') ℂ} (hJ : J.PosSemidef) :
    choiOf (krausOfChoi J) = J := by
  classical
  have hfac := sqrt_factor hJ
  ext x y
  have hx : ((x.1, x.2) : B × B') = x := rfl
  have hy : ((y.1, y.2) : B × B') = y := rfl
  calc choiOf (krausOfChoi J) x y
      = ∑ c, (CFC.sqrt J : Matrix (B × B') (B × B') ℂ) x c
          * star ((CFC.sqrt J : Matrix (B × B') (B × B') ℂ) y c) := by
        simp only [choiOf, krausOfChoi, Matrix.of_apply, hx, hy]
    _ = (CFC.sqrt J * (CFC.sqrt J : Matrix (B × B') (B × B') ℂ)ᴴ) x y := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun c _ => by
          rw [Matrix.conjTranspose_apply, RCLike.star_def])
    _ = J x y := by rw [hfac]

/-- **Kraus rank bound.**  Every channel `B → B'` has a Kraus family indexed by `B × B'`. -/
theorem kraus_rank_bound {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (R : Superop B B') (hR : IsChannel R) :
    ∃ F : (B × B') → Matrix B' B ℂ, IsKrausFamily F ∧ ∀ rho, R rho = krausApply F rho := by
  classical
  obtain ⟨m, E, hE, hRE⟩ := hR
  have hpsd : (choiOf E).PosSemidef := choiOf_posSemidef E
  have hsame : choiOf (krausOfChoi (choiOf E)) = choiOf E := choiOf_krausOfChoi hpsd
  refine ⟨krausOfChoi (choiOf E), ?_, ?_⟩
  · have htp : ChoiTP (choiOf E) := choiTP_of_isKrausFamily E hE
    have htp2 : ChoiTP (choiOf (krausOfChoi (choiOf E))) := by rw [hsame]; exact htp
    ext b2 b1
    have h := htp2 b1 b2
    rw [← h]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      choiOf, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun c _ => by ring))
  · intro rho
    rw [hRE rho, krausApply_eq_choiApply, krausApply_eq_choiApply, hsame]

/-- A Kraus family with any finite index gives a channel. -/
theorem isChannel_of_krausFamily {K B B' : Type} [Fintype K] [Fintype B] [DecidableEq B]
    [Fintype B'] (E : K → Matrix B' B ℂ) (hE : IsKrausFamily E) : IsChannel (krausApply E) := by
  classical
  set sg : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm with hsg
  refine ⟨Fintype.card K, fun i => E (sg i), ?_, ?_⟩
  · show ∑ i, (E (sg i))ᴴ * E (sg i) = 1
    rw [Equiv.sum_comp sg (fun j => (E j)ᴴ * E j)]
    exact hE
  · intro rho
    show krausApply E rho = ∑ i, E (sg i) * rho * (E (sg i))ᴴ
    rw [Equiv.sum_comp sg (fun j => E j * rho * (E j)ᴴ)]
    rfl

/-- The Stinespring isometry built from a Kraus family, environment = the Kraus index. -/
def stineOfKraus {K B B' : Type} [Fintype K] [Fintype B] [Fintype B']
    (F : K → Matrix B' B ℂ) : Matrix (B' × K) B ℂ :=
  Matrix.of fun p b => F p.2 p.1 b

theorem stineOfKraus_isometry {K B B' : Type} [Fintype K] [Fintype B] [DecidableEq B]
    [Fintype B'] (F : K → Matrix B' B ℂ) (hF : IsKrausFamily F) :
    (stineOfKraus F)ᴴ * stineOfKraus F = 1 := by
  classical
  have h1 : (∑ c, (F c)ᴴ * F c) = 1 := hF
  ext b1 b2
  rw [← h1]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, stineOfKraus,
    Matrix.of_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem stinespringMap_stineOfKraus {K B B' : Type} [Fintype K] [Fintype B] [Fintype B']
    (F : K → Matrix B' B ℂ) (rho : Matrix B B ℂ) :
    stinespringMap (stineOfKraus F) rho = krausApply F rho := by
  classical
  ext y1 y2
  have hL : stinespringMap (stineOfKraus F) rho y1 y2
      = ∑ c, ∑ b2, ∑ b1, F c y1 b1 * rho b1 b2 * star (F c y2 b2) := by
    have h0 : stinespringMap (stineOfKraus F) rho y1 y2
        = ∑ c, (stineOfKraus F * rho * (stineOfKraus F)ᴴ) (y1, c) (y2, c) := rfl
    rw [h0]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, stineOfKraus,
      Matrix.of_apply, Finset.sum_mul]
  have hR : (krausApply F rho) y1 y2
      = ∑ c, ∑ b2, ∑ b1, F c y1 b1 * rho b1 b2 * star (F c y2 b2) := by
    simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, Finset.sum_mul]
  rw [hL, hR]

/-- **Every channel is a Stinespring map with the fixed environment `B × B'`.**  Combined with
`kraus_rank_bound`, this puts the whole channel set inside one finite-dimensional matrix ball. -/
theorem channel_stinespring_fixed_env {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B']
    [DecidableEq B'] (R : Superop B B') (hR : IsChannel R) :
    ∃ V : Matrix (B' × (B × B')) B ℂ, Vᴴ * V = 1 ∧ ∀ rho, R rho = stinespringMap V rho := by
  obtain ⟨F, hF, hRF⟩ := kraus_rank_bound R hR
  exact ⟨stineOfKraus F, stineOfKraus_isometry F hF, fun rho => by
    rw [hRF rho, stinespringMap_stineOfKraus]⟩

/-- The mixture of two Kraus families, on the disjoint union of their indices. -/
def mixKraus {K1 K2 B B' : Type} [Fintype K1] [Fintype K2] [Fintype B] [Fintype B']
    (F1 : K1 → Matrix B' B ℂ) (F2 : K2 → Matrix B' B ℂ) (t : ℝ) :
    (K1 ⊕ K2) → Matrix B' B ℂ :=
  Sum.elim (fun j => ((Real.sqrt t : ℝ) : ℂ) • F1 j)
    (fun j => ((Real.sqrt (1 - t) : ℝ) : ℂ) • F2 j)

theorem mixKraus_isKrausFamily {K1 K2 B B' : Type} [Fintype K1] [Fintype K2] [Fintype B]
    [DecidableEq B] [Fintype B'] (F1 : K1 → Matrix B' B ℂ) (F2 : K2 → Matrix B' B ℂ)
    (h1 : IsKrausFamily F1) (h2 : IsKrausFamily F2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsKrausFamily (mixKraus F1 F2 t) := by
  classical
  have hs1 : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]
  have hs2 : ((Real.sqrt (1 - t) : ℝ) : ℂ) * ((Real.sqrt (1 - t) : ℝ) : ℂ)
      = ((1 - t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  show ∑ j, (mixKraus F1 F2 t j)ᴴ * mixKraus F1 F2 t j = 1
  rw [Fintype.sum_sum_type]
  have e1 : (∑ j : K1, ((mixKraus F1 F2 t) (Sum.inl j))ᴴ * (mixKraus F1 F2 t) (Sum.inl j))
      = ((t : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
    have : ∀ j : K1, ((mixKraus F1 F2 t) (Sum.inl j))ᴴ * (mixKraus F1 F2 t) (Sum.inl j)
        = ((t : ℝ) : ℂ) • ((F1 j)ᴴ * F1 j) := by
      intro j
      simp only [mixKraus, Sum.elim_inl, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal]
      rw [hs1]
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.smul_sum, h1]
  have e2 : (∑ j : K2, ((mixKraus F1 F2 t) (Sum.inr j))ᴴ * (mixKraus F1 F2 t) (Sum.inr j))
      = ((1 - t : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
    have : ∀ j : K2, ((mixKraus F1 F2 t) (Sum.inr j))ᴴ * (mixKraus F1 F2 t) (Sum.inr j)
        = ((1 - t : ℝ) : ℂ) • ((F2 j)ᴴ * F2 j) := by
      intro j
      simp only [mixKraus, Sum.elim_inr, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal]
      rw [hs2]
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.smul_sum, h2]
  rw [e1, e2, ← add_smul]
  norm_num

theorem krausApply_mixKraus {K1 K2 B B' : Type} [Fintype K1] [Fintype K2] [Fintype B]
    [Fintype B'] (F1 : K1 → Matrix B' B ℂ) (F2 : K2 → Matrix B' B ℂ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (rho : Matrix B B ℂ) :
    krausApply (mixKraus F1 F2 t) rho
      = ((t : ℝ) : ℂ) • krausApply F1 rho + ((1 - t : ℝ) : ℂ) • krausApply F2 rho := by
  classical
  have hs1 : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]
  have hs2 : ((Real.sqrt (1 - t) : ℝ) : ℂ) * ((Real.sqrt (1 - t) : ℝ) : ℂ)
      = ((1 - t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  show (∑ j, mixKraus F1 F2 t j * rho * (mixKraus F1 F2 t j)ᴴ) = _
  rw [Fintype.sum_sum_type]
  have e1 : (∑ j : K1, (mixKraus F1 F2 t) (Sum.inl j) * rho
        * ((mixKraus F1 F2 t) (Sum.inl j))ᴴ)
      = ((t : ℝ) : ℂ) • krausApply F1 rho := by
    have : ∀ j : K1, (mixKraus F1 F2 t) (Sum.inl j) * rho * ((mixKraus F1 F2 t) (Sum.inl j))ᴴ
        = ((t : ℝ) : ℂ) • (F1 j * rho * (F1 j)ᴴ) := by
      intro j
      simp only [mixKraus, Sum.elim_inl, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal]
      rw [mul_comm (((Real.sqrt t : ℝ) : ℂ)) _, hs1]
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.smul_sum]
    rfl
  have e2 : (∑ j : K2, (mixKraus F1 F2 t) (Sum.inr j) * rho
        * ((mixKraus F1 F2 t) (Sum.inr j))ᴴ)
      = ((1 - t : ℝ) : ℂ) • krausApply F2 rho := by
    have : ∀ j : K2, (mixKraus F1 F2 t) (Sum.inr j) * rho * ((mixKraus F1 F2 t) (Sum.inr j))ᴴ
        = ((1 - t : ℝ) : ℂ) • (F2 j * rho * (F2 j)ᴴ) := by
      intro j
      simp only [mixKraus, Sum.elim_inr, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, RCLike.star_def, Complex.conj_ofReal]
      rw [mul_comm (((Real.sqrt (1 - t) : ℝ) : ℂ)) _, hs2]
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.smul_sum]
    rfl
  rw [e1, e2]

/-- **The set of channels is convex.** -/
theorem isChannel_mix {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (R1 R2 : Superop B B') (h1 : IsChannel R1) (h2 : IsChannel R2) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsChannel (fun rho => ((t : ℝ) : ℂ) • R1 rho + ((1 - t : ℝ) : ℂ) • R2 rho) := by
  classical
  obtain ⟨F1, hF1, hR1⟩ := kraus_rank_bound R1 h1
  obtain ⟨F2, hF2, hR2⟩ := kraus_rank_bound R2 h2
  have hch := isChannel_of_krausFamily (mixKraus F1 F2 t)
    (mixKraus_isKrausFamily F1 F2 hF1 hF2 ht0 ht1)
  obtain ⟨m, E, hE, hEq⟩ := hch
  refine ⟨m, E, hE, fun rho => ?_⟩
  show ((t : ℝ) : ℂ) • R1 rho + ((1 - t : ℝ) : ℂ) • R2 rho = krausApply E rho
  rw [← hEq rho, krausApply_mixKraus F1 F2 ht0 ht1, hR1 rho, hR2 rho]


/-- `idTensorSuperop` is affine in the superop. -/
theorem idTensorSuperop_mix {A X : Type} [Fintype A] [Fintype X]
    (N1 N2 : Superop A X) (t : ℝ) (Y : Matrix (A × A) (A × A) ℂ) :
    idTensorSuperop (R := A) (fun s => ((t : ℝ) : ℂ) • N1 s + ((1 - t : ℝ) : ℂ) • N2 s) Y
      = ((t : ℝ) : ℂ) • idTensorSuperop (R := A) N1 Y
          + ((1 - t : ℝ) : ℂ) • idTensorSuperop (R := A) N2 Y := by
  ext p q
  simp [idTensorSuperop]

/-- A channel applied to half of the canonical purification stays positive semidefinite. -/
theorem idTensor_purif_posSemidef {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    [DecidableEq X] (N : Superop A X) (hN : IsChannel N) (rho : Matrix A A ℂ) :
    (idTensorSuperop (R := A) N (purif rho)).PosSemidef := by
  classical
  obtain ⟨V, _hViso, hNV⟩ := channel_stinespring_fixed_env N hN
  have hNeq : N = stinespringMap V := funext hNV
  rw [hNeq, idTensor_stinespring_purif, UHL.partialTraceRight_vecMulVec]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- **Entanglement fidelity is jointly concave in the pair of channels.** -/
theorem entFid_mix {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (rho : Matrix A A ℂ) (N1 N2 M1 M2 : Superop A X)
    (hN1 : IsChannel N1) (hN2 : IsChannel N2) (hM1 : IsChannel M1) (hM2 : IsChannel M2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * entFid rho N1 M1 + (1 - t) * entFid rho N2 M2
      ≤ entFid rho (fun s => ((t : ℝ) : ℂ) • N1 s + ((1 - t : ℝ) : ℂ) • N2 s)
          (fun s => ((t : ℝ) : ℂ) • M1 s + ((1 - t : ℝ) : ℂ) • M2 s) := by
  classical
  have hgoal : entFid rho (fun s => ((t : ℝ) : ℂ) • N1 s + ((1 - t : ℝ) : ℂ) • N2 s)
      (fun s => ((t : ℝ) : ℂ) • M1 s + ((1 - t : ℝ) : ℂ) • M2 s)
      = QAlgorithms.rootFidelity
          (((t : ℝ) : ℂ) • idTensorSuperop (R := A) N1 (purif rho)
            + ((1 - t : ℝ) : ℂ) • idTensorSuperop (R := A) N2 (purif rho))
          (((t : ℝ) : ℂ) • idTensorSuperop (R := A) M1 (purif rho)
            + ((1 - t : ℝ) : ℂ) • idTensorSuperop (R := A) M2 (purif rho)) := by
    rw [entFid, idTensorSuperop_mix, idTensorSuperop_mix]
  rw [hgoal]
  exact rootFidelity_concave (idTensor_purif_posSemidef N1 hN1 rho)
    (idTensor_purif_posSemidef N2 hN2 rho) (idTensor_purif_posSemidef M1 hM1 rho)
    (idTensor_purif_posSemidef M2 hM2 rho) ht0 ht1


/-- Crude triangle bound: a finite sum of complex numbers each of norm `≤ c`. -/
theorem sum_norm_le_card {iota : Type} [Fintype iota] (f : iota → ℂ) {c : ℝ}
    (h : ∀ i, ‖f i‖ ≤ c) : ‖∑ i, f i‖ ≤ (Fintype.card iota : ℝ) * c := by
  classical
  calc ‖∑ i, f i‖ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : iota, c := Finset.sum_le_sum (fun i _ => h i)
    _ = (Fintype.card iota : ℝ) * c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Every entry of a contraction has modulus at most one. -/
theorem contraction_entry_le_one {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    {C : Matrix m n ℂ} (hC : Cᴴ * C ≤ 1) (p : m) (j : n) : ‖C p j‖ ≤ 1 := by
  classical
  have hps : ((1 : Matrix n n ℂ) - Cᴴ * C).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hC)
  have hd : (0 : ℂ) ≤ ((1 : Matrix n n ℂ) - Cᴴ * C) j j := hps.diag_nonneg
  have hdiag : (Cᴴ * C) j j = ((∑ q : m, ‖C q j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Matrix.conjTranspose_apply, Complex.ofReal_pow]
    simp [RCLike.conj_mul]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, hdiag, sub_nonneg] at hd
  have hd2 : (∑ q : m, ‖C q j‖ ^ 2) ≤ 1 := by exact_mod_cast hd
  have hle : ‖C p j‖ ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun q => ‖C q j‖ ^ 2)
      (fun q _ => by positivity) (Finset.mem_univ p)) hd2
  nlinarith [norm_nonneg (C p j)]

/-- A contraction has entrywise sup norm at most one. -/
theorem contraction_norm_le_one {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    {C : Matrix m n ℂ} (hC : Cᴴ * C ≤ 1) : ‖C‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr (fun i j => contraction_entry_le_one hC i j)

/-- A closed set of contractions is compact. -/
theorem isCompact_of_contractions {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Set (Matrix m n ℂ)) (hS : IsClosed S) (hsub : ∀ W ∈ S, Wᴴ * W ≤ 1) :
    IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded hS ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun W hW => ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using contraction_norm_le_one (hsub W hW)

/-- The set of isometries is closed. -/
theorem isClosed_isometrySet {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] :
    IsClosed {W : Matrix m n ℂ | Wᴴ * W = 1} := by
  have hcont : Continuous (fun W : Matrix m n ℂ => Wᴴ * W) := by
    refine continuous_matrix (fun i j => ?_)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ (fun q _ => by fun_prop)
  exact isClosed_eq hcont continuous_const

/-- **The set of isometries is compact.** -/
theorem isCompact_isometrySet {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] :
    IsCompact {W : Matrix m n ℂ | Wᴴ * W = 1} :=
  isCompact_of_contractions _ isClosed_isometrySet (fun _ hW => le_of_eq hW)


/-- Entrywise bound for the purification amplitudes. -/
theorem psiOf_norm_le {A Y K : Type} [Fintype A] [DecidableEq A] [Fintype Y] [Fintype K]
    (V : Matrix (Y × K) A ℂ) (rho : Matrix A A ℂ) (p : (A × Y) × K) :
    ‖psiOf V rho p‖ ≤ (Fintype.card A : ℝ) * (‖V‖ * ‖(CFC.sqrt rho : Matrix A A ℂ)‖) := by
  have h0 : psiOf V rho p
      = ∑ a, V (p.1.2, p.2) a * (CFC.sqrt rho : Matrix A A ℂ) a p.1.1 := rfl
  rw [h0]
  refine sum_norm_le_card _ (fun a => ?_)
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm _)
    (Matrix.norm_entry_le_entrywise_sup_norm _) (norm_nonneg _) (norm_nonneg _)

/-- Swapping the two output factors does not change the entrywise sup norm. -/
theorem swapIdx_norm_le {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]
    (V : Matrix (Y × K) X ℂ) : ‖swapIdx V‖ ≤ ‖V‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg V)).mpr (fun p x => ?_)
  have h0 : swapIdx V p x = V (p.2, p.1) x := rfl
  rw [h0]
  exact Matrix.norm_entry_le_entrywise_sup_norm V

/-- Entrywise bound for a composed Stinespring operator. -/
theorem vComp_norm_le {A B E B' K : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype B']
    [Fintype K] (VN : Matrix (B × E) A ℂ) (W : Matrix (B' × K) B ℂ) :
    ‖vComp VN W‖ ≤ (Fintype.card B : ℝ) * (‖W‖ * ‖VN‖) := by
  refine (Matrix.norm_le_iff (by positivity)).mpr (fun p a => ?_)
  have h0 : vComp VN W p a = ∑ b, W (p.1, p.2.2) b * VN (b, p.2.1) a := rfl
  rw [h0]
  refine sum_norm_le_card _ (fun b => ?_)
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm _)
    (Matrix.norm_entry_le_entrywise_sup_norm _) (norm_nonneg _) (norm_nonneg _)

/-- **Uniform Lipschitz bound.**  For a fixed state, the overlap `g_ρ(W, C)` is bounded by a
constant multiple of `‖W‖`, with one constant serving every contraction `C`.  This is what
replaces a trace-norm estimate: `Mathlib` has no norm structure on the trace norm. -/
theorem exists_gOp_trace_bound {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] [Fintype K] [DecidableEq K]
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) {rho : Matrix A A ℂ}
    (hrho : rho.PosSemidef) :
    ∃ kappa : ℝ, 0 ≤ kappa ∧ ∀ C : Matrix (E × K) E' ℂ, Cᴴ * C ≤ 1 →
      ∀ D : Matrix (B' × K) B ℂ, ‖(gOp VN VM D C * rho).trace‖ ≤ kappa * ‖D‖ := by
  classical
  set sq : ℝ := ‖(CFC.sqrt rho : Matrix A A ℂ)‖ with hsq
  set cQ : ℝ := (Fintype.card A : ℝ) * (‖VN‖ * sq) with hcQ
  set cP : ℝ := (Fintype.card A : ℝ) * (((Fintype.card E' : ℝ) * ‖VM‖) * sq) with hcP
  have hsq0 : 0 ≤ sq := norm_nonneg _
  have hcQ0 : 0 ≤ cQ := by rw [hcQ]; positivity
  have hcP0 : 0 ≤ cP := by rw [hcP]; positivity
  refine ⟨(Fintype.card (A × E) : ℝ) * ((Fintype.card (B' × K) : ℝ)
      * ((Fintype.card B : ℝ) * (cP * cQ))), by positivity, ?_⟩
  intro C hC D
  -- the `Q` amplitudes do not involve `C` at all
  have hQ : ∀ x : A × E, ∀ y : B, ‖psiOf (swapIdx VN) rho (x, y)‖ ≤ cQ := by
    intro x y
    refine le_trans (psiOf_norm_le (swapIdx VN) rho (x, y)) ?_
    rw [hcQ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (swapIdx_norm_le VN) hsq0) (by positivity)
  -- the `P` amplitudes involve `C` only through `‖C‖ ≤ 1`
  have hP : ∀ x : A × E, ∀ y' : B' × K, ‖psiOf (vComp (swapIdx VM) C) rho (x, y')‖ ≤ cP := by
    intro x y'
    refine le_trans (psiOf_norm_le (vComp (swapIdx VM) C) rho (x, y')) ?_
    rw [hcP]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hsq0) (by positivity)
    refine le_trans (vComp_norm_le (swapIdx VM) C) ?_
    have h1 : ‖C‖ * ‖swapIdx VM‖ ≤ 1 * ‖VM‖ :=
      mul_le_mul (contraction_norm_le_one hC) (swapIdx_norm_le VM) (norm_nonneg _) zero_le_one
    calc (Fintype.card E' : ℝ) * (‖C‖ * ‖swapIdx VM‖)
        ≤ (Fintype.card E' : ℝ) * (1 * ‖VM‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Fintype.card E' : ℝ) * ‖VM‖ := by rw [one_mul]
  -- each summand of the reflected trace formula
  have hterm : ∀ (x : A × E) (y' : B' × K) (y : B),
      ‖star (psiOf (vComp (swapIdx VM) C) rho (x, y')) * D y' y
        * psiOf (swapIdx VN) rho (x, y)‖ ≤ cP * ‖D‖ * cQ := by
    intro x y' y
    rw [norm_mul, norm_mul, norm_star]
    exact mul_le_mul (mul_le_mul (hP x y') (Matrix.norm_entry_le_entrywise_sup_norm _)
      (norm_nonneg _) hcP0) (hQ x y) (norm_nonneg _) (by positivity)
  have hmid : ∀ (x : A × E) (y' : B' × K),
      ‖∑ y : B, star (psiOf (vComp (swapIdx VM) C) rho (x, y')) * D y' y
        * psiOf (swapIdx VN) rho (x, y)‖ ≤ (Fintype.card B : ℝ) * (cP * ‖D‖ * cQ) :=
    fun x y' => sum_norm_le_card _ (hterm x y')
  have houter : ∀ x : A × E,
      ‖∑ y' : B' × K, ∑ y : B, star (psiOf (vComp (swapIdx VM) C) rho (x, y')) * D y' y
        * psiOf (swapIdx VN) rho (x, y)‖
      ≤ (Fintype.card (B' × K) : ℝ) * ((Fintype.card B : ℝ) * (cP * ‖D‖ * cQ)) :=
    fun x => sum_norm_le_card _ (hmid x)
  rw [gOp_trace_eq_refl VN VM D C hrho]
  refine le_trans (sum_norm_le_card _ houter) (le_of_eq ?_)
  ring


/-- `gMat` is linear in the recovery operator. -/
theorem gMat_sub {B E B' E' K : Type} [Fintype K] (W1 W2 : Matrix (B' × K) B ℂ)
    (C : Matrix (E × K) E' ℂ) : gMat (W1 - W2) C = gMat W1 C - gMat W2 C := by
  ext p q
  simp only [gMat, Matrix.of_apply, Matrix.sub_apply, mul_sub]
  rw [Finset.sum_sub_distrib]

/-- `gOp` is linear in the recovery operator. -/
theorem gOp_sub {A B E B' E' K : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype B']
    [Fintype E'] [Fintype K] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (W1 W2 : Matrix (B' × K) B ℂ) (C : Matrix (E × K) E' ℂ) :
    gOp VN VM (W1 - W2) C = gOp VN VM W1 C - gOp VN VM W2 C := by
  rw [gOp_eq, gOp_eq, gOp_eq, gMat_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- One-sided Lipschitz estimate for the Eq. 4 value. -/
theorem entFid_stinespring_le_add {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] [Fintype K] [DecidableEq K]
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) {rho : Matrix A A ℂ}
    (hrho : rho.PosSemidef) {k : ℝ}
    (hk : ∀ C : Matrix (E × K) E' ℂ, Cᴴ * C ≤ 1 →
      ∀ D : Matrix (B' × K) B ℂ, ‖(gOp VN VM D C * rho).trace‖ ≤ k * ‖D‖)
    (W1 W2 : Matrix (B' × K) B ℂ) :
    entFid rho (stinespringMap W1 ∘ stinespringMap VN) (stinespringMap VM)
      ≤ entFid rho (stinespringMap W2 ∘ stinespringMap VN) (stinespringMap VM)
        + k * ‖W1 - W2‖ := by
  classical
  obtain ⟨C, hC, hval⟩ := (eq_4_gen VN VM W1 rho hrho).1
  have hsplit : (gOp VN VM W1 C * rho).trace
      = (gOp VN VM W2 C * rho).trace + (gOp VN VM (W1 - W2) C * rho).trace := by
    have h1 : gOp VN VM W1 C = gOp VN VM W2 C + gOp VN VM (W1 - W2) C := by
      rw [gOp_sub]; abel
    rw [h1, Matrix.add_mul, Matrix.trace_add]
  have hmem : ‖(gOp VN VM W2 C * rho).trace‖
      ≤ entFid rho (stinespringMap W2 ∘ stinespringMap VN) (stinespringMap VM) :=
    (eq_4_gen VN VM W2 rho hrho).2 ⟨C, hC, rfl⟩
  calc entFid rho (stinespringMap W1 ∘ stinespringMap VN) (stinespringMap VM)
      = ‖(gOp VN VM W1 C * rho).trace‖ := hval
    _ ≤ ‖(gOp VN VM W2 C * rho).trace‖ + ‖(gOp VN VM (W1 - W2) C * rho).trace‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ entFid rho (stinespringMap W2 ∘ stinespringMap VN) (stinespringMap VM)
          + k * ‖W1 - W2‖ := add_le_add hmem (hk C hC (W1 - W2))

/-- **The Eq. 4 value is Lipschitz in the recovery operator.**  Continuity on the compact
isometry ball is what the minimax theorem needs. -/
theorem exists_lipschitz_entFid {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] [Fintype K] [DecidableEq K]
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) {rho : Matrix A A ℂ}
    (hrho : rho.PosSemidef) :
    ∃ kappa : NNReal, LipschitzWith kappa
      (fun W : Matrix (B' × K) B ℂ =>
        entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)) := by
  classical
  obtain ⟨k, hk0, hk⟩ := exists_gOp_trace_bound (K := K) VN VM hrho
  refine ⟨Real.toNNReal k, LipschitzWith.of_dist_le_mul (fun W1 W2 => ?_)⟩
  have h12 := entFid_stinespring_le_add VN VM hrho hk W1 W2
  have h21 := entFid_stinespring_le_add VN VM hrho hk W2 W1
  have hnorm : ‖W2 - W1‖ = ‖W1 - W2‖ := norm_sub_rev W2 W1
  rw [hnorm] at h21
  have hd : dist W1 W2 = ‖W1 - W2‖ := dist_eq_norm W1 W2
  rw [Real.dist_eq, hd]
  rw [Real.coe_toNNReal k hk0]
  refine abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The Eq. 4 value is continuous in the recovery operator. -/
theorem continuous_entFid_stinespring {A B E B' E' K : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B']
    [Fintype E'] [DecidableEq E'] [Fintype K] [DecidableEq K]
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) {rho : Matrix A A ℂ}
    (hrho : rho.PosSemidef) :
    Continuous (fun W : Matrix (B' × K) B ℂ =>
      entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)) := by
  obtain ⟨kappa, hlip⟩ := exists_lipschitz_entFid (K := K) VN VM hrho
  exact hlip.continuous


/-- Kraus operators of a composition. -/
def krausComp {K1 K2 A B B' : Type} [Fintype B] (F : K1 → Matrix B' B ℂ)
    (G : K2 → Matrix B A ℂ) :
    (K1 × K2) → Matrix B' A ℂ := fun p => F p.1 * G p.2

theorem krausComp_isKrausFamily {K1 K2 A B B' : Type} [Fintype K1] [Fintype K2] [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] (F : K1 → Matrix B' B ℂ)
    (G : K2 → Matrix B A ℂ) (hF : IsKrausFamily F) (hG : IsKrausFamily G) :
    IsKrausFamily (krausComp F G) := by
  classical
  show ∑ p : K1 × K2, (F p.1 * G p.2)ᴴ * (F p.1 * G p.2) = 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hstep : ∀ j : K2, (∑ i : K1, (F i * G j)ᴴ * (F i * G j)) = (G j)ᴴ * G j := by
    intro j
    have hin : ∀ i : K1, (F i * G j)ᴴ * (F i * G j) = (G j)ᴴ * ((F i)ᴴ * F i) * G j := by
      intro i
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => hin i)]
    calc (∑ i : K1, (G j)ᴴ * ((F i)ᴴ * F i) * G j)
        = (G j)ᴴ * (∑ i : K1, (F i)ᴴ * F i) * G j := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = (G j)ᴴ * G j := by rw [hF, Matrix.mul_one]
  rw [Finset.sum_congr rfl (fun j _ => hstep j)]
  exact hG

theorem krausApply_comp {K1 K2 A B B' : Type} [Fintype K1] [Fintype K2] [Fintype A] [Fintype B]
    (F : K1 → Matrix B' B ℂ) (G : K2 → Matrix B A ℂ) (rho : Matrix A A ℂ) :
    krausApply F (krausApply G rho) = krausApply (krausComp F G) rho := by
  classical
  show (∑ i : K1, F i * (∑ j : K2, G j * rho * (G j)ᴴ) * (F i)ᴴ)
      = ∑ p : K1 × K2, (F p.1 * G p.2) * rho * (F p.1 * G p.2)ᴴ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Channels compose.** -/
theorem isChannel_comp {A B B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] (R : Superop B B') (N : Superop A B)
    (hR : IsChannel R) (hN : IsChannel N) : IsChannel (R ∘ N) := by
  classical
  obtain ⟨m, F, hF, hRF⟩ := hR
  obtain ⟨n, G, hG, hNG⟩ := hN
  have h : (R ∘ N) = krausApply (krausComp F G) := by
    funext rho
    show R (N rho) = krausApply (krausComp F G) rho
    rw [hNG rho, hRF (krausApply G rho), krausApply_comp]
  rw [h]
  exact isChannel_of_krausFamily _ (krausComp_isKrausFamily F G hF hG)

/-- **The concave-like hypothesis on the isometry ball.**  Given two isometries, the mixture of
the channels they induce is realised by a third isometry *with the same environment*, and that
third isometry dominates the mixture of the Eq. 4 values.  The fixed environment comes from the
Kraus rank bound; joint concavity of root fidelity supplies the inequality. -/
theorem exists_isom_mix {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1)
    {W1 W2 : Matrix (B' × (B × B')) B ℂ} (h1 : W1ᴴ * W1 = 1) (h2 : W2ᴴ * W2 = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ W3 : Matrix (B' × (B × B')) B ℂ, W3ᴴ * W3 = 1 ∧
      ∀ rho : Matrix A A ℂ,
        t * entFid rho (stinespringMap W1 ∘ stinespringMap VN) (stinespringMap VM)
          + (1 - t) * entFid rho (stinespringMap W2 ∘ stinespringMap VN) (stinespringMap VM)
          ≤ entFid rho (stinespringMap W3 ∘ stinespringMap VN) (stinespringMap VM) := by
  classical
  set N : Superop A B := stinespringMap VN with hN
  set M : Superop A B' := stinespringMap VM with hM
  have hNch : IsChannel N := isChannel_stinespring VN hVN
  have hMch : IsChannel M := isChannel_stinespring VM hVM
  have hR1 : IsChannel (stinespringMap W1 : Superop B B') := isChannel_stinespring W1 h1
  have hR2 : IsChannel (stinespringMap W2 : Superop B B') := isChannel_stinespring W2 h2
  have hR3 : IsChannel (fun rho : Matrix B B ℂ =>
      ((t : ℝ) : ℂ) • stinespringMap W1 rho + ((1 - t : ℝ) : ℂ) • stinespringMap W2 rho) :=
    isChannel_mix _ _ hR1 hR2 ht0 ht1
  obtain ⟨W3, hW3iso, hW3⟩ := channel_stinespring_fixed_env _ hR3
  refine ⟨W3, hW3iso, fun rho => ?_⟩
  have hmix := entFid_mix rho (stinespringMap W1 ∘ N) (stinespringMap W2 ∘ N) M M
    (isChannel_comp _ _ hR1 hNch) (isChannel_comp _ _ hR2 hNch) hMch hMch ht0 ht1
  have hfN : (fun s => ((t : ℝ) : ℂ) • (stinespringMap W1 ∘ N) s
      + ((1 - t : ℝ) : ℂ) • (stinespringMap W2 ∘ N) s)
      = (stinespringMap W3 ∘ N) := by
    funext s
    exact hW3 (N s)
  have hfM : (fun s => ((t : ℝ) : ℂ) • M s + ((1 - t : ℝ) : ℂ) • M s) = M := by
    funext s
    rw [← add_smul, ← Complex.ofReal_add]
    norm_num
  rw [hfN, hfM] at hmix
  exact hmix


/-- A nonnegative real multiple of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_smul_nonneg {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : ((((t : ℝ)) : ℂ) • A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · show ((((t : ℝ)) : ℂ) • A)ᴴ = (((t : ℝ)) : ℂ) • A
    rw [Matrix.conjTranspose_smul, hA.1]
    simp
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine mul_nonneg ?_ (hA.dotProduct_mulVec_nonneg x)
    simpa using ht

/-- **The density matrices form a convex set.** -/
theorem isDensityMatrix_mix {A : Type} [Fintype A] [DecidableEq A] {rho1 rho2 : Matrix A A ℂ}
    (h1 : PeresTerno.IsDensityMatrix rho1) (h2 : PeresTerno.IsDensityMatrix rho2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    PeresTerno.IsDensityMatrix (((t : ℝ) : ℂ) • rho1 + ((1 - t : ℝ) : ℂ) • rho2) := by
  have ht1' : (0 : ℝ) ≤ 1 - t := by linarith
  refine ⟨Matrix.PosSemidef.add (posSemidef_smul_nonneg h1.1 ht0)
      (posSemidef_smul_nonneg h2.1 ht1'), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h1.2, h2.2, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]
  norm_num

/-- **The Eq. 4 value is convex in the state.**  It is a maximum of moduli of linear
functionals of `ρ`. -/
theorem entFid_convex_rho {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] [Fintype K] [DecidableEq K]
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) (W : Matrix (B' × K) B ℂ)
    {rho1 rho2 : Matrix A A ℂ} (h1 : rho1.PosSemidef) (h2 : rho2.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    entFid (((t : ℝ) : ℂ) • rho1 + ((1 - t : ℝ) : ℂ) • rho2)
        (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)
      ≤ t * entFid rho1 (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)
        + (1 - t) * entFid rho2 (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM) := by
  classical
  have ht1' : (0 : ℝ) ≤ 1 - t := by linarith
  have hmixpsd : ((((t : ℝ) : ℂ) • rho1 + ((1 - t : ℝ) : ℂ) • rho2)).PosSemidef :=
    Matrix.PosSemidef.add (posSemidef_smul_nonneg h1 ht0) (posSemidef_smul_nonneg h2 ht1')
  obtain ⟨C, hC, hval⟩ := (eq_4_gen VN VM W _ hmixpsd).1
  have hsplit : (gOp VN VM W C * (((t : ℝ) : ℂ) • rho1 + ((1 - t : ℝ) : ℂ) • rho2)).trace
      = ((t : ℝ) : ℂ) * (gOp VN VM W C * rho1).trace
        + ((1 - t : ℝ) : ℂ) * (gOp VN VM W C * rho2).trace := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  rw [hval, hsplit]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg ht1']
  exact add_le_add (mul_le_mul_of_nonneg_left ((eq_4_gen VN VM W rho1 h1).2 ⟨C, hC, rfl⟩) ht0)
    (mul_le_mul_of_nonneg_left ((eq_4_gen VN VM W rho2 h2).2 ⟨C, hC, rfl⟩) ht1')


/-- An explicit isometry `B → B' ⊗ (B × B')`: `|b⟩ ↦ |b₀⟩ ⊗ |(b, b₀)⟩`.  It witnesses that the
ball of isometries with the rank-bound environment is nonempty. -/
def isomWitness {B B' : Type} [DecidableEq B] [DecidableEq B'] (b0 : B') :
    Matrix (B' × (B × B')) B ℂ :=
  Matrix.of fun p b => if p.1 = b0 ∧ p.2.1 = b ∧ p.2.2 = b0 then (1 : ℂ) else 0

theorem isomWitness_isometry {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B']
    [DecidableEq B'] (b0 : B') :
    (isomWitness (B := B) b0)ᴴ * isomWitness (B := B) b0 = 1 := by
  classical
  ext x x'
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (b0, (x, b0))]
  · simp [isomWitness, Matrix.conjTranspose_apply, eq_comm]
  · rintro ⟨py, pc, pd⟩ _ hp
    have hw : isomWitness (B := B) b0 (py, pc, pd) x = 0 := by
      show (if py = b0 ∧ pc = x ∧ pd = b0 then (1 : ℂ) else 0) = 0
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      exact hp (by subst h1; subst h2; subst h3; rfl)
    simp [Matrix.conjTranspose_apply, hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The unit-ball relaxation, with an arbitrary environment.**  (`unit_ball_main` is the
`Fin r` case; the proof is unchanged.) -/
theorem unit_ball_gen {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] [Fintype K] [DecidableEq K] (VN : Matrix (B × E) A ℂ)
    (VM : Matrix (B' × E') A ℂ) (hVM : VMᴴ * VM = 1) (W : Matrix (B' × K) B ℂ)
    (hW : Wᴴ * W ≤ 1) :
    ∃ R : Superop B B', IsChannel R ∧
      ∀ rho : Matrix A A ℂ, rho.PosSemidef →
        ∀ C : Matrix (E × K) E' ℂ, Cᴴ * C ≤ 1 →
          ‖(gOp VN VM W C * rho).trace‖
            ≤ entFid rho (R ∘ stinespringMap VN) (stinespringMap VM) := by
  classical
  obtain ⟨p0⟩ : Nonempty (B' × E') := nonempty_of_isometry VM hVM
  refine ⟨stinespringMap (dilate W p0.1),
    isChannel_stinespring _ (dilate_isometry hW p0.1), ?_⟩
  intro rho hrho C hC
  exact (eq_4_gen VN VM (dilate W p0.1) rho hrho).2
    ⟨padEnv (B := B) C, padEnv_contraction hC, by rw [gOp_dilate]⟩

/-- Mirror of `gMat_dilate`: dilating `C` and padding `W` leaves `gMat` unchanged. -/
theorem gMat_dilate_refl {B E B' E' K : Type} [Fintype B'] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] [Fintype K] (W : Matrix (B' × K) B ℂ)
    (C : Matrix (E × K) E' ℂ) (e0 : E) :
    gMat (padEnv (B := E') W) (dilate C e0) = gMat W C := by
  classical
  ext p q
  have h0 : gMat (padEnv (B := E') W) (dilate C e0) p q
      = ∑ s : K ⊕ E', star (dilate C e0 (q.2, s) p.2)
          * padEnv (B := E') W (p.1, s) q.1 := rfl
  have h1 : gMat W C p q = ∑ k : K, star (C (q.2, k) p.2) * W (p.1, k) q.1 := rfl
  rw [h0, h1, Fintype.sum_sum_type]
  have hz : (∑ e2 : E', star (dilate C e0 (q.2, Sum.inr e2) p.2)
      * padEnv (B := E') W (p.1, Sum.inr e2) q.1) = 0 := by
    refine Finset.sum_eq_zero (fun e2 _ => ?_)
    show _ * (0 : ℂ) = 0
    rw [mul_zero]
  rw [hz, add_zero]
  exact Finset.sum_congr rfl (fun k _ => rfl)

theorem gOp_dilate_refl {A B E B' E' K : Type} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    [Fintype B'] [Fintype E'] [DecidableEq E'] [Fintype K] (VN : Matrix (B × E) A ℂ)
    (VM : Matrix (B' × E') A ℂ) (W : Matrix (B' × K) B ℂ) (C : Matrix (E × K) E' ℂ) (e0 : E) :
    gOp VN VM (padEnv (B := E') W) (dilate C e0) = gOp VN VM W C := by
  rw [gOp_eq, gOp_eq, gMat_dilate_refl]

/-- **The reflected unit-ball relaxation.**  For a contraction `C` there is a genuine channel
`R' : E' → E` whose entanglement fidelity dominates every overlap `|g_ρ(W, C)|`.  This is the
mirror of `unit_ball_gen` and is what makes the two sides of Theorem 1 comparable. -/
theorem unit_ball_reflected {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B']
    [Fintype E'] [DecidableEq E'] [Fintype K] [DecidableEq K] (VN : Matrix (B × E) A ℂ)
    (hVN : VNᴴ * VN = 1) (VM : Matrix (B' × E') A ℂ) (C : Matrix (E × K) E' ℂ)
    (hC : Cᴴ * C ≤ 1) :
    ∃ R' : Superop E' E, IsChannel R' ∧
      ∀ rho : Matrix A A ℂ, rho.PosSemidef →
        ∀ W : Matrix (B' × K) B ℂ, Wᴴ * W ≤ 1 →
          ‖(gOp VN VM W C * rho).trace‖
            ≤ entFid rho (stinespringComp VN) (R' ∘ stinespringComp VM) := by
  classical
  obtain ⟨p0⟩ : Nonempty (B × E) := nonempty_of_isometry VN hVN
  refine ⟨stinespringMap (dilate C p0.2),
    isChannel_stinespring _ (dilate_isometry hC p0.2), ?_⟩
  intro rho hrho W hW
  exact (eq_4_reflected_gen VN VM (dilate C p0.2) rho hrho).2
    ⟨padEnv (B := E') W, padEnv_contraction hW, by rw [gOp_dilate_refl]⟩


/-- **Entanglement fidelity is symmetric** in its two Stinespring channels. -/
theorem entFid_symm_stinespring {A Y K1 K2 : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [Fintype K1] [DecidableEq K1] [Fintype K2] [DecidableEq K2]
    (V1 : Matrix (Y × K1) A ℂ) (V2 : Matrix (Y × K2) A ℂ) (rho : Matrix A A ℂ) :
    entFid rho (stinespringMap V1) (stinespringMap V2)
      = entFid rho (stinespringMap V2) (stinespringMap V1) := by
  simp only [entFid]
  rw [idTensor_stinespring_purif, idTensor_stinespring_purif,
    UHL.partialTraceRight_vecMulVec, UHL.partialTraceRight_vecMulVec]
  exact rootFidelity_symm _ _

/-- The reflected Eq. 4 value, rewritten in the same shape as the direct one: the recovery `C`
sits on the *first* channel, acting after the complementary map of `VM`. -/
theorem entFid_refl_eq {A B E B' E' K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] [Fintype K] [DecidableEq K] (VN : Matrix (B × E) A ℂ)
    (VM : Matrix (B' × E') A ℂ) (C : Matrix (E × K) E' ℂ) (rho : Matrix A A ℂ) :
    entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)
      = entFid rho (stinespringMap C ∘ stinespringMap (swapIdx VM))
          (stinespringMap (swapIdx VN)) := by
  rw [stinespringComp_eq, stinespringComp_eq]
  have hcomp : (stinespringMap C ∘ stinespringMap (swapIdx VM))
      = stinespringMap (vComp (swapIdx VM) C) := by
    funext x
    exact stinespring_comp (swapIdx VM) C x
  rw [hcomp]
  exact entFid_symm_stinespring _ _ rho

/-- The best Eq. 4 value over all isometric recoveries with the rank-bound environment. -/
noncomputable def topVal {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (rho : Matrix A A ℂ) : ℝ :=
  sSup ((fun W : Matrix (B' × (B × B')) B ℂ =>
    entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)) ''
      {W : Matrix (B' × (B × B')) B ℂ | Wᴴ * W = 1})

/-- **The direct optimum is attained.** -/
theorem isGreatest_topVal {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Nonempty B']
    [Fintype E'] [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    {rho : Matrix A A ℂ} (hrho : rho.PosSemidef) :
    IsGreatest ((fun W : Matrix (B' × (B × B')) B ℂ =>
      entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)) ''
        {W : Matrix (B' × (B × B')) B ℂ | Wᴴ * W = 1}) (topVal VN VM rho) := by
  classical
  obtain ⟨b0⟩ := ‹Nonempty B'›
  have hXne : ({W : Matrix (B' × (B × B')) B ℂ | Wᴴ * W = 1}).Nonempty :=
    ⟨isomWitness b0, isomWitness_isometry b0⟩
  obtain ⟨Wstar, hWstar, hmax⟩ := (isCompact_isometrySet (m := B' × (B × B')) (n := B)).exists_isMaxOn
    hXne (continuous_entFid_stinespring (K := B × B') VN VM hrho).continuousOn
  have hg : IsGreatest ((fun W : Matrix (B' × (B × B')) B ℂ =>
      entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)) ''
        {W : Matrix (B' × (B × B')) B ℂ | Wᴴ * W = 1})
      (entFid rho (stinespringMap Wstar ∘ stinespringMap VN) (stinespringMap VM)) := by
    refine ⟨⟨Wstar, hWstar, rfl⟩, ?_⟩
    rintro y ⟨W, hW, rfl⟩
    exact hmax hW
  have heq : topVal VN VM rho
      = entFid rho (stinespringMap Wstar ∘ stinespringMap VN) (stinespringMap VM) :=
    hg.csSup_eq
  rw [heq]
  exact hg

/-- The best reflected Eq. 4 value over all isometric recoveries `E' → E`. -/
noncomputable def topValRefl {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (rho : Matrix A A ℂ) : ℝ :=
  sSup ((fun C : Matrix (E × (E' × E)) E' ℂ =>
    entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)) ''
      {C : Matrix (E × (E' × E)) E' ℂ | Cᴴ * C = 1})

/-- **The reflected optimum is attained.** -/
theorem isGreatest_topValRefl {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Nonempty E] [Fintype B'] [DecidableEq B']
    [Fintype E'] [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    {rho : Matrix A A ℂ} (hrho : rho.PosSemidef) :
    IsGreatest ((fun C : Matrix (E × (E' × E)) E' ℂ =>
      entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)) ''
        {C : Matrix (E × (E' × E)) E' ℂ | Cᴴ * C = 1}) (topValRefl VN VM rho) := by
  classical
  obtain ⟨e0⟩ := ‹Nonempty E›
  have hXne : ({C : Matrix (E × (E' × E)) E' ℂ | Cᴴ * C = 1}).Nonempty :=
    ⟨isomWitness (B := E') e0, isomWitness_isometry (B := E') e0⟩
  have hcont : Continuous (fun C : Matrix (E × (E' × E)) E' ℂ =>
      entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)) := by
    have hfun : (fun C : Matrix (E × (E' × E)) E' ℂ =>
        entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM))
        = (fun C : Matrix (E × (E' × E)) E' ℂ =>
          entFid rho (stinespringMap C ∘ stinespringMap (swapIdx VM))
            (stinespringMap (swapIdx VN))) := by
      funext C
      exact entFid_refl_eq VN VM C rho
    rw [hfun]
    exact continuous_entFid_stinespring (K := E' × E) (swapIdx VM) (swapIdx VN) hrho
  obtain ⟨Cstar, hCstar, hmax⟩ :=
    (isCompact_isometrySet (m := E × (E' × E)) (n := E')).exists_isMaxOn hXne hcont.continuousOn
  have hg : IsGreatest ((fun C : Matrix (E × (E' × E)) E' ℂ =>
      entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)) ''
        {C : Matrix (E × (E' × E)) E' ℂ | Cᴴ * C = 1})
      (entFid rho (stinespringComp VN) (stinespringMap Cstar ∘ stinespringComp VM)) := by
    refine ⟨⟨Cstar, hCstar, rfl⟩, ?_⟩
    rintro y ⟨C, hC, rfl⟩
    exact hmax hC
  have heq : topValRefl VN VM rho
      = entFid rho (stinespringComp VN) (stinespringMap Cstar ∘ stinespringComp VM) :=
    hg.csSup_eq
  rw [heq]
  exact hg


/-- **Pointwise duality.**  For every state, the best correctable fidelity achievable by a
recovery on `B → B'` equals the best achievable by a recovery on `E' → E`.  Each direction runs
Eq. 4 one way, then the unit-ball relaxation back the other way, then the Kraus rank bound to
land in the fixed environment. -/
theorem topVal_eq_topValRefl {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B']
    [Fintype E'] [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1) {rho : Matrix A A ℂ} (hrho : rho.PosSemidef) :
    topVal VN VM rho = topValRefl VN VM rho := by
  classical
  obtain ⟨pM⟩ : Nonempty (B' × E') := nonempty_of_isometry VM hVM
  obtain ⟨pN⟩ : Nonempty (B × E) := nonempty_of_isometry VN hVN
  haveI : Nonempty B' := ⟨pM.1⟩
  haveI : Nonempty E := ⟨pN.2⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW, hWval⟩ := (isGreatest_topVal VN VM hrho).1
    obtain ⟨C0, hC0, hC0val⟩ := (eq_4_gen (K := B × B') VN VM W rho hrho).1
    obtain ⟨R', hR'ch, hR'⟩ := unit_ball_reflected VN hVN VM C0 hC0
    obtain ⟨C3, hC3iso, hC3⟩ := channel_stinespring_fixed_env R' hR'ch
    have hfun : (R' ∘ stinespringComp VM) = (stinespringMap C3 ∘ stinespringComp VM) := by
      funext sigma
      exact hC3 (stinespringComp VM sigma)
    calc topVal VN VM rho
        = entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM) := hWval.symm
      _ = ‖(gOp VN VM W C0 * rho).trace‖ := hC0val
      _ ≤ entFid rho (stinespringComp VN) (R' ∘ stinespringComp VM) :=
          hR' rho hrho W (le_of_eq hW)
      _ = entFid rho (stinespringComp VN) (stinespringMap C3 ∘ stinespringComp VM) := by
          rw [hfun]
      _ ≤ topValRefl VN VM rho := (isGreatest_topValRefl VN VM hrho).2 ⟨C3, hC3iso, rfl⟩
  · obtain ⟨C, hC, hCval⟩ := (isGreatest_topValRefl VN VM hrho).1
    obtain ⟨W0, hW0, hW0val⟩ := (eq_4_reflected_gen (K := E' × E) VN VM C rho hrho).1
    obtain ⟨R, hRch, hR⟩ := unit_ball_gen VN VM hVM W0 hW0
    obtain ⟨W3, hW3iso, hW3⟩ := channel_stinespring_fixed_env R hRch
    have hfun : (R ∘ stinespringMap VN) = (stinespringMap W3 ∘ stinespringMap VN) := by
      funext sigma
      exact hW3 (stinespringMap VN sigma)
    calc topValRefl VN VM rho
        = entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM) := hCval.symm
      _ = ‖(gOp VN VM W0 C * rho).trace‖ := hW0val
      _ ≤ entFid rho (R ∘ stinespringMap VN) (stinespringMap VM) := hR rho hrho C (le_of_eq hC)
      _ = entFid rho (stinespringMap W3 ∘ stinespringMap VN) (stinespringMap VM) := by rw [hfun]
      _ ≤ topVal VN VM rho := (isGreatest_topVal VN VM hrho).2 ⟨W3, hW3iso, rfl⟩


/-- Entanglement fidelity between two channels is nonnegative. -/
theorem entFid_nonneg {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (rho : Matrix A A ℂ) (N M : Superop A X) (hN : IsChannel N) (hM : IsChannel M) :
    0 ≤ entFid rho N M :=
  rootFidelity_nonneg (idTensor_purif_posSemidef N hN rho) (idTensor_purif_posSemidef M hM rho)

/-- The maximally mixed state witnesses that the set of states is nonempty. -/
theorem exists_isDensityMatrix {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] :
    ∃ rho : Matrix A A ℂ, PeresTerno.IsDensityMatrix rho := by
  classical
  have hcard : ((Fintype.card A : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨((((Fintype.card A : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • 1, ?_, ?_⟩
  · exact posSemidef_smul_nonneg Matrix.PosSemidef.one (by positivity)
  · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hcard, Complex.ofReal_one]

/-- Real scalars act on complex matrices through the complex scalars. -/
theorem real_smul_matrix {A : Type} (r : ℝ) (M : Matrix A A ℂ) : r • M = ((r : ℂ)) • M := by
  ext i j
  simp [Complex.real_smul]

/-- **The states form a convex set.** -/
theorem convex_isDensityMatrix {A : Type} [Fintype A] [DecidableEq A] :
    Convex ℝ {rho : Matrix A A ℂ | PeresTerno.IsDensityMatrix rho} := by
  intro x hx y hy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  rw [real_smul_matrix, real_smul_matrix]
  exact isDensityMatrix_mix hx hy ha (by linarith)

/-- Swapping the two output factors preserves isometries. -/
theorem swapIdx_conjT_mul {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]
    (V : Matrix (Y × K) X ℂ) : (swapIdx V)ᴴ * swapIdx V = Vᴴ * V := by
  classical
  ext x x'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun k _ => rfl))

/-- The nonnegativity needed to bound the infimum over states from below. -/
theorem topVal_nonneg {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Nonempty B']
    [Fintype E'] [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1) {rho : Matrix A A ℂ} (hrho : rho.PosSemidef) :
    0 ≤ topVal VN VM rho := by
  obtain ⟨W, hW, hWval⟩ := (isGreatest_topVal VN VM hrho).1
  rw [← hWval]
  exact entFid_nonneg rho _ _
    (isChannel_comp _ _ (isChannel_stinespring W hW) (isChannel_stinespring VN hVN))
    (isChannel_stinespring VM hVM)

/-- **The common optimal value**: the worst-case best-recovery fidelity. -/
noncomputable def dualVal {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) : ℝ :=
  ⨅ rho : {rho : Matrix A A ℂ // PeresTerno.IsDensityMatrix rho}, topVal VN VM rho.1

/-- **The direct side of Theorem 1.**  The supremum over recovery channels of the worst-case
entanglement fidelity is attained, and equals `dualVal`. -/
theorem isGreatest_direct {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B']
    [Fintype E'] [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1) :
    IsGreatest {x : ℝ | ∃ R : Superop B B', IsChannel R ∧
      x = worstFid (R ∘ stinespringMap VN) (stinespringMap VM)} (dualVal VN VM) := by
  classical
  obtain ⟨pM⟩ : Nonempty (B' × E') := nonempty_of_isometry VM hVM
  haveI : Nonempty B' := ⟨pM.1⟩
  obtain ⟨rho0, hrho0⟩ := exists_isDensityMatrix (A := A)
  haveI : Nonempty {rho : Matrix A A ℂ // PeresTerno.IsDensityMatrix rho} := ⟨⟨rho0, hrho0⟩⟩
  set X : Set (Matrix (B' × (B × B')) B ℂ) := {W | Wᴴ * W = 1} with hX
  set Yd : Set (Matrix A A ℂ) := {rho | PeresTerno.IsDensityMatrix rho} with hYd
  set F : Matrix (B' × (B × B')) B ℂ → Matrix A A ℂ → ℝ := fun W rho =>
    entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM) with hF
  -- the upper bound: every channel is beaten by `dualVal`
  have hupper : ∀ R : Superop B B', IsChannel R →
      worstFid (R ∘ stinespringMap VN) (stinespringMap VM) ≤ dualVal VN VM := by
    intro R hR
    obtain ⟨W, hWiso, hWeq⟩ := channel_stinespring_fixed_env R hR
    have hfun : (R ∘ stinespringMap VN) = (stinespringMap W ∘ stinespringMap VN) := by
      funext sigma
      exact hWeq (stinespringMap VN sigma)
    show (⨅ rho : {rho : Matrix A A ℂ // PeresTerno.IsDensityMatrix rho},
      entFid rho.1 (R ∘ stinespringMap VN) (stinespringMap VM)) ≤ dualVal VN VM
    rw [hfun]
    refine ciInf_mono ⟨0, ?_⟩ (fun rho => ?_)
    · rintro z ⟨rho, rfl⟩
      exact entFid_nonneg rho.1 _ _
        (isChannel_comp _ _ (isChannel_stinespring W hWiso) (isChannel_stinespring VN hVN))
        (isChannel_stinespring VM hVM)
    · exact (isGreatest_topVal VN VM rho.2.1).2 ⟨W, hWiso, rfl⟩
  -- the minimax step: one isometry works for every state at once
  have hbdd : BddBelow (Set.range fun rho : {rho : Matrix A A ℂ //
      PeresTerno.IsDensityMatrix rho} => topVal VN VM rho.1) := by
    refine ⟨0, ?_⟩
    rintro z ⟨rho, rfl⟩
    exact topVal_nonneg VN VM hVN hVM rho.2.1
  have hc : ∀ rho ∈ Yd, ∃ W ∈ X, dualVal VN VM ≤ F W rho := by
    intro rho hrho
    obtain ⟨W, hW, hWval⟩ := (isGreatest_topVal VN VM hrho.1).1
    refine ⟨W, hW, ?_⟩
    have hWval' : entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)
        = topVal VN VM rho := hWval
    show dualVal VN VM
      ≤ entFid rho (stinespringMap W ∘ stinespringMap VN) (stinespringMap VM)
    rw [hWval']
    exact ciInf_le hbdd ⟨rho, hrho⟩
  obtain ⟨Wstar, hWstar, hWstarall⟩ := MiniMax.minimax_exists
    (isCompact_isometrySet (m := B' × (B × B')) (n := B))
    ⟨isomWitness pM.1, isomWitness_isometry pM.1⟩ convex_isDensityMatrix F
    (fun W1 h1 W2 h2 t ht => by
      obtain ⟨W3, h3, hdom⟩ := exists_isom_mix VN VM hVN hVM h1 h2 ht.1 ht.2
      exact ⟨W3, h3, fun rho _ => hdom rho⟩)
    (fun W _ => ⟨convex_isDensityMatrix, by
      intro r1 h1 r2 h2 a b ha hb hab
      have hb' : b = 1 - a := by linarith
      subst hb'
      rw [real_smul_matrix, real_smul_matrix]
      simpa [smul_eq_mul] using entFid_convex_rho VN VM W h1.1 h2.1 ha (by linarith)⟩)
    (fun rho hrho => (continuous_entFid_stinespring (K := B × B') VN VM hrho.1).continuousOn)
    (dualVal VN VM) hc
  refine ⟨⟨stinespringMap Wstar, isChannel_stinespring Wstar hWstar, ?_⟩, ?_⟩
  · refine le_antisymm ?_ (hupper _ (isChannel_stinespring Wstar hWstar))
    show dualVal VN VM ≤ ⨅ rho : {rho : Matrix A A ℂ // PeresTerno.IsDensityMatrix rho},
      entFid rho.1 (stinespringMap Wstar ∘ stinespringMap VN) (stinespringMap VM)
    exact le_ciInf (fun rho => hWstarall rho.1 rho.2)
  · rintro x ⟨R, hR, rfl⟩
    exact hupper R hR


/-- Entanglement fidelity between two *channels* is symmetric. -/
theorem entFid_symm_channel {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (rho : Matrix A A ℂ) (N M : Superop A X) (hN : IsChannel N) (hM : IsChannel M) :
    entFid rho N M = entFid rho M N := by
  classical
  obtain ⟨V1, _, h1⟩ := channel_stinespring_fixed_env N hN
  obtain ⟨V2, _, h2⟩ := channel_stinespring_fixed_env M hM
  have e1 : N = stinespringMap V1 := funext h1
  have e2 : M = stinespringMap V2 := funext h2
  rw [e1, e2]
  exact entFid_symm_stinespring V1 V2 rho

/-- **Worst-case fidelity is symmetric** in its two channels. -/
theorem worstFid_symm {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (N M : Superop A X) (hN : IsChannel N) (hM : IsChannel M) :
    worstFid N M = worstFid M N := by
  show (⨅ rho : {rho : Matrix A A ℂ // PeresTerno.IsDensityMatrix rho}, entFid rho.1 N M)
    = ⨅ rho : {rho : Matrix A A ℂ // PeresTerno.IsDensityMatrix rho}, entFid rho.1 M N
  exact iInf_congr (fun rho => entFid_symm_channel rho.1 N M hN hM)

/-- The reflected problem is the direct problem for the swapped isometry pair. -/
theorem topVal_swap {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E'] [DecidableEq E']
    (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ) (rho : Matrix A A ℂ) :
    topVal (swapIdx VM) (swapIdx VN) rho = topValRefl VN VM rho := by
  have hfun : (fun C : Matrix (E × (E' × E)) E' ℂ =>
      entFid rho (stinespringMap C ∘ stinespringMap (swapIdx VM))
        (stinespringMap (swapIdx VN)))
      = (fun C : Matrix (E × (E' × E)) E' ℂ =>
        entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)) := by
    funext C
    exact (entFid_refl_eq VN VM C rho).symm
  have h1 : topVal (swapIdx VM) (swapIdx VN) rho
      = sSup ((fun C : Matrix (E × (E' × E)) E' ℂ =>
        entFid rho (stinespringMap C ∘ stinespringMap (swapIdx VM))
          (stinespringMap (swapIdx VN))) ''
            {C : Matrix (E × (E' × E)) E' ℂ | Cᴴ * C = 1}) := rfl
  have h2 : topValRefl VN VM rho
      = sSup ((fun C : Matrix (E × (E' × E)) E' ℂ =>
        entFid rho (stinespringComp VN) (stinespringMap C ∘ stinespringComp VM)) ''
          {C : Matrix (E × (E' × E)) E' ℂ | Cᴴ * C = 1}) := rfl
  rw [h1, h2, hfun]

theorem dualVal_swap {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1) :
    dualVal (swapIdx VM) (swapIdx VN) = dualVal VN VM := by
  show (⨅ rho : {rho : Matrix A A ℂ // PeresTerno.IsDensityMatrix rho},
      topVal (swapIdx VM) (swapIdx VN) rho.1)
    = ⨅ rho : {rho : Matrix A A ℂ // PeresTerno.IsDensityMatrix rho}, topVal VN VM rho.1
  refine iInf_congr (fun rho => ?_)
  rw [topVal_swap VN VM, ← topVal_eq_topValRefl VN VM hVN hVM rho.2.1]

/-- **The reflected side of Theorem 1.**  Same value, recovery acting on the complementary
output.  This is the direct statement for the swapped pair, plus symmetry of `worstFid`. -/
theorem isGreatest_reflected {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B']
    [Fintype E'] [DecidableEq E'] (VN : Matrix (B × E) A ℂ) (VM : Matrix (B' × E') A ℂ)
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1) :
    IsGreatest {x : ℝ | ∃ R' : Superop E' E, IsChannel R' ∧
      x = worstFid (stinespringComp VN) (R' ∘ stinespringComp VM)} (dualVal VN VM) := by
  classical
  have hVN' : (swapIdx VN)ᴴ * swapIdx VN = 1 := by rw [swapIdx_conjT_mul]; exact hVN
  have hVM' : (swapIdx VM)ᴴ * swapIdx VM = 1 := by rw [swapIdx_conjT_mul]; exact hVM
  have hNcch : IsChannel (stinespringComp VN : Superop A E) := by
    rw [stinespringComp_eq]
    exact isChannel_stinespring _ hVN'
  have hMcch : IsChannel (stinespringComp VM : Superop A E') := by
    rw [stinespringComp_eq]
    exact isChannel_stinespring _ hVM'
  have hbase := isGreatest_direct (swapIdx VM) (swapIdx VN) hVM' hVN'
  rw [dualVal_swap VN VM hVN hVM] at hbase
  have hset : {x : ℝ | ∃ R : Superop E' E, IsChannel R ∧
      x = worstFid (R ∘ stinespringMap (swapIdx VM)) (stinespringMap (swapIdx VN))}
      = {x : ℝ | ∃ R' : Superop E' E, IsChannel R' ∧
        x = worstFid (stinespringComp VN) (R' ∘ stinespringComp VM)} := by
    ext x
    constructor
    · rintro ⟨R, hR, rfl⟩
      refine ⟨R, hR, ?_⟩
      rw [← stinespringComp_eq, ← stinespringComp_eq]
      exact worstFid_symm _ _ (isChannel_comp _ _ hR hMcch) hNcch
    · rintro ⟨R, hR, rfl⟩
      refine ⟨R, hR, ?_⟩
      rw [← stinespringComp_eq, ← stinespringComp_eq]
      exact (worstFid_symm _ _ (isChannel_comp _ _ hR hMcch) hNcch).symm
  rw [hset] at hbase
  exact hbase

/-- **Theorem 1** (Bény–Oreshkov, arXiv:0907.5391v4).  For complementary pairs `(N, N̂)` and
`(M, M̂)`, the best worst-case entanglement fidelity achievable by a recovery `B → B'` on the
direct side equals the best achievable by a recovery `E' → E` on the complementary side, and
both optima are attained. -/
theorem theorem_1 {A B E B' E' : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E']
    [DecidableEq E'] (N : Superop A B) (Nc : Superop A E) (M : Superop A B') (Mc : Superop A E')
    (hN : IsComplementaryPair N Nc) (hM : IsComplementaryPair M Mc) :
    ∃ v : ℝ,
      IsGreatest {x : ℝ | ∃ R : Superop B B', IsChannel R ∧ x = worstFid (R ∘ N) M} v ∧
      IsGreatest {x : ℝ | ∃ R' : Superop E' E, IsChannel R' ∧ x = worstFid Nc (R' ∘ Mc)} v := by
  classical
  obtain ⟨VN, hVN, hNeq⟩ := hN
  obtain ⟨VM, hVM, hMeq⟩ := hM
  have hN1 : N = stinespringMap VN := funext (fun rho => (hNeq rho).1)
  have hNc1 : Nc = stinespringComp VN := funext (fun rho => (hNeq rho).2)
  have hM1 : M = stinespringMap VM := funext (fun rho => (hMeq rho).1)
  have hMc1 : Mc = stinespringComp VM := funext (fun rho => (hMeq rho).2)
  subst hN1
  subst hNc1
  subst hM1
  subst hMc1
  exact ⟨dualVal VN VM, isGreatest_direct VN VM hVN hVM, isGreatest_reflected VN VM hVN hVM⟩

end EQ4

end

-- ===== the target theorem, at top level =====

noncomputable section

open Matrix QAlgorithms WildeQIT BenyOreshkov.AQEC

/-- **Theorem 1**: for complementary pairs, the best worst-case entanglement fidelity achievable
by a recovery on the direct output equals the best achievable by a recovery on the complementary
output, and both optima are attained. -/
theorem solution {A B E B' E' : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] [Fintype B'] [DecidableEq B'] [Fintype E'] [DecidableEq E']
    (N : Superop A B) (Nc : Superop A E) (M : Superop A B') (Mc : Superop A E')
    (hN : IsComplementaryPair N Nc) (hM : IsComplementaryPair M Mc) :
    ∃ v : ℝ,
      IsGreatest {x : ℝ | ∃ R : Superop B B', IsChannel R ∧ x = worstFid (R ∘ N) M} v ∧
      IsGreatest {x : ℝ | ∃ R' : Superop E' E, IsChannel R' ∧ x = worstFid Nc (R' ∘ Mc)} v :=
  EQ4.theorem_1 N Nc M Mc hN hM

end
