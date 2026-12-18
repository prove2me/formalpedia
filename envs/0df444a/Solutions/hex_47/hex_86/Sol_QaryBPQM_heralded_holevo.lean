-- Prove2me | solution 1 for QaryBPQM.heralded_holevo
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:43:58.978493+00:00
-- url     : https://prove2.me/submissions/0117d0f2-a352-43a3-a1d5-2114135ea4a5

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate ComplexOrder

namespace HH

open Polynomial in
lemma vn_pure {ι : Type} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    FuchsThesis.Holevo.vnEntropy (pureDM v) = 0 := by
  have hdot : (WithLp.ofLp v) ⬝ᵥ star (WithLp.ofLp v) = 1 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [hv] at this
    simp only [PiLp.inner_apply, RCLike.inner_apply] at this
    simpa [dotProduct, mul_comm] using this
  have hpm : pureDM v = Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v)) := by
    ext a b
    simp [pureDM, Matrix.vecMulVec_apply]
  have hH : (pureDM v).IsHermitian := by
    rw [hpm]
    exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  have hcp : (pureDM v).charpoly = X ^ Fintype.card ι - X ^ (Fintype.card ι - 1) := by
    rw [hpm, Matrix.charpoly_vecMulVec, hdot, one_smul]
  unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
  rw [dif_pos hH]
  apply Finset.sum_eq_zero
  intro i _
  have hroot : (pureDM v).charpoly.eval (hH.eigenvalues i : ℂ) = 0 := by
    rw [hH.charpoly_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hcp] at hroot
  simp only [eval_sub, eval_pow, eval_X] at hroot
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have h2 : ((hH.eigenvalues i : ℝ) : ℂ) ^ (Fintype.card ι - 1) *
      (((hH.eigenvalues i : ℝ) : ℂ) - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hn]
    exact hroot
  rcases mul_eq_zero.mp h2 with h | h
  · have h0 : ((hH.eigenvalues i : ℝ) : ℂ) = 0 := eq_zero_of_pow_eq_zero h
    rw [Complex.ofReal_eq_zero] at h0
    rw [h0, Real.negMulLog_zero]
  · have h1 : ((hH.eigenvalues i : ℝ) : ℂ) = 1 := sub_eq_zero.mp h
    rw [Complex.ofReal_eq_one] at h1
    rw [h1, Real.negMulLog_one]


/-- The entropy of a Hermitian matrix as a sum over the roots of its characteristic polynomial. -/
lemma vn_roots {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    FuchsThesis.Holevo.vnEntropy H =
      (H.charpoly.roots.map (fun z : ℂ => Real.negMulLog z.re)).sum := by
  unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
  rw [dif_pos hH, hH.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

open Polynomial in
lemma cp_smul {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (c : ℝ) : ((c : ℂ) • A).charpoly = ∏ i, (X - C (((c * hA.eigenvalues i : ℝ)) : ℂ)) := by
  have e : (c : ℂ) • A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      ((c : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
    rw [map_smul, ← hA.spectral_theorem]
  rw [e, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [← Matrix.diagonal_smul, Matrix.charpoly_diagonal]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [Function.comp]

open Polynomial in
lemma sum_roots_prod {n : Type} [Fintype n] [DecidableEq n] (c : n → ℝ) :
    ((∏ i, (X - C ((c i : ℝ) : ℂ))).roots.map (fun z : ℂ => Real.negMulLog z.re)).sum =
      ∑ i, Real.negMulLog (c i) := by
  have hne : (∏ i, (X - C ((c i : ℝ) : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
  rw [roots_prod _ _ hne]
  simp only [roots_X_sub_C]
  rw [Multiset.bind_singleton, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

lemma herm_smul {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

/-- `S(cρ) = c S(ρ) + η(c)` for a unit-trace Hermitian `ρ`. -/
lemma vn_smul {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (htr : A.trace = 1) (c : ℝ) :
    FuchsThesis.Holevo.vnEntropy ((c : ℂ) • A) =
      c * FuchsThesis.Holevo.vnEntropy A + Real.negMulLog c := by
  rw [vn_roots _ (herm_smul A hA c), cp_smul A hA c, sum_roots_prod]
  have hsum : ∑ i, hA.eigenvalues i = 1 := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h2 : ((∑ i, hA.eigenvalues i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast
      exact h.symm
    exact Complex.ofReal_injective h2
  unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
  rw [dif_pos hA]
  simp_rw [Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, ← Finset.mul_sum]
  ring

/-- The entropy of a block-diagonal Hermitian matrix is the sum of the block entropies. -/
lemma vn_blockDiag {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]
    (M : X → Matrix κ κ ℂ) (hM : ∀ x, (M x).IsHermitian) :
    FuchsThesis.Holevo.vnEntropy (Matrix.blockDiagonal M) =
      ∑ x, FuchsThesis.Holevo.vnEntropy (M x) := by
  have hB : (Matrix.blockDiagonal M).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext x
    exact (hM x).eq
  rw [vn_roots _ hB]
  have hcp : (Matrix.blockDiagonal M).charpoly = ∏ x, (M x).charpoly := by
    unfold Matrix.charpoly
    rw [show Matrix.charmatrix (Matrix.blockDiagonal M) =
        Matrix.blockDiagonal (fun x => Matrix.charmatrix (M x)) from ?_, Matrix.det_blockDiagonal]
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply', Matrix.blockDiagonal_apply']
    by_cases h : x = y
    · subst h
      rw [if_pos rfl, if_pos rfl, Matrix.charmatrix_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply, hij]
    · rw [if_neg h, if_neg h]
      simp [Matrix.diagonal_apply, h]
  rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
    (fun x _ => (Matrix.charpoly_monic (M x)).ne_zero))]
  rw [Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  rw [vn_roots _ (hM x)]

end HH

open HH in
/-- arXiv:2601.21330v1, Appendix G: the Holevo information of a heralded mixture is the average of
the component Holevo informations. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) {κ X : Type} [Fintype κ] [DecidableEq κ]
    [Fintype X] [DecidableEq X] (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (hH : IsHeraldedSymMix p ψ) :
    holevo (heraldOut p ψ) = ∑ x : X, p x * holevo (pureChan (ψ x)) := by
  obtain ⟨⟨hp0, hp1⟩, hsym⟩ := hH
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  -- block-diagonal forms
  have hblock : ∀ (c : X → ℂ) (Q : X → Matrix κ κ ℂ),
      ∑ x, c x • (Q x ⊗ₖ Matrix.single x x (1 : ℂ)) =
        Matrix.blockDiagonal (fun x => c x • Q x) := by
    intro c Q
    ext ⟨i, y⟩ ⟨j, y'⟩
    rw [Matrix.blockDiagonal_apply', Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.kronecker_apply, Matrix.single_apply, smul_eq_mul]
    by_cases h : y = y'
    · subst h
      rw [if_pos rfl, Finset.sum_eq_single y]
      · simp
      · intro z _ hz
        simp [hz]
      · intro h
        exact absurd (Finset.mem_univ y) h
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z = y
      · subst hz
        simp [h]
      · simp [hz]
  have hHO : ∀ j, heraldOut p ψ j =
      Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) • pureDM (ψ x j)) := fun j => hblock _ _
  have havg : (1 / (q : ℂ)) • ∑ j, heraldOut p ψ j = Matrix.blockDiagonal
      (fun x => ((p x : ℝ) : ℂ) • ((1 / (q : ℂ)) • ∑ j, pureChan (ψ x) j)) := by
    simp_rw [hHO]
    have hsum : ∀ M : ZMod q → X → Matrix κ κ ℂ,
        ∑ j, Matrix.blockDiagonal (M j) = Matrix.blockDiagonal (∑ j, M j) := fun M =>
      (map_sum (Matrix.blockDiagonalAddMonoidHom κ κ X ℂ) M Finset.univ).symm
    rw [hsum, ← Matrix.blockDiagonal_smul]
    congr 1
    funext x
    simp only [Pi.smul_apply, Finset.sum_apply, pureChan]
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_comm]
  -- Hermiticity and traces
  have hPH : ∀ x j, (pureDM (ψ x j)).IsHermitian := by
    intro x j
    have : pureDM (ψ x j) = Matrix.vecMulVec (WithLp.ofLp (ψ x j)) (star (WithLp.ofLp (ψ x j))) := by
      ext a b
      simp [pureDM, Matrix.vecMulVec_apply]
    rw [this]
    exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  have hPtr : ∀ x j, (pureDM (ψ x j)).trace = 1 := by
    intro x j
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ψ x j)
    rw [(hsym x).1 j] at h
    simp only [PiLp.inner_apply, RCLike.inner_apply] at h
    simp only [Matrix.trace, Matrix.diag, pureDM]
    rw [h]
    simp
  have havgH : ∀ x, ((1 / (q : ℂ)) • ∑ j, pureChan (ψ x) j).IsHermitian := by
    intro x
    have e : (1 / (q : ℂ)) = ((1 / q : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    apply herm_smul
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun j _ => (hPH x j).eq)
  have havgtr : ∀ x, ((1 / (q : ℂ)) • ∑ j, pureChan (ψ x) j).trace = 1 := by
    intro x
    rw [Matrix.trace_smul, Matrix.trace_sum]
    simp only [pureChan, hPtr, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    field_simp
  -- the entropies
  have hS1 : ∀ j, FuchsThesis.Holevo.vnEntropy (heraldOut p ψ j) = ∑ x, Real.negMulLog (p x) := by
    intro j
    rw [hHO, vn_blockDiag _ (fun x => herm_smul _ (hPH x j) _)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [vn_smul _ (hPH x j) (hPtr x j), vn_pure (ψ x j) ((hsym x).1 j), mul_zero, zero_add]
  have hS2 : FuchsThesis.Holevo.vnEntropy ((1 / (q : ℂ)) • ∑ j, heraldOut p ψ j) =
      ∑ x, (p x * FuchsThesis.Holevo.vnEntropy ((1 / (q : ℂ)) • ∑ j, pureChan (ψ x) j) +
        Real.negMulLog (p x)) := by
    rw [havg, vn_blockDiag _ (fun x => herm_smul _ (havgH x) _)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [vn_smul _ (havgH x) (havgtr x)]
  have hpure : ∀ x, holevo (pureChan (ψ x)) =
      FuchsThesis.Holevo.vnEntropy ((1 / (q : ℂ)) • ∑ j, pureChan (ψ x) j) := by
    intro x
    unfold holevo
    have h0 : ∀ u, FuchsThesis.Holevo.vnEntropy (pureChan (ψ x) u) = 0 :=
      fun u => vn_pure (ψ x u) ((hsym x).1 u)
    simp only [h0, Finset.sum_const_zero, mul_zero, sub_zero]
  simp_rw [hpure]
  unfold holevo
  rw [hS2]
  simp_rw [hS1]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_add_distrib]
  have hq0' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp
  ring
