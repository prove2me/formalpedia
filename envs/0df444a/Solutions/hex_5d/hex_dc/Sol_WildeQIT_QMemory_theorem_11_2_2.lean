-- Prove2me | solution 1 for WildeQIT.QMemory.theorem_11_2_2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:50:43.982904+00:00
-- url     : https://prove2.me/submissions/c2ba94bc-6014-423b-9df3-0fad532e3bd8

import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_d9.hex_07.Def_WildeQIT_QMemory_cqState
import Definitions.hex_2d.hex_2f.Def_WildeQIT_QMemory_vonNeumann
import Definitions.hex_9e.hex_a1.Def_WildeQIT_entropy
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCV
open Matrix Polynomial

theorem vn_roots {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (Matrix.trace (A * cfc (Real.logb 2) A)).re = (A.charpoly.roots.map (fun z : ℂ => z.re * Real.logb 2 z.re)).sum := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  set U := hA.eigenvectorUnitary with hU
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ Real.logb 2 ∘ hA.eigenvalues) with hD
  have sp : A = (U : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star (U : Matrix n n ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  have e : (Unitary.conjStarAlgAut ℂ _ U) D = (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ) := rfl
  rw [e]
  conv_lhs => rw [sp]
  have uu : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have prod : (U : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * (diagonal (RCLike.ofReal ∘ hA.eigenvalues) * D) * star (U : Matrix n n ℂ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix n n ℂ)) (U : Matrix n n ℂ), uu, Matrix.one_mul]
  rw [prod, Matrix.trace_mul_cycle, uu, Matrix.one_mul, hD, diagonal_mul_diagonal, trace_diagonal]
  rw [Complex.re_sum]
  show _ = ∑ i, _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.comp, Complex.coe_algebraMap, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem eig_form {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (g : ℝ → ℝ) :
    (Matrix.trace (A * cfc g A)).re = ∑ i, hA.eigenvalues i * g (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc]
  set U := hA.eigenvectorUnitary with hU
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues) with hD
  have sp : A = (U : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star (U : Matrix n n ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  have e : (Unitary.conjStarAlgAut ℂ _ U) D = (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ) := rfl
  rw [e]
  conv_lhs => rw [sp]
  have uu : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have prod : (U : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * (diagonal (RCLike.ofReal ∘ hA.eigenvalues) * D) * star (U : Matrix n n ℂ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix n n ℂ)) (U : Matrix n n ℂ), uu, Matrix.one_mul]
  rw [prod, Matrix.trace_mul_cycle, uu, Matrix.one_mul, hD, diagonal_mul_diagonal, trace_diagonal]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.comp, Complex.coe_algebraMap, ← Complex.ofReal_mul, Complex.ofReal_re]

end WCV
end

namespace WildeQIT.QMemory

/-- **Theorem 11.2.2** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8,
p. 327). The joint entropy of the classical–quantum state
`ρ_XB = ∑_x p_X(x) |x⟩⟨x|_X ⊗ ρ^x_B` (11.32) is `H(XB)_ρ = H(X) + ∑_x p_X(x) H(ρ^x_B)` (11.33).

**Formalization Note** Each `ρ^x_B` is a density operator (Definition 4.3.5); `H(X)` is the
published Shannon entropy `WildeQIT.entropy` in bits. -/
theorem _root_.solution {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : WildeQIT.FinDist X) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) :
    vonNeumann (cqState p ρ) = WildeQIT.entropy p + ∑ x, p.prob x * vonNeumann (ρ x)  := by
  classical
  set Q := WildeQIT.QMemory.cqState p ρ with hQ
  set B' : X → Matrix B B ℂ := fun x => ((p.prob x : ℝ) : ℂ) • ρ x with hB
  have herm : ∀ x, (B' x).IsHermitian := by
    intro x
    have h := (hρ x).1.1
    show (B' x).conjTranspose = B' x
    rw [hB]; dsimp only
    rw [Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]
  have block : Q = Matrix.reindex (Equiv.prodComm B X) (Equiv.prodComm B X) (Matrix.blockDiagonal B') := by
    ext ⟨x, i⟩ ⟨y, j⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    show Q (x, i) (y, j) = Matrix.blockDiagonal B' (i, x) (j, y)
    rw [Matrix.blockDiagonal_apply, hQ]
    unfold WildeQIT.QMemory.cqState
    rw [Matrix.sum_apply]
    have t : ∀ k, (((p.prob k : ℝ) : ℂ) • Matrix.kronecker (Matrix.single k k (1 : ℂ)) (ρ k)) (x, i) (y, j)
        = if k = x then (if x = y then B' x i j else 0) else 0 := by
      intro k
      show ((p.prob k : ℝ) : ℂ) * (Matrix.single k k (1 : ℂ) x y * ρ k i j) = _
      rw [Matrix.single_apply]
      by_cases h1 : k = x
      · subst h1
        by_cases h2 : k = y
        · simp [h2, hB]
        · simp [h2]
      · simp [h1]
    rw [Finset.sum_congr rfl (fun k _ => t k), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hQh : Q.IsHermitian := by
    rw [block, Matrix.reindex_apply]
    refine Matrix.IsHermitian.submatrix ?_ _
    show (Matrix.blockDiagonal B').conjTranspose = _
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext x; exact (herm x).eq
  have cp : Q.charpoly = ∏ x, (B' x).charpoly := by
    rw [block, Matrix.charpoly_reindex]
    unfold Matrix.charpoly
    rw [← Matrix.det_blockDiagonal]
    congr 1
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
    dsimp only
    by_cases h : x = y
    · subst h
      rw [if_pos rfl, if_pos rfl, Matrix.charmatrix_apply]
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (fun e => hij (Prod.mk.inj e).1)]
    · rw [if_neg h, if_neg h, Matrix.diagonal_apply_ne _ (fun e => h (Prod.mk.inj e).2), map_zero, sub_zero]
  set S : Matrix B B ℂ → ℝ := fun M => (M.charpoly.roots.map (fun z : ℂ => z.re * Real.logb 2 z.re)).sum with hS
  have total : (Matrix.trace (Q * cfc (Real.logb 2) Q)).re = ∑ x, S (B' x) := by
    rw [WCV.vn_roots Q hQh, cp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 (fun x _ => (Matrix.charpoly_monic (B' x)).ne_zero)),
      Multiset.map_bind, Multiset.sum_bind]
    rfl
  have each : ∀ x, S (B' x) = p.prob x * Real.logb 2 (p.prob x) + p.prob x * (Matrix.trace (ρ x * cfc (Real.logb 2) (ρ x))).re := by
    intro x
    have e1 : S (B' x) = (Matrix.trace (B' x * cfc (Real.logb 2) (B' x))).re := (WCV.vn_roots (B' x) (herm x)).symm
    have hr : (ρ x).IsHermitian := (hρ x).1.1
    set c := p.prob x with hc
    have sm : B' x = (c : ℝ) • ρ x := by
      rw [hB]; dsimp only
      rw [← hc]
      exact (Complex.coe_smul c (ρ x))
    have fin : (spectrum ℝ (ρ x)).Finite := Matrix.finite_real_spectrum
    have comp : cfc (Real.logb 2) ((c : ℝ) • ρ x) = cfc (fun t => Real.logb 2 (c * t)) (ρ x) := by
      have := cfc_comp_smul (c : ℝ) (Real.logb 2) (ρ x) ((fin.image _).continuousOn _) (ha := hr)
      simpa [smul_eq_mul] using this.symm
    have e2 : (Matrix.trace (B' x * cfc (Real.logb 2) (B' x))).re = c * (Matrix.trace (ρ x * cfc (fun t => Real.logb 2 (c * t)) (ρ x))).re := by
      rw [sm, comp, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    rw [e1, e2, WCV.eig_form (ρ x) hr, WCV.eig_form (ρ x) hr]
    have tr : ∑ i, hr.eigenvalues i = 1 := by
      have h := hr.trace_eq_sum_eigenvalues
      rw [(hρ x).2] at h
      have h' := congrArg Complex.re h
      rw [Complex.one_re, Complex.re_sum] at h'
      rw [h']
      exact Finset.sum_congr rfl (fun i _ => (Complex.ofReal_re _).symm)
    rcases eq_or_ne c 0 with h0 | h0
    · rw [h0]; simp
    have t : ∀ i, hr.eigenvalues i * Real.logb 2 (c * hr.eigenvalues i)
        = hr.eigenvalues i * Real.logb 2 c + hr.eigenvalues i * Real.logb 2 (hr.eigenvalues i) := by
      intro i
      rcases eq_or_ne (hr.eigenvalues i) 0 with h | h
      · rw [h]; simp
      rw [Real.logb_mul h0 h, mul_add]
    rw [Finset.sum_congr rfl (fun i _ => t i), Finset.sum_add_distrib, ← Finset.sum_mul, tr, one_mul, mul_add]
  unfold WildeQIT.QMemory.vonNeumann WildeQIT.entropy
  rw [total, Finset.sum_congr rfl (fun x _ => each x), Finset.sum_add_distrib, neg_add]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun x _ => (mul_neg _ _).symm)


end WildeQIT.QMemory

