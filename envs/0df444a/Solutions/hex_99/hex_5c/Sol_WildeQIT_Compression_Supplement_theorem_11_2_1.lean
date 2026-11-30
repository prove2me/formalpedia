-- Prove2me | solution 1 for WildeQIT.Compression.Supplement.theorem_11_2_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:49:14.570639+00:00
-- url     : https://prove2.me/submissions/a194f26b-ad89-47e6-8010-97b4019ab879

import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_2d.hex_2f.Def_WildeQIT_QMemory_vonNeumann
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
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

end WCV
end

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 11.2.1, p. 325.
-/

namespace WildeQIT.Compression.Supplement

/-- **Theorem 11.2.1** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 325): "The marginal entropies `H(A)_φ` and `H(B)_φ` of a
pure bipartite state `|φ⟩_AB` are equal: `H(A)_φ = H(B)_φ` (11.23), while the joint entropy
`H(AB)_φ` vanishes: `H(AB)_φ = 0` (11.24)."

Formalization Note: `|φ⟩_AB` is a unit vector on `a × b`, its density operator `|φ⟩⟨φ|` the
published `QAlgorithms.pureDensity`; `φ_A = Tr_B` and `φ_B = Tr_A` are the published partial
traces; `H` is the published quantum entropy `WildeQIT.QMemory.vonNeumann` (bits). -/
theorem _root_.solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (φ : EuclideanSpace ℂ (a × b)) (hφ : ‖φ‖ = 1) :
    WildeQIT.QMemory.vonNeumann (WildeQIT.partialTraceRight (QAlgorithms.pureDensity φ)) =
        WildeQIT.QMemory.vonNeumann (WildeQIT.partialTraceLeft (QAlgorithms.pureDensity φ)) ∧
      WildeQIT.QMemory.vonNeumann (QAlgorithms.pureDensity φ) = 0  := by
  classical
  set C : Matrix a b ℂ := Matrix.of (fun i k => φ (i, k)) with hC
  have r : WildeQIT.partialTraceRight (QAlgorithms.pureDensity φ) = C * C.conjTranspose := by
    ext i j
    simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hC]
    rfl
  have l : WildeQIT.partialTraceLeft (QAlgorithms.pureDensity φ) = (C.conjTranspose * C).transpose := by
    ext k m
    simp only [WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hC]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_comm]; rfl
  constructor
  · unfold WildeQIT.QMemory.vonNeumann
    have h1 : (C * C.conjTranspose).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self C
    have h2 : (C.conjTranspose * C).transpose.IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self C).transpose
    rw [r, l, WCV.vn_roots _ h1, WCV.vn_roots _ h2, Matrix.charpoly_transpose]
    congr 1
    have key := Matrix.charpoly_mul_comm' C C.conjTranspose
    have h := congrArg (fun q : Polynomial ℂ => (q.roots.map (fun z : ℂ => z.re * Real.logb 2 z.re)).sum) key
    rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow] at h
    simpa [Multiset.map_add, Multiset.sum_add, Multiset.nsmul_singleton, Multiset.map_replicate, Multiset.sum_replicate] using h
  · unfold WildeQIT.QMemory.vonNeumann
    set Q := QAlgorithms.pureDensity φ with hQ
    have ent : ∀ x y, Q x y = φ x * star (φ y) := fun x y => rfl
    have herm : Q.IsHermitian := by
      ext x y
      rw [Matrix.conjTranspose_apply, ent, ent, star_mul', star_star, mul_comm]
    have nrm : ∑ x, star (φ x) * φ x = 1 := by
      have h := EuclideanSpace.norm_sq_eq φ
      rw [hφ, one_pow] at h
      have : ∀ x, star (φ x) * φ x = ((‖φ x‖^2 : ℝ) : ℂ) := by
        intro x
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl (fun x _ => this x), ← Complex.ofReal_sum, ← h, Complex.ofReal_one]
    have idem : Q * Q = Q := by
      ext x y
      rw [Matrix.mul_apply]
      have : ∀ z, Q x z * Q z y = (φ x * star (φ y)) * (star (φ z) * φ z) := by
        intro z; rw [ent, ent]; ring
      rw [Finset.sum_congr rfl (fun z _ => this z), ← Finset.mul_sum, nrm, mul_one, ent]
    have zero : cfc (Real.logb 2) Q = 0 := by
      have : Set.EqOn (Real.logb 2) (fun _ => (0:ℝ)) (spectrum ℝ Q) := by
        intro t ht
        have ip : IsIdempotentElem Q := idem
        have := ip.spectrum_subset ℝ ht
        rcases this with h | h
        · rw [h]; exact Real.logb_zero
        · rw [h]; exact Real.logb_one
      rw [cfc_congr this, cfc_const_zero]
    rw [zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, neg_zero]


end WildeQIT.Compression.Supplement

