-- Prove2me | solution 2 for WolfAreaLaw.entropy_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:07:06.660963+00:00
-- url     : https://prove2.me/submissions/99938842-0c4a-4dc9-80c6-a3da76a95270

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy

open scoped Kronecker ComplexOrder Matrix
open Polynomial

namespace EntropyKroneckerAux

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The trace of `cfc f A` for Hermitian `A` is the sum of `f` over the eigenvalues: the spectral
theorem writes `cfc f A` as `U * diagonal (f ∘ eigenvalues) * U⋆`, and the trace is cyclic. -/
theorem trace_cfc (A : Matrix m m ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.trace_diagonal]

/-- The von Neumann entropy of a Hermitian matrix is the Shannon entropy of its eigenvalues. -/
theorem entropy_eq_sum (A : Matrix m m ℂ) (hA : A.IsHermitian) :
    WolfAreaLaw.entropy A = -∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
  rw [WolfAreaLaw.entropy, trace_cfc A hA, ← Complex.ofReal_sum]
  simp

/-- The eigenvalues of a trace-one Hermitian matrix sum to one. -/
theorem sum_eigenvalues_eq_one {A : Matrix m m ℂ} (hA : A.IsHermitian) (h1 : A.trace = 1) :
    ∑ i, hA.eigenvalues i = 1 := by
  have hid : A.trace = ∑ i, ((hA.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [← cfc_id ℝ A]
    simpa using trace_cfc A hA id
  rw [h1, ← Complex.ofReal_sum] at hid
  exact_mod_cast hid.symm

/-- The characteristic polynomial of a Hermitian matrix splits over its eigenvalues. -/
theorem charpoly_herm {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    A.charpoly = ∏ i, (X - C ((hA.eigenvalues i : ℝ) : ℂ)) := by
  conv_lhs => rw [← cfc_id ℝ A]
  exact hA.charpoly_cfc_eq id

/-- The characteristic polynomial of a Kronecker product of Hermitian matrices splits over the
products of their eigenvalues: conjugating by the Kronecker product of the two eigenvector
unitaries diagonalizes `A ⊗ₖ B` with diagonal `(i, j) ↦ λ i * μ j`. -/
theorem charpoly_kron {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly
      = ∏ p : m × n, (X - C ((hA.eigenvalues p.1 * hB.eigenvalues p.2 : ℝ) : ℂ)) := by
  set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  set V : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ)
  set Dl : Matrix m m ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  set Dr : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)
  have hAe : A = U * Dl * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  have hBe : B = V * Dr * star V := by
    conv_lhs => rw [hB.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  have hstar : (star U ⊗ₖ star V) * (U ⊗ₖ V) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Unitary.coe_star_mul_self, Unitary.coe_star_mul_self,
      Matrix.one_kronecker_one]
  have hfac : A ⊗ₖ B = ((U ⊗ₖ V) * (Dl ⊗ₖ Dr)) * (star U ⊗ₖ star V) := by
    rw [hAe, hBe, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [hfac, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hstar,
    Matrix.one_mul, Matrix.diagonal_kronecker_diagonal, Matrix.charpoly_diagonal]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [Complex.ofReal_mul]

/-- Equal products of linear factors have equal root multisets. -/
theorem multiset_eq_of_prod_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℝ) (d : κ → ℝ)
    (h : ∏ i, (X - C ((c i : ℝ) : ℂ)) = ∏ j, (X - C ((d j : ℝ) : ℂ))) :
    Multiset.map c Finset.univ.val = Multiset.map d Finset.univ.val := by
  have key : Multiset.map (fun r : ℝ => (r : ℂ)) (Multiset.map c Finset.univ.val)
      = Multiset.map (fun r : ℝ => (r : ℂ)) (Multiset.map d Finset.univ.val) := by
    have h1 : ∏ i, (X - C ((c i : ℝ) : ℂ))
        = (Multiset.map (fun a : ℂ => X - C a)
            (Multiset.map (fun r : ℝ => (r : ℂ)) (Multiset.map c Finset.univ.val))).prod := by
      rw [Multiset.map_map, Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    have h2 : ∏ j, (X - C ((d j : ℝ) : ℂ))
        = (Multiset.map (fun a : ℂ => X - C a)
            (Multiset.map (fun r : ℝ => (r : ℂ)) (Multiset.map d Finset.univ.val))).prod := by
      rw [Multiset.map_map, Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    rw [h1, h2] at h
    have := congrArg Polynomial.roots h
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective Complex.ofReal_injective key

/-- Any function sums the same over the eigenvalues of `A ⊗ₖ B` as over the products of the
eigenvalues of `A` and of `B`. -/
theorem sum_eigenvalues_kron {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A ⊗ₖ B).IsHermitian) (g : ℝ → ℝ) :
    ∑ p : m × n, g (hAB.eigenvalues p)
      = ∑ p : m × n, g (hA.eigenvalues p.1 * hB.eigenvalues p.2) := by
  have hpoly : ∏ p : m × n, (X - C ((hAB.eigenvalues p : ℝ) : ℂ))
      = ∏ p : m × n, (X - C ((hA.eigenvalues p.1 * hB.eigenvalues p.2 : ℝ) : ℂ)) := by
    rw [← charpoly_herm hAB, charpoly_kron hA hB]
  have hms := multiset_eq_of_prod_eq _ _ hpoly
  calc ∑ p : m × n, g (hAB.eigenvalues p)
      = (Multiset.map g (Multiset.map hAB.eigenvalues Finset.univ.val)).sum := by
        rw [Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
    _ = (Multiset.map g (Multiset.map
          (fun p : m × n => hA.eigenvalues p.1 * hB.eigenvalues p.2) Finset.univ.val)).sum := by
        rw [hms]
    _ = ∑ p : m × n, g (hA.eigenvalues p.1 * hB.eigenvalues p.2) := by
        rw [Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl

/-- `t ↦ t log t` turns products into the Leibniz-like sum, including at the boundary where the
convention `0 log 0 = 0` applies. -/
theorem xlogx_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * y) * Real.log (x * y) = x * (y * Real.log y) + y * (x * Real.log x) := by
  rcases eq_or_lt_of_le hx with h | hx'
  · simp [← h]
  rcases eq_or_lt_of_le hy with h | hy'
  · simp [← h]
  rw [Real.log_mul (ne_of_gt hx') (ne_of_gt hy')]
  ring

theorem sum_xlogx_prod {lam : m → ℝ} {mu : n → ℝ}
    (hl : ∀ i, 0 ≤ lam i) (hm : ∀ j, 0 ≤ mu j) :
    ∑ p : m × n, (lam p.1 * mu p.2) * Real.log (lam p.1 * mu p.2)
      = (∑ i, lam i) * (∑ j, mu j * Real.log (mu j))
        + (∑ j, mu j) * (∑ i, lam i * Real.log (lam i)) := by
  rw [Fintype.sum_prod_type]
  have step : ∀ i, ∑ j, (lam i * mu j) * Real.log (lam i * mu j)
      = lam i * (∑ j, mu j * Real.log (mu j)) + (∑ j, mu j) * (lam i * Real.log (lam i)) := by
    intro i
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => xlogx_mul (hl i) (hm j)
  simp_rw [step]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

end EntropyKroneckerAux

open EntropyKroneckerAux in
theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρA : Matrix A A ℂ) (ρB : Matrix B B ℂ) (hA : QAlgorithms.IsDensityMatrix ρA)
    (hB : QAlgorithms.IsDensityMatrix ρB) :
    WolfAreaLaw.entropy (ρA ⊗ₖ ρB)
      = WolfAreaLaw.entropy ρA + WolfAreaLaw.entropy ρB := by
  have hAh : ρA.IsHermitian := hA.1.isHermitian
  have hBh : ρB.IsHermitian := hB.1.isHermitian
  have hABps : (ρA ⊗ₖ ρB).PosSemidef := hA.1.kronecker hB.1
  have hABh : (ρA ⊗ₖ ρB).IsHermitian := hABps.isHermitian
  rw [entropy_eq_sum _ hABh, entropy_eq_sum _ hAh, entropy_eq_sum _ hBh,
    sum_eigenvalues_kron hAh hBh hABh (fun t => t * Real.log t),
    sum_xlogx_prod (fun i => hA.1.eigenvalues_nonneg i) (fun j => hB.1.eigenvalues_nonneg j),
    sum_eigenvalues_eq_one hAh hA.2, sum_eigenvalues_eq_one hBh hB.2]
  ring
