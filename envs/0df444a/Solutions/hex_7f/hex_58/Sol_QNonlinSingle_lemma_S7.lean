-- Prove2me | solution 1 for QNonlinSingle.lemma_S7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:18:52.397296+00:00
-- url     : https://prove2.me/submissions/1d740e2b-4a3e-4383-a8a5-e12e2d698bcf

import Mathlib
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
open Matrix QNonlinSingle
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MomentEst
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B O ρ : Matrix ι ι ℂ}

lemma positive_pair (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hn : 0 ≤ B := nonneg_iff_posSemidef.mpr hb
  have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have h := (ha.conjTranspose_mul_mul_same (CFC.sqrt B)).trace_nonneg
  rw [hs.eq, trace_mul_cycle, CFC.sqrt_mul_sqrt_self B hn, trace_mul_comm] at h
  exact h

lemma pos_norm {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hz
  have h : (z.re : ℂ) = z := Complex.ext rfl hi
  exact (congrArg norm h.symm).trans (Complex.norm_of_nonneg hr)

lemma bound_pair (ha : A.PosSemidef) (hb : B.PosSemidef) (h1 : B ≤ 1) :
    ‖(A * B).trace‖ ≤ A.trace.re := by
  have h := (Complex.nonneg_iff.mp (positive_pair ha (Matrix.le_iff.mp h1))).1
  rw [mul_sub, mul_one, trace_sub, Complex.sub_re] at h
  rw [pos_norm (positive_pair ha hb)]
  exact sub_nonneg.mp h

omit [DecidableEq ι] in
lemma square (ho : O.IsHermitian) : (O * O).PosSemidef := by
  simpa only [ho.eq] using posSemidef_conjTranspose_mul_self O

lemma second (ha : A.PosSemidef) (ho : O.IsHermitian) (h1 : A.trace.re ≤ 1) :
    ‖(O * A).trace‖ ^ 2 ≤ (O * O * A).trace.re := by
  let x := (O * A).trace.re
  have hr : (x : ℂ) = (O * A).trace := by
    apply Complex.conj_eq_iff_re.mp
    change star (O * A).trace = _
    rw [← trace_conjTranspose, conjTranspose_mul, ha.isHermitian.eq, ho.eq, trace_mul_comm]
  have hself : (O - (x : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, ho.eq, conjTranspose_smul, conjTranspose_one]
    simp
  have h := (Complex.nonneg_iff.mp (positive_pair (square hself) ha)).1
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h
  rw [← hr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change 0 ≤ (O * O * A).trace.re - x * x - (x * x - x * (x * A.trace.re)) at h
  nlinarith only [h, mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]

end MomentEst
namespace MomentEst
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}

lemma density_le (h : IsDensity ρ) : ρ ≤ 1 := by
  have hh := h.1.isHermitian
  have hsum := hh.trace_eq_sum_eigenvalues.symm.trans h.2
  have hdiag : (1 - diagonal (RCLike.ofReal ∘ hh.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
    rw [← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    apply sub_nonneg.mpr
    rw [← hsum]
    apply Finset.single_le_sum (f := fun i => (↑(hh.eigenvalues i) : ℂ)) _ (Finset.mem_univ i)
    intro j _
    exact Complex.nonneg_iff.mpr ⟨h.1.eigenvalues_nonneg j, rfl⟩
  have hc := hdiag.mul_mul_conjTranspose_same (hh.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [mul_sub, mul_one, sub_mul, ← star_eq_conjTranspose, hh.eigenvectorUnitary.property.2,
      ← Unitary.conjStarAlgAut_apply (S := ℂ), ← hh.spectral_theorem] at hc
  exact Matrix.le_iff.mpr hc

lemma density_pow [Nonempty ι] (h : IsDensity ρ) (k : ℕ) (hk : 1 ≤ k) :
    ρ ^ k ≤ 1 ∧ (ρ ^ k).trace.re ≤ 1 := by
  have hle : ∀ j : ℕ, ρ ^ j ≤ 1 := by
    intro j
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (nonneg_iff_posSemidef.mpr (h.1.pow j))).mp
    have t := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (nonneg_iff_posSemidef.mpr h.1)).mpr
      (density_le h)
    exact (norm_pow_le ρ j).trans (pow_le_one₀ (norm_nonneg _) t)
  refine ⟨hle k, ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [pow_succ']
  have b := bound_pair h.1 (h.1.pow j) (hle j)
  rw [h.2, Complex.one_re] at b
  exact (Complex.re_le_norm _).trans b
end MomentEst

open MomentEst

theorem solution (n k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hρ : IsDensity ρ) (hO : O.IsHermitian) :
    ‖(O * ρ ^ k).trace‖ ≤ Real.sqrt (O * O).trace.re ∧
      ‖(O * O * ρ ^ k).trace‖ ≤ (O * O).trace.re ∧
      ‖(O * ρ ^ k * O * ρ ^ l).trace‖ ≤ (O * O).trace.re := by
  obtain ⟨h1, ht⟩ := density_pow hρ k hk
  have hb := bound_pair (square hO) (hρ.1.pow k) h1
  have hc := (Complex.re_le_norm _).trans hb
  refine ⟨Real.le_sqrt_of_sq_le ((second (hρ.1.pow k) hO ht).trans hc), hb, ?_⟩
  have hpos := (hρ.1.pow k).mul_mul_conjTranspose_same O
  rw [hO.eq] at hpos
  apply (bound_pair hpos (hρ.1.pow l) (density_pow hρ l hl).1).trans
  rw [trace_mul_cycle]
  exact hc
