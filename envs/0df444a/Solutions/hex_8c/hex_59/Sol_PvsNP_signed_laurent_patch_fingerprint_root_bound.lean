-- Prove2me | solution 1 for PvsNP.signed_laurent_patch_fingerprint_root_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:10:11.93821+00:00
-- url     : https://prove2.me/submissions/1b7cc61c-ead5-40af-83ce-15179d5c489e

import Mathlib

set_option autoImplicit false

namespace PvsNP.LaurentPatchFingerprint

open LaurentPolynomial AddMonoidAlgebra Finsupp

variable {K : Type*} [Field K]

theorem shift_bounded_patch (p : LaurentPolynomial K) (lo hi : ℤ)
    (range : ∀ a ∈ p.coeff.support, lo ≤ a ∧ a ≤ hi) :
    ∃ pol : Polynomial K, pol.toLaurent = p * T (-lo) ∧ pol.natDegree ≤ (hi - lo).toNat := by
  classical
  let pol := ∑ a ∈ p.coeff.support, Polynomial.monomial (a - lo).toNat (p.coeff a)
  have original : (∑ a ∈ p.coeff.support, C (p.coeff a) * T a) = p := by
    ext a
    simp_rw [← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
    rw [Finset.sum_apply', Finset.sum_eq_single a, single_eq_same]
    · intro b _ hb
      rw [single_eq_of_ne' hb]
    · intro ha
      rw [single_eq_same, notMem_support_iff.mp ha]
  refine ⟨pol, ?_, ?_⟩
  · calc
      pol.toLaurent = ∑ a ∈ p.coeff.support, C (p.coeff a) * T (a - lo) := by
        simp only [pol, map_sum, Polynomial.toLaurent_C_mul_T]
        apply Finset.sum_congr rfl
        intro a member
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr (range a member).1)]
      _ = p * T (-lo) := by
        simp only [T_sub, ← mul_assoc, ← Finset.sum_mul, original]
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro a member
    exact (Polynomial.natDegree_monomial_le (p.coeff a)).trans (by have upper := (range a member).2; omega)

noncomputable def zeroAt (p : LaurentPolynomial K) (x : K) : Prop :=
  ∃ real : x ≠ 0, eval₂ (RingHom.id K) (Units.mk0 x real) p = 0

/-- For signed addresses restricted to a known interval, zero testing at
nonzero random field elements has the ordinary interval-width bound. -/
theorem possible_bad_fingerprints (p : LaurentPolynomial K) (lo hi : ℤ) (seeds : Finset K)
    (nonzero : p ≠ 0) (range : ∀ a ∈ p.coeff.support, lo ≤ a ∧ a ≤ hi) :
    open Classical in (seeds.filter (zeroAt p)).card ≤ (hi - lo).toNat := by
  classical
  obtain ⟨pol, shifted, degree⟩ := shift_bounded_patch p lo hi range
  have restore : pol.toLaurent * T lo = p := by
    rw [shifted, mul_T_assoc, neg_add_cancel, T_zero, mul_one]
  have actual : pol ≠ 0 := by
    intro empty
    simp only [empty, map_zero, zero_mul] at restore
    exact nonzero restore.symm
  refine (Polynomial.card_le_degree_of_subset_roots (p := pol) ?_).trans degree
  intro x good
  have present : x ∈ seeds.filter (zeroAt p) := good
  obtain ⟨nonzeroX, accepted⟩ := (Finset.mem_filter.mp present).2
  have answer := congrArg (eval₂ (RingHom.id K) (Units.mk0 x nonzeroX)) shifted
  apply (Polynomial.mem_roots actual).mpr
  simpa [map_mul, accepted] using answer

end PvsNP.LaurentPatchFingerprint

theorem solution {K : Type} [Field K] (p : LaurentPolynomial K) (lo hi : ℤ) (seeds : Finset K)
    (nonzero : p ≠ 0) (range : ∀ a ∈ p.coeff.support, lo ≤ a ∧ a ≤ hi) :
    open Classical in
      (seeds.filter (fun x => ∃ real : x ≠ 0,
        LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 x real) p = 0)).card ≤ (hi - lo).toNat := by
  classical
  have same : (seeds.filter (fun x => ∃ real : x ≠ 0,
      LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 x real) p = 0)) =
      seeds.filter (PvsNP.LaurentPatchFingerprint.zeroAt p) := by
    ext x
    simp only [Finset.mem_filter, PvsNP.LaurentPatchFingerprint.zeroAt]
  rw [same]
  exact PvsNP.LaurentPatchFingerprint.possible_bad_fingerprints p lo hi seeds nonzero range
