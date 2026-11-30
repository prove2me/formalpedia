-- Prove2me | solution 1 for NCFactorClosure607.Circuits.degree_of_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:14.484895+00:00
-- url     : https://prove2.me/submissions/12c31a5a-fdc0-4653-884d-da5d44700930

import Mathlib
import Definitions.hex_89.hex_42.Def_NCFactorClosure607_Circuits_Polynomials

open NCFactorClosure607.Circuits

namespace NCFactorClosure607.Circuits.BAS

variable {F : Type*} [Field F] {X : Type*}

lemma coeffs_eq_zero_iff (P : FreeAlgebra F X) : coeffs P = 0 ↔ P = 0 := by
  constructor
  · intro h
    have h2 : FreeAlgebra.equivMonoidAlgebraFreeMonoid P = 0 :=
      MonoidAlgebra.ext (by simpa [coeffs] using h)
    simpa using h2
  · rintro rfl
    simp [coeffs]

lemma len_le_ncDeg (P : FreeAlgebra F X) (w : FreeMonoid X) (hw : w ∈ (coeffs P).support) :
    w.toList.length ≤ ncDeg P :=
  Finset.le_sup (f := fun w : FreeMonoid X => w.toList.length) hw

lemma exists_top (P : FreeAlgebra F X) (hP : P ≠ 0) :
    ∃ u ∈ (coeffs P).support, u.toList.length = ncDeg P := by
  have hne : (coeffs P).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => hP ((coeffs_eq_zero_iff P).1 h)
  obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_sup _ hne (fun w : FreeMonoid X => w.toList.length)
  exact ⟨u, hu, he.symm⟩

lemma coeffs_mul (P Q : FreeAlgebra F X) :
    coeffs (P * Q) = (FreeAlgebra.equivMonoidAlgebraFreeMonoid P *
      FreeAlgebra.equivMonoidAlgebraFreeMonoid Q).coeff := by
  simp [coeffs, map_mul]

lemma eq_of_mul_eq {u v u' v' : FreeMonoid X} (h : u * v = u' * v')
    (hl : u.toList.length = u'.toList.length) : u = u' ∧ v = v' := by
  have h2 := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul] at h2
  obtain ⟨h3, h4⟩ := List.append_inj h2 hl
  exact ⟨FreeMonoid.toList.injective h3, FreeMonoid.toList.injective h4⟩

end NCFactorClosure607.Circuits.BAS

open NCFactorClosure607.Circuits.BAS in
theorem solution {F : Type*} [Field F] {X : Type*} (P Q : FreeAlgebra F X)
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    P * Q ≠ 0 ∧ ncDeg (P * Q) = ncDeg P + ncDeg Q := by
  classical
  refine ⟨mul_ne_zero hP hQ, le_antisymm ?_ ?_⟩
  · apply Finset.sup_le
    intro w hw
    rw [coeffs_mul] at hw
    have := MonoidAlgebra.support_coeff_mul_subset _ _ hw
    rw [Finset.mem_mul] at this
    obtain ⟨u, hu, v, hv, rfl⟩ := this
    simp only [FreeMonoid.toList_mul, List.length_append]
    exact Nat.add_le_add (len_le_ncDeg P u hu) (len_le_ncDeg Q v hv)
  · obtain ⟨u0, hu0, hu0l⟩ := exists_top P hP
    obtain ⟨v0, hv0, hv0l⟩ := exists_top Q hQ
    have key : coeffs (P * Q) (u0 * v0) = coeffs P u0 * coeffs Q v0 := by
      rw [coeffs_mul, MonoidAlgebra.coeff_mul]
      change ((coeffs P).sum fun m₁ r₁ => (coeffs Q).sum fun m₂ r₂ =>
        if m₁ * m₂ = u0 * v0 then r₁ * r₂ else 0) = _
      rw [Finsupp.sum, Finset.sum_eq_single u0]
      · rw [Finsupp.sum, Finset.sum_eq_single v0]
        · simp
        · intro v hv hne
          rw [if_neg]
          intro h
          exact hne (eq_of_mul_eq h rfl).2
        · intro h; simp [Finsupp.notMem_support_iff.1 h]
      · intro u hu hne
        rw [Finsupp.sum]
        apply Finset.sum_eq_zero
        intro v hv
        rw [if_neg]
        intro h
        have hl1 := len_le_ncDeg P u hu
        have hl2 := len_le_ncDeg Q v hv
        have hlen := congrArg (fun w : FreeMonoid X => w.toList.length) h
        simp only [FreeMonoid.toList_mul, List.length_append] at hlen
        exact hne (eq_of_mul_eq h (by omega)).1
      · intro h
        rw [Finsupp.notMem_support_iff.1 h]
        simp
    have hne : coeffs (P * Q) (u0 * v0) ≠ 0 := by
      rw [key]
      exact mul_ne_zero (Finsupp.mem_support_iff.1 hu0) (Finsupp.mem_support_iff.1 hv0)
    have := len_le_ncDeg (P * Q) (u0 * v0) (Finsupp.mem_support_iff.2 hne)
    simp only [FreeMonoid.toList_mul, List.length_append] at this
    omega
