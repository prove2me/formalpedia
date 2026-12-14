-- Prove2me | solution 1 for Romaniv2026ClearRings.nontrivially_clear_iff_full
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:30:42.172283+00:00
-- url     : https://prove2.me/submissions/35b93ab8-93e4-474b-8f71-1e54d70c375e

import Theorems.hex_d9.hex_11.Thm_Romaniv2026ClearRings_diag_one_isNontriviallyClear
import Theorems.hex_75.hex_79.Thm_Romaniv2026ClearRings_diag_three_isNontriviallyClear

/-!
O. Romaniv, arXiv:2612.09557v1, Theorem 3.5.
For the necessity argument we can quotient by the entry ideal itself.
-/

open Matrix Romaniv2026ClearRings

namespace ClearBlocks

variable {R : Type} [CommRing R]

private lemma transfer {S : Type} [Ring S] {T : Type} [Ring T]
    (e : S ≃+* T) {A : S} (h : IsNontriviallyClear A) : IsNontriviallyClear (e A) := by
  obtain ⟨r, u, ⟨v, hv, he⟩, hr, hnu, hu, rfl⟩ := h
  refine ⟨e r, e u, ⟨e v, hv.map e, by rw [← map_mul, ← map_mul, he]⟩,
    ?_, ?_, hu.map e, map_add e _ _⟩
  · exact fun hz => hr (e.injective (hz.trans (map_zero e).symm))
  · intro hm
    exact hnu (by simpa using hm.map e.symm)

private lemma unmultiply {S : Type} [Ring S] (A : S) {P Q : S} (hp : IsUnit P)
    (hq : IsUnit Q) (h : IsNontriviallyClear (P * A * Q)) : IsNontriviallyClear A := by
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨q, rfl⟩ := hq
  obtain ⟨r, u, ⟨v, hv, hrv⟩, hr, hn, hu, he⟩ := h
  let f := fun x : S => ↑p⁻¹ * x * ↑q⁻¹
  have hf (x : S) : ↑p * f x * ↑q = x := by simp [f, mul_assoc]
  refine ⟨f r, f u, ⟨↑q * v * ↑p, (q.isUnit.mul hv).mul p.isUnit, ?_⟩, ?_, ?_,
    ((p⁻¹).isUnit.mul hu).mul (q⁻¹).isUnit, ?_⟩
  · change ↑p⁻¹ * r * ↑q⁻¹ * (↑q * v * ↑p) * (↑p⁻¹ * r * ↑q⁻¹) = _
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    rw [← mul_assoc v, ← mul_assoc r, ← mul_assoc r v, hrv]
    simp [f, mul_assoc]
  · intro hz
    exact hr (by simpa [hz] using (hf r).symm)
  · intro hx
    exact hn ((hf r) ▸ ((p.isUnit.mul hx).mul q.isUnit) : IsUnit r)
  · have := congrArg f he
    simpa [f, mul_add, add_mul, mul_assoc] using this

/-- Adjoining any 2-good block preserves the singular, nonzero summand. -/
private lemma adjoin {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix n n R} (ha : IsNontriviallyClear A) (hb : IsTwoGood B) :
    IsNontriviallyClear (fromBlocks A 0 0 B) := by
  obtain ⟨r, u, ⟨v, hv, he⟩, hr, hn, hu, rfl⟩ := ha
  obtain ⟨_, y, ⟨x, rfl⟩, hy, rfl⟩ := hb
  refine ⟨fromBlocks r 0 0 ↑x, fromBlocks u 0 0 y,
    ⟨fromBlocks v 0 0 ↑x⁻¹, isUnit_fromBlocks_zero₂₁.mpr ⟨hv, (x⁻¹).isUnit⟩, ?_⟩,
    ?_, fun h => hn (isUnit_fromBlocks_zero₂₁.mp h).1,
    isUnit_fromBlocks_zero₂₁.mpr ⟨hu, hy⟩, ?_⟩
  · simp [fromBlocks_multiply, he]
  · intro h
    apply hr
    ext i j
    exact congrArg (fun M => M (Sum.inl i) (Sum.inl j)) h
  · rw [fromBlocks_add, add_zero, add_zero]

private lemma pair (a b : R) : IsTwoGood (diagonal ![a, b]) := by
  refine ⟨!![a, 1; -1, 0], !![0, -1; 1, b], ?_, ?_, ?_⟩
  · simp [isUnit_iff_isUnit_det, det_fin_two]
  · simp [isUnit_iff_isUnit_det, det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

private lemma normalized [Nontrivial R] (n : ℕ) (hn : 2 ≤ n) (d : Fin n → R)
    (hd : d ⟨0, by omega⟩ = 1) : IsNontriviallyClear (diagonal d) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      have hd' : d 0 = 1 := hd
      convert diag_one_isNontriviallyClear (d 1) using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hd']
    | 3 =>
      have hd' : d 0 = 1 := hd
      convert diag_three_isNontriviallyClear (d 1) (d 2) using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hd']
    | n + 4 =>
      let e : Fin (n + 2) ⊕ Fin 2 ≃ Fin (n + 4) := finSumFinEquiv
      let f := reindexRingEquiv R e
      have hl := ih (n + 2) (by omega) (by omega) (fun i => d (e (.inl i))) (by exact hd)
      have hr : IsTwoGood (diagonal fun j : Fin 2 => d (e (.inr j))) := by
        convert pair (d (e (.inr 0))) (d (e (.inr 1))) using 2
        funext i
        fin_cases i <;> rfl
      have eq : f.symm (diagonal d) =
          fromBlocks (diagonal fun i => d (e (.inl i))) 0 0 (diagonal fun j => d (e (.inr j))) := by
        change (diagonal d).submatrix e e = _
        rw [submatrix_diagonal_equiv, fromBlocks_diagonal]
        congr 1
        funext i
        cases i <;> rfl
      have hh := adjoin hl hr
      rw [← eq] at hh
      simpa using transfer f hh

/-- The nonunit unit-regular summand has zero determinant over a domain.
Modulo any ideal containing all entries of the sum it becomes invertible. -/
private lemma necessary [IsDomain R] {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (h : IsNontriviallyClear A) : IsFull A := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let J := TwoSidedIdeal.span ({A} : Set (Matrix (Fin n) (Fin n) R))
  obtain ⟨I, hI⟩ := TwoSidedIdeal.equivMatrix.surjective J
  change I.matrix (Fin n) = J at hI
  have ha : A ∈ I.matrix (Fin n) := by
    rw [hI]
    exact TwoSidedIdeal.subset_span (Set.mem_singleton A)
  let π := Ideal.Quotient.mk I.asIdeal
  have hzero : π.mapMatrix A = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((TwoSidedIdeal.mem_matrix _ I A).mp ha i j)
  obtain ⟨r, u, ⟨v, _, hrv⟩, _, hnunit, hu, he⟩ := h
  have hr : r.det = 0 := by
    by_contra hne
    have e := congrArg Matrix.det hrv
    rw [det_mul, det_mul] at e
    have h1 : r.det * v.det = 1 := mul_right_cancel₀ hne (e.trans (one_mul _).symm)
    exact hnunit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, h1⟩))
  rw [he, map_add] at hzero
  have hur : IsUnit (π.mapMatrix r) := by
    rw [eq_neg_of_add_eq_zero_left hzero]
    exact (hu.map π.mapMatrix).neg
  have hd := (isUnit_iff_isUnit_det _).mp hur
  rw [← RingHom.map_det, hr, map_zero] at hd
  obtain ⟨z, hz⟩ := hd.exists_right_inv
  rw [zero_mul] at hz
  have hone : (1 : R) ∈ I.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp
    (by rw [map_one]; exact hz.symm)
  have heq : I = ⊤ := by
    have eq := (Ideal.eq_top_iff_one _).mpr hone
    apply top_unique
    intro x _
    change x ∈ I.asIdeal
    rw [eq]
    trivial
  change J = ⊤
  rw [← hI, heq, TwoSidedIdeal.matrix_top]

private lemma first_unit {n : ℕ} {A P Q : Matrix (Fin n) (Fin n) R}
    (h : IsFull A) (hp : IsUnit P) (hq : IsUnit Q) (i : Fin n) (d : R)
    (hd : ∀ j k, d ∣ (P * A * Q) j k) : IsUnit d := by
  let I := Ideal.span {d}
  let J := I.toTwoSided.matrix (Fin n)
  have hm : P * A * Q ∈ J := by
    rw [TwoSidedIdeal.mem_matrix]
    exact fun j k => Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr (hd j k))
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨q, rfl⟩ := hq
  have ha : A ∈ J := by
    simpa [mul_assoc] using J.mul_mem_left (↑p⁻¹) _ (J.mul_mem_right _ (↑q⁻¹) hm)
  have le : TwoSidedIdeal.span {A} ≤ J := TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  rw [show TwoSidedIdeal.span {A} = ⊤ from h] at le
  have hj : (1 : Matrix (Fin n) (Fin n) R) ∈ J := le (by trivial)
  have hi := (TwoSidedIdeal.mem_matrix _ _ _).mp hj i i
  rw [one_apply_eq, Ideal.mem_toTwoSided] at hi
  exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp hi)

private lemma sufficient [IsDomain R] (hR : IsElementaryDivisorDomain R)
    {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (ha : IsFull A) : IsNontriviallyClear A := by
  obtain ⟨P, Q, hp, hq, hoff, hdvd⟩ := hR n n A
  let d := fun j => (P * A * Q) j j
  let i : Fin n := ⟨0, by omega⟩
  have hd : IsUnit (d i) := by
    apply first_unit ha hp hq i
    intro j k
    by_cases h : j.val = k.val
    · exact hdvd i j i k rfl h (Nat.zero_le _)
    · rw [hoff j k h]
      exact dvd_zero _
  have he : P * A * Q = diagonal d := by
    ext j k
    by_cases h : j = k
    · subst k
      exact (diagonal_apply_eq _ _).symm
    · rw [diagonal_apply_ne _ h, hoff j k (mt Fin.ext h)]
  apply unmultiply A hp hq
  rw [he]
  apply unmultiply _ ((hd.unit⁻¹).isUnit.map (scalar (Fin n))) isUnit_one
  rw [mul_one, scalar_apply, diagonal_mul_diagonal]
  apply normalized n hn
  change ↑hd.unit⁻¹ * d i = 1
  exact hd.unit.inv_mul

end ClearBlocks

theorem solution (R : Type) [CommRing R] [IsDomain R]
    (hR : IsElementaryDivisorDomain R) (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    IsNontriviallyClear A ↔ IsFull A :=
  ⟨ClearBlocks.necessary hn, ClearBlocks.sufficient hR hn⟩
