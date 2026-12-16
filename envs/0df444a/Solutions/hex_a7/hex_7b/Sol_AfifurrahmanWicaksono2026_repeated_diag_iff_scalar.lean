-- Prove2me | solution 1 for AfifurrahmanWicaksono2026.repeated_diag_iff_scalar
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:28:47.513884+00:00
-- url     : https://prove2.me/submissions/7f17d284-594b-4cc7-86ec-092b1547f5fc

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open Polynomial

namespace AfifurrahmanWicaksono2026

theorem toC_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    toC A i j = (A i j : ℂ) := by
  simp [toC]

theorem charpoly_toC (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (toC A).charpoly = X ^ 2 - C ((A 0 0 : ℂ) + A 1 1) * X
      + C ((A 0 0 : ℂ) * A 1 1 - A 0 1 * A 1 0) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [toC_apply]

theorem sq_X_sub_C (l : ℂ) : (X - C l) ^ 2 = X ^ 2 - C (2 * l) * X + C (l ^ 2) := by
  rw [C_mul, C_pow, show (C (2 : ℂ)) = (2 : ℂ[X]) from rfl]
  ring_nf

theorem disc_cast (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 : ℤ) : ℂ)
      = ((A 0 0 : ℂ) + A 1 1) ^ 2 - 4 * ((A 0 0 : ℂ) * A 1 1 - A 0 1 * A 1 0) := by
  push_cast; ring

theorem repeated_iff_disc (A : Matrix (Fin 2) (Fin 2) ℤ) :
    HasRepeatedEigenvalue A ↔ (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 = 0 := by
  constructor
  · rintro ⟨l, q, hq⟩
    rw [charpoly_toC] at hq
    have h1 := congrArg (eval l) hq
    have h2 := congrArg (fun p => eval l (derivative p)) hq
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self] at h1
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_X, derivative_pow, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      sub_self, zero_mul, zero_add, add_zero, mul_one] at h2
    have h : (((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 : ℤ) : ℂ) = 0 := by
      rw [disc_cast]
      norm_num at h1 h2
      linear_combination (-4 : ℂ) * h1 + (-(A 0 0 : ℂ) - A 1 1 + 2 * l) * h2
    exact_mod_cast h
  · intro h
    have h' : (((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 : ℤ) : ℂ) = 0 := by exact_mod_cast h
    rw [disc_cast] at h'
    refine ⟨((A 0 0 : ℂ) + A 1 1) / 2, 1, ?_⟩
    rw [mul_one, charpoly_toC, sq_X_sub_C]
    congr 3
    · ring_nf
    · linear_combination (-1 / 4 : ℂ) * h'

theorem diag_of_eigvec (A : Matrix (Fin 2) (Fin 2) ℤ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (e : Fin 2 → ℂ) (hQ : Q.det ≠ 0) (hAQ : toC A * Q = Q * Matrix.diagonal e) :
    IsDiagonalizableC A := by
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  refine ⟨Q⁻¹, (Matrix.isUnit_nonsing_inv_iff).mpr ((Matrix.isUnit_iff_isUnit_det Q).mpr hu),
    e, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv Q hu, Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul Q hu, Matrix.one_mul]

theorem diag_of_disc_ne (A : Matrix (Fin 2) (Fin 2) ℤ)
    (h : (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 ≠ 0) : IsDiagonalizableC A := by
  set a : ℂ := (A 0 0 : ℂ) with ha
  set b : ℂ := (A 0 1 : ℂ) with hb
  set c : ℂ := (A 1 0 : ℂ) with hc
  set d : ℂ := (A 1 1 : ℂ) with hd
  have hΔ : (a - d) ^ 2 + 4 * b * c ≠ 0 := by
    intro h0; apply h; rw [ha, hb, hc, hd] at h0; exact_mod_cast h0
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * b * c) (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hΔ; rw [← hs]; ring
  set l1 : ℂ := (a + d + s) / 2 with hl1
  set l2 : ℂ := (a + d - s) / 2 with hl2
  have e1 : l1 ^ 2 - (a + d) * l1 + (a * d - b * c) = 0 := by
    rw [hl1]; linear_combination (1 / 4 : ℂ) * hs
  have e2 : l2 ^ 2 - (a + d) * l2 + (a * d - b * c) = 0 := by
    rw [hl2]; linear_combination (1 / 4 : ℂ) * hs
  have hA : ∀ i j, toC A i j = !![a, b; c, d] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [toC_apply, ha, hb, hc, hd]
  by_cases hb0 : b = 0
  · by_cases hc0 : c = 0
    · refine diag_of_eigvec A 1 ![a, d] (by simp) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hA, Matrix.diagonal, hb0, hc0]
    · refine diag_of_eigvec A !![l1 - d, l2 - d; c, c] ![l1, l2] ?_ ?_
      · rw [Matrix.det_fin_two_of]
        intro h0; apply hs0
        have : c * (l1 - l2) = 0 := by linear_combination h0
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd h1 hc0
        · linear_combination h1
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hA, Matrix.diagonal, hb0]
        · linear_combination -e1 - c * hb0
        · linear_combination -e2 - c * hb0
        · ring
        · ring
  · refine diag_of_eigvec A !![b, b; l1 - a, l2 - a] ![l1, l2] ?_ ?_
    · rw [Matrix.det_fin_two_of]
      intro h0; apply hs0
      have : b * (l2 - l1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hb0
      · linear_combination -h1
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hA, Matrix.diagonal]
      · ring
      · ring
      · linear_combination -e1
      · linear_combination -e2

theorem nondiag_imp_repeated (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsDiagonalizableC A → HasRepeatedEigenvalue A := by
  intro hA
  rw [repeated_iff_disc]
  by_contra h
  exact hA (diag_of_disc_ne A h)

theorem toC_scalar (α : ℤ) :
    toC (Matrix.scalar (Fin 2) α) = Matrix.diagonal (fun _ => (α : ℂ)) := by
  ext i j; rw [toC_apply, Matrix.scalar_apply]; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

theorem scalar_isDiag (α : ℤ) : IsDiagonalizableC (Matrix.scalar (Fin 2) α) :=
  ⟨1, isUnit_one, fun _ => (α : ℂ), by rw [toC_scalar, inv_one, Matrix.one_mul, Matrix.mul_one]⟩

theorem repeated_diag_iff_scalar_arch (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : HasRepeatedEigenvalue A) :
    IsDiagonalizableC A ↔ ∃ α : ℤ, A = Matrix.scalar (Fin 2) α := by
  constructor
  · rintro ⟨P, hP, e, hD⟩
    have hdisc := (repeated_iff_disc A).mp hA
    have hdisc' : (((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 : ℤ) : ℂ) = 0 := by
      exact_mod_cast hdisc
    rw [disc_cast] at hdisc'
    have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hu
    have hPinv' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hu
    have htr : (Matrix.diagonal e).trace = (toC A).trace := by
      rw [← hD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
    have hdet : (Matrix.diagonal e).det = (toC A).det := by
      rw [← hD, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
        ← Matrix.det_mul, hPinv, Matrix.det_one, one_mul]
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdet
    simp only [toC_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide :
      (0 : Fin 2) ≠ 1), Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero,
      sub_zero] at htr hdet
    have he : (e 0 - e 1) ^ 2 = 0 := by
      linear_combination hdisc' + (e 0 + e 1 + (A 0 0 : ℂ) + A 1 1) * htr - 4 * hdet
    have he' : e 1 = e 0 := (sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp he)).symm
    have hDs : Matrix.diagonal e = e 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, he']
    have h1 : P * toC A = Matrix.diagonal e * P := by
      rw [← hD, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    have h2 : toC A = Matrix.diagonal e := by
      have : toC A = P⁻¹ * (P * toC A) := by rw [← Matrix.mul_assoc, hPinv, Matrix.one_mul]
      rw [this, h1, hDs, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hPinv]
    have h01 : A 0 1 = 0 := by
      have := congrFun (congrFun h2 0) 1
      rw [toC_apply, hDs] at this; simpa using this
    have h10 : A 1 0 = 0 := by
      have := congrFun (congrFun h2 1) 0
      rw [toC_apply, hDs] at this; simpa using this
    have h00 : A 0 0 = A 1 1 := by
      have a0 := congrFun (congrFun h2 0) 0
      have a1 := congrFun (congrFun h2 1) 1
      rw [toC_apply, hDs] at a0 a1
      simp at a0 a1
      exact_mod_cast a0.trans a1.symm
    refine ⟨A 0 0, ?_⟩
    rw [Matrix.scalar_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01, h10, h00]
  · rintro ⟨α, rfl⟩
    exact scalar_isDiag α

/-- The box `M_n(ℤ; H)` as a finset. -/
noncomputable def boxF (n H : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(H : ℤ)) H

theorem mem_boxF {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : A ∈ boxF n H ↔ InBox H A := by
  simp only [boxF, InBox, abs_le]
  exact Fintype.mem_piFinset.trans
    (forall_congr' fun i => Fintype.mem_piFinset.trans (forall_congr' fun j => Finset.mem_Icc))

theorem card_box {n : ℕ} (H : ℕ) (P : Matrix (Fin n) (Fin n) ℤ → Prop) [DecidablePred P] :
    Nat.card {A // InBox H A ∧ P A} = ((boxF n H).filter P).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun A => by
    rw [Finset.mem_filter, mem_boxF]))

theorem scalar_repeated (α : ℤ) : HasRepeatedEigenvalue (Matrix.scalar (Fin 2) α) := by
  rw [repeated_iff_disc, Matrix.scalar_apply]
  simp [Matrix.diagonal]

theorem R2_eq_N2 (H : ℕ) : R 2 H = N 2 H + 2 * H + 1 := by
  classical
  unfold R N
  rw [card_box, card_box]
  have hsplit : (boxF 2 H).filter (fun A => HasRepeatedEigenvalue A)
      = (boxF 2 H).filter (fun A => ¬ IsDiagonalizableC A)
        ∪ (boxF 2 H).filter (fun A => ∃ α : ℤ, A = Matrix.scalar (Fin 2) α) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hb, hr⟩
      by_cases hd : IsDiagonalizableC A
      · exact Or.inr ⟨hb, (repeated_diag_iff_scalar_arch A hr).mp hd⟩
      · exact Or.inl ⟨hb, hd⟩
    · rintro (⟨hb, hd⟩ | ⟨hb, α, rfl⟩)
      · exact ⟨hb, nondiag_imp_repeated A hd⟩
      · exact ⟨hb, scalar_repeated α⟩
  have hdisj : Disjoint ((boxF 2 H).filter (fun A => ¬ IsDiagonalizableC A))
      ((boxF 2 H).filter (fun A => ∃ α : ℤ, A = Matrix.scalar (Fin 2) α)) := by
    rw [Finset.disjoint_filter]
    rintro A - hd ⟨α, rfl⟩
    exact hd (scalar_isDiag α)
  have hsc : (boxF 2 H).filter (fun A => ∃ α : ℤ, A = Matrix.scalar (Fin 2) α)
      = (Finset.Icc (-(H : ℤ)) H).image (fun α => Matrix.scalar (Fin 2) α) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, mem_boxF]
    constructor
    · rintro ⟨hb, α, rfl⟩
      have h0 := hb 0 0
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, abs_le] at h0
      exact ⟨α, h0, rfl⟩
    · rintro ⟨α, hα, rfl⟩
      refine ⟨fun i j => ?_, α, rfl⟩
      rw [Matrix.scalar_apply]
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq, abs_le]; exact hα
      · rw [Matrix.diagonal_apply_ne _ hij, abs_zero]; exact Int.natCast_nonneg H
  have hinj : Function.Injective (fun α : ℤ => Matrix.scalar (Fin 2) α) := by
    intro x y hxy
    simp only [Matrix.scalar_apply] at hxy
    have := congrFun (congrFun hxy 0) 0
    rwa [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at this
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hsc, Finset.card_image_of_injective _ hinj,
    Int.card_Icc]
  omega

theorem isRoot_iff (A : Matrix (Fin 2) (Fin 2) ℤ) (α : ℤ) :
    A.charpoly.IsRoot α ↔ (Matrix.scalar (Fin 2) α - A).det = 0 := by
  rw [IsRoot.def, Matrix.eval_charpoly]

theorem abs_add_scalar_le (B : Matrix (Fin 2) (Fin 2) ℤ) (α : ℤ) (i j : Fin 2) :
    |(B + Matrix.scalar (Fin 2) α) i j| ≤ |B i j| + |α| := by
  rw [Matrix.add_apply, Matrix.scalar_apply]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq]; exact abs_add_le _ _
  · rw [Matrix.diagonal_apply_ne _ hij, add_zero]; exact le_add_of_nonneg_right (abs_nonneg α)

theorem squeeze (H : ℕ) (α : ℤ) (h : α.natAbs < H) :
    P2 (H - α.natAbs) 0 ≤ P2 H α ∧ P2 H α ≤ P2 (H + α.natAbs) 0 := by
  classical
  unfold P2
  rw [card_box, card_box, card_box]
  have hα : |α| = (α.natAbs : ℤ) := Int.abs_eq_natAbs α
  constructor
  · refine Finset.card_le_card_of_injOn (fun B => B + Matrix.scalar (Fin 2) α) ?_ ?_
    · intro B hB
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_boxF] at hB ⊢
      refine ⟨fun i j => ?_, ?_⟩
      · have := abs_add_scalar_le B α i j
        have hb := hB.1 i j
        push_cast [Nat.cast_sub h.le] at hb
        omega
      · rw [isRoot_iff] at hB ⊢
        have := hB.2
        rw [map_zero, zero_sub] at this
        rw [show Matrix.scalar (Fin 2) α - (B + Matrix.scalar (Fin 2) α) = -B by abel]
        exact this
    · intro x _ y _ hxy
      exact add_right_cancel hxy
  · refine Finset.card_le_card_of_injOn (fun A => A - Matrix.scalar (Fin 2) α) ?_ ?_
    · intro A hA
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_boxF] at hA ⊢
      refine ⟨fun i j => ?_, ?_⟩
      · have := abs_add_scalar_le A (-α) i j
        rw [map_neg, ← sub_eq_add_neg, abs_neg] at this
        have ha := hA.1 i j
        push_cast
        omega
      · rw [isRoot_iff] at hA ⊢
        rw [map_zero, zero_sub, neg_sub]
        exact hA.2
    · intro x _ y _ hxy
      exact sub_left_injective hxy

theorem M_of_le (K H : ℕ) (h : H ≤ K) : M K H = M H H := by
  unfold M
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, he⟩
    refine ⟨⟨⟨h1, ?_⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, he⟩
    by_contra hc
    replace hc := Nat.lt_of_not_le hc
    have : H * H < x.1 ^ 2 := by nlinarith
    have : x.2.1 * x.2.2 ≤ H * H := Nat.mul_le_mul h4 h6
    omega
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, he⟩
    exact ⟨⟨⟨h1, h2.trans h⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, he⟩

theorem M_eq_sum_tauH (K H : ℕ) : M K H = ∑ n ∈ Finset.Icc 1 K, tauH H (n ^ 2) := by
  unfold M tauH
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [eq_comm]

theorem block_nondiag (α p q r : ℤ) (hpq : p * q = r ^ 2) (hr : 0 < r) :
    ¬ IsDiagonalizableC (Matrix.scalar (Fin 2) α + !![-r, p; -q, r]) := by
  have hrep : HasRepeatedEigenvalue (Matrix.scalar (Fin 2) α + !![-r, p; -q, r]) := by
    rw [repeated_iff_disc, Matrix.scalar_apply]
    simp [Matrix.diagonal]
    linear_combination (-4 : ℤ) * hpq
  rw [repeated_diag_iff_scalar_arch _ hrep]
  rintro ⟨β, hβ⟩
  simp only [Matrix.scalar_apply] at hβ
  have h0 := congrFun (congrFun hβ 0) 0
  have h1 := congrFun (congrFun hβ 1) 1
  simp [Matrix.diagonal] at h0 h1
  omega

theorem sq_X_sub_C_int (l : ℤ) : (X - C l) ^ 2 = X ^ 2 - C (2 * l) * X + C (l ^ 2) := by
  simp only [map_mul, map_pow, map_ofNat]; ring

theorem SL2_charpoly (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1)
    (hA : ¬ IsDiagonalizableC A) :
    A.charpoly = (X - C 1) ^ 2 ∨ A.charpoly = (X - C (-1)) ^ 2 := by
  have hd := (repeated_iff_disc A).mp (nondiag_imp_repeated A hA)
  rw [Matrix.det_fin_two] at hdet
  have ht : (A 0 0 + A 1 1 - 2) * (A 0 0 + A 1 1 + 2) = 0 := by
    linear_combination hd + 4 * hdet
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hdet,
    sq_X_sub_C_int, sq_X_sub_C_int]
  rcases mul_eq_zero.mp ht with h | h
  · left; rw [show A 0 0 + A 1 1 = 2 * 1 by linear_combination h, one_pow]
  · right; rw [show A 0 0 + A 1 1 = 2 * (-1) by linear_combination h, neg_one_sq]

theorem nondiag_iff (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsDiagonalizableC A ↔ (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 = 0 ∧
      ¬ (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1) := by
  constructor
  · intro hA
    refine ⟨(repeated_iff_disc A).mp (nondiag_imp_repeated A hA), ?_⟩
    rintro ⟨h01, h10, h00⟩
    apply hA
    have : A = Matrix.scalar (Fin 2) (A 0 0) := by
      rw [Matrix.scalar_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01, h10, h00]
    rw [this]; exact scalar_isDiag _
  · rintro ⟨hd, hns⟩ hA
    have hrep := (repeated_iff_disc A).mpr hd
    obtain ⟨α, hα⟩ := (repeated_diag_iff_scalar_arch A hrep).mp hA
    apply hns
    simp only [Matrix.scalar_apply] at hα
    rw [hα]; simp [Matrix.diagonal]

/-- The explicit `2 × 2` matrix with entries `t`. -/
def toMat (t : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![t.1, t.2.1; t.2.2.1, t.2.2.2]

theorem toMat_inj : Function.Injective toMat := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 0
  have h3 := congrFun (congrFun h 1) 1
  simp [toMat] at h0 h1 h2 h3
  simp [h0, h1, h2, h3]

theorem boxF_one : boxF 2 1 = ((({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ) ×ˢ
    ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ))).image toMat := by
  have hS : ∀ x : ℤ, x ∈ ({-1, 0, 1} : Finset ℤ) ↔ |x| ≤ 1 := by
    intro x; simp only [Finset.mem_insert, Finset.mem_singleton, abs_le]; omega
  ext A
  simp only [mem_boxF, Finset.mem_image, Finset.mem_product, hS]
  constructor
  · intro hA
    refine ⟨(A 0 0, A 0 1, A 1 0, A 1 1), ⟨hA 0 0, hA 0 1, hA 1 0, hA 1 1⟩, ?_⟩
    rw [toMat]; exact (Matrix.eta_fin_two A).symm
  · rintro ⟨⟨a, b, c, d⟩, ⟨ha, hb, hc, hd⟩, rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simpa [toMat]

theorem N2_R2_one : N 2 1 = 16 ∧ R 2 1 = 19 := by
  classical
  have hN : N 2 1 = 16 := by
    unfold N
    rw [card_box, Finset.filter_congr (fun A _ => nondiag_iff A), boxF_one, Finset.filter_image,
      Finset.card_image_of_injective _ toMat_inj]
    simp only [toMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    decide
  refine ⟨hN, ?_⟩
  rw [R2_eq_N2, hN]

theorem sum_p_eq (H : ℕ) :
    ∑ x ∈ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
        (fun x => x.1 ^ 2 = x.2.1 * x.2.2), x.1
      = ∑ p ∈ Finset.Icc 1 H, p * tauH H (p ^ 2) := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  unfold tauH
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases h : p ^ 2 = y.1 * y.2
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem tauH_eq_card_divisors (H n : ℕ) (hn : 0 < n) (hnH : n ≤ H) :
    tauH H n = n.divisors.card := by
  unfold tauH
  rw [← Finset.card_map ⟨fun d => (d, n / d), fun _ _ => congr_arg Prod.fst⟩,
    Nat.map_div_right_divisors]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨-, h⟩; exact ⟨h, hn.ne'⟩
  · rintro ⟨h, -⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
    have ha' : a ≤ n := by rw [← h]; exact Nat.le_mul_of_pos_right a hb
    have hb' : b ≤ n := by rw [← h]; exact Nat.le_mul_of_pos_left b ha
    exact ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩, h⟩

theorem M_small (K H : ℕ) (h : K ^ 2 < H) :
    M K H = ∑ k ∈ Finset.Icc 1 K, (k ^ 2).divisors.card := by
  rw [M_eq_sum_tauH]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Icc] at hk
  apply tauH_eq_card_divisors
  · exact pow_pos (by omega) 2
  · have : k ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hk.2 2
    omega

end AfifurrahmanWicaksono2026

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open AfifurrahmanWicaksono2026 in
theorem solution (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : HasRepeatedEigenvalue A) :
    IsDiagonalizableC A ↔ ∃ α : ℤ, A = Matrix.scalar (Fin 2) α := by
  apply AfifurrahmanWicaksono2026.repeated_diag_iff_scalar_arch <;> assumption
