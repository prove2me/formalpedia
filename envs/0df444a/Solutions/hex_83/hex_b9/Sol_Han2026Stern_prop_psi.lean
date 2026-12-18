-- Prove2me | solution 1 for Han2026Stern.prop_psi
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:06:00.829279+00:00
-- url     : https://prove2.me/submissions/76e05168-57d1-46fb-8777-252324926277

import Theorems.hex_21.hex_72.Thm_Han2026Stern_psi_spec
import Theorems.hex_28.hex_a3.Thm_Han2026Stern_stern_rec

open Han2026Stern PowerSeries Finset

section
variable {R : Type} [CommRing R]

private noncomputable def toe (F : PowerSeries R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.val ≤ i.val then coeff (i.val - j.val) F else 0

private theorem toe_det {F : PowerSeries R} (hf : coeff 0 F = 1) (n : ℕ) :
    (toe F n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [toe, hf]
  · intro i j hij
    exact if_neg (not_le_of_gt (show i.val < j.val from hij))

private theorem toe_sum {n : ℕ} (F : PowerSeries R) (i : Fin n) (b : ℕ → R) :
    (∑ k, toe F n i k * b k.val) = ∑ k ∈ range (i.val + 1), coeff (i.val - k) F * b k := by
  unfold toe
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k ≤ i.val then coeff (i.val - k) F else 0) * b k)]
  rw [← sum_subset (s₁ := range (i.val + 1)) (range_mono i.isLt)]
  · exact sum_congr rfl fun k hk => by rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hk))]
  · intro k _ hk
    rw [if_neg (by simp at hk; omega), zero_mul]

private theorem toe_first {n : ℕ} (F G : PowerSeries R) (i : Fin n) :
    (∑ k, toe G n i k * coeff k.val F) = coeff i.val (F * G) := by
  rw [toe_sum G i (fun j => coeff j F), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun k _ => mul_comm _ _

private theorem split_conv {F G : PowerSeries R} (h : F * G = 1) (i j : ℕ) :
    (∑ k ∈ range (i + 1), coeff (i - k) G * coeff (k + (j + 1)) F) =
    -(∑ k ∈ range (j + 1), coeff (j - k) F * coeff (i + 1 + k) G) := by
  have hh := congrArg (coeff (i + 1 + j)) (show G * F = 1 by rw [mul_comm, h])
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one, if_neg (by omega),
    show (i + 1 + j).succ = i + 1 + (j + 1) by omega, sum_range_add] at hh
  apply eq_neg_of_add_eq_zero_left
  refine Eq.trans ?_ hh
  congr 1
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    dsimp
    rw [show i - (i - k) = k by omega, show i + 1 + j - k = i - k + (j + 1) by omega]
  · refine sum_congr rfl fun k hk => ?_
    dsimp
    rw [mul_comm, show i + 1 + j - (i + 1 + k) = j - k by omega]

private noncomputable def hm (F : PowerSeries R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => coeff (i.val + j.val) F

private theorem tail_det {n : ℕ} {F G : PowerSeries R} (hf : coeff 0 F = 1) (h : F * G = 1)
    (d : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (ha : ∀ i j, A i j = ∑ k ∈ range (i.val + d + 1),
      coeff (i.val + d - k) G * coeff (k + (j.val + 1)) F) :
    A.det = (Matrix.of fun i j : Fin n => -coeff (i.val + j.val + (d + 1)) G).det := by
  let B := Matrix.of fun i j : Fin n => -coeff (i.val + j.val + (d + 1)) G
  have he : A = B * (toe F n).transpose := by
    ext i j
    rw [ha, split_conv h, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, B, Matrix.of_apply, neg_mul, sum_neg_distrib]
    congr 1
    simp_rw [mul_comm (coeff (_ + _ + _) G)]
    rw [toe_sum F j (fun k => coeff (i.val + k + (d + 1)) G)]
    exact sum_congr rfl fun k _ => by rw [show i.val + d + 1 + k = i.val + k + (d + 1) by omega]
  rw [he, Matrix.det_mul, Matrix.det_transpose, toe_det hf, mul_one]

private theorem shift_det {F G : PowerSeries R} (hf : coeff 0 F = 1) (hg : coeff 0 G = 1)
    (h : F * G = 1) (n : ℕ) :
    (hm (X * F) (n + 2)).det =
      -(Matrix.of fun i j : Fin n => -coeff (i.val + j.val + 3) G).det := by
  let A := toe G (n + 2) * hm (X * F) (n + 2)
  have col0 (i : Fin (n + 2)) : A i 0 = if i = (0 : Fin (n + 1)).succ then 1 else 0 := by
    simp only [A, Matrix.mul_apply, hm, Matrix.of_apply, Fin.val_zero, add_zero]
    rw [toe_first, mul_assoc, h, mul_one, coeff_X]
    simp [Fin.ext_iff]
  have col1 (i : Fin (n + 2)) : A i (0 : Fin (n + 1)).succ = if i = 0 then 1 else 0 := by
    simp only [A, Matrix.mul_apply, hm, Matrix.of_apply, Fin.val_succ, Fin.val_zero,
      coeff_succ_X_mul]
    rw [toe_first, h, coeff_one]
    simp only [Fin.val_eq_zero_iff]
  have hA : (hm (X * F) (n + 2)).det = A.det := by
    rw [show A = _ from rfl, Matrix.det_mul, toe_det hg, one_mul]
  rw [hA, Matrix.det_succ_column_zero]
  simp only [col0, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    if_true, Fin.val_succ, Fin.val_zero, zero_add, pow_one, neg_one_mul]
  rw [Matrix.det_succ_column_zero]
  simp only [Matrix.submatrix_apply, col1, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.val_succ, Fin.val_zero]
  rw [sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have ht := tail_det hf h 2 (A.submatrix (fun i : Fin n => i.succ.succ)
      (fun i : Fin n => i.succ.succ)) (by
      intro i j
      simp only [Matrix.submatrix_apply, A, Matrix.mul_apply, hm, Matrix.of_apply,
        Fin.val_succ, ← Nat.add_assoc, coeff_succ_X_mul]
      exact toe_sum G i.succ.succ (fun k => coeff (k + (j.val + 1)) F))
    simpa [Matrix.submatrix_submatrix, Function.comp_def, Fin.succAbove] using congrArg Neg.neg ht
  · intro i _ hi
    have hn : i.val ≠ 0 := by simpa using hi
    simp [show ¬i.val < 0 + 1 by omega]
  · simp

end

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    hankel stern n = (-1) ^ (n - 1) * 2 ^ (n - 2) * hankel psi (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS (i : ℕ) : coeff i (X * G) = stern i := by
    cases i with
    | zero => simp [stern_rec.1]
    | succ i => rw [coeff_succ_X_mul, G, coeff_mk]
  have hf : coeff 0 G = 1 := by rw [G, coeff_mk]; exact stern_rec.2.1
  have hg : coeff 0 (invOfUnit G 1) = 1 := by simp
  have h := shift_det hf hg (mul_invOfUnit G 1 stern_rec.2.1) m
  have hc (i : ℕ) : -coeff (i + 3) (invOfUnit G 1) = (-2) * psi i := by
    rw [psi_spec, mul_assoc, two_mul]
    simp [coeff_one, coeff_X, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
    ring
  let P := Matrix.of fun i j : Fin m => psi (i.val + j.val)
  have hP : (Matrix.of fun i j : Fin m => -coeff (i.val + j.val + 3) (invOfUnit G 1)) =
      (-2 : ℤ) • P := by ext; simp [hc, P]
  rw [hP, Matrix.det_smul, Fintype.card_fin] at h
  simp only [hm, hS] at h
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, pow_succ, hankel]
  rw [h, show (-2 : ℤ) = (-1) * 2 by norm_num, mul_pow]
  dsimp [P]
  ring_nf
  rfl
