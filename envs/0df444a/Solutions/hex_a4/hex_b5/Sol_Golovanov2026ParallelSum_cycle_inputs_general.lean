-- Prove2me | solution 1 for Golovanov2026ParallelSum.cycle_inputs_general
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T14:14:25.801911+00:00
-- url     : https://prove2.me/submissions/2f913140-2755-4475-804c-9aaab6043b49

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
namespace Golovanov2026ParallelSum
open Matrix

noncomputable def Nmat (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

noncomputable def Cmat (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
      if (i.val = m - 1 ∧ j.val = 0) ∨ (j.val = i.val + 1 ∧ j.val ≤ m - 2) then 1 else 0

noncomputable def Qmat (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if i.val = j.val + 1 ∧ i.val ≤ m - 2 then (1/2 : ℂ)
    else if i.val = 0 ∧ j.val = m - 1 then 1
    else if i.val = m - 1 ∧ j.val = m - 2 then 1
    else 0

lemma Nmat_apply (m : ℕ) (i j : Fin m) :
    Nmat m i j = if j.val = i.val + 1 then (1:ℂ) else 0 := by
  simp [Nmat]

lemma Cmat_apply (m : ℕ) (i j : Fin m) :
    Cmat m i j =
      if (i.val = m - 1 ∧ j.val = 0) ∨ (j.val = i.val + 1 ∧ j.val ≤ m - 2) then (1:ℂ) else 0 := by
  simp [Cmat]

lemma Qmat_apply (m : ℕ) (i j : Fin m) :
    Qmat m i j = (if i.val = j.val + 1 ∧ i.val ≤ m - 2 then (1/2 : ℂ)
    else if i.val = 0 ∧ j.val = m - 1 then 1
    else if i.val = m - 1 ∧ j.val = m - 2 then 1
    else 0) := by simp [Qmat]

lemma P_apply_of_val_zero (m : ℕ) (j : Fin m) (hj : j.val = 0) (k : Fin m) :
    (Nmat m + Cmat m) k j = if k.val = m - 1 then (1:ℂ) else 0 := by
  rw [Matrix.add_apply, Nmat_apply, Cmat_apply]
  have hk : ¬ j.val = k.val + 1 := by omega
  by_cases h : k.val = m - 1
  · have hcond : (k.val = m - 1 ∧ j.val = 0) ∨ (j.val = k.val + 1 ∧ j.val ≤ m - 2) :=
      Or.inl ⟨h, hj⟩
    rw [if_neg hk, if_pos hcond, if_pos h]
    norm_num
  · have hcond : ¬ ((k.val = m - 1 ∧ j.val = 0) ∨ (j.val = k.val + 1 ∧ j.val ≤ m - 2)) := by
      rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact h h1
      · omega
    rw [if_neg hk, if_neg hcond, if_neg h]
    norm_num

lemma P_apply_of_val_pos (m : ℕ) (j : Fin m) (hj : 0 < j.val) (k : Fin m) :
    (Nmat m + Cmat m) k j =
      if j.val = k.val + 1 then (if j.val ≤ m - 2 then (2:ℂ) else 1) else 0 := by
  rw [Matrix.add_apply, Nmat_apply, Cmat_apply]
  by_cases hkj : j.val = k.val + 1
  · by_cases hle : j.val ≤ m - 2
    · have hcond : (k.val = m - 1 ∧ j.val = 0) ∨ (j.val = k.val + 1 ∧ j.val ≤ m - 2) :=
        Or.inr ⟨hkj, hle⟩
      rw [if_pos hkj, if_pos hcond, if_pos hkj, if_pos hle]
      norm_num
    · have hcond : ¬ ((k.val = m - 1 ∧ j.val = 0) ∨ (j.val = k.val + 1 ∧ j.val ≤ m - 2)) := by
        rintro (⟨_, h1⟩ | ⟨_, h2⟩)
        · omega
        · exact hle h2
      rw [if_pos hkj, if_neg hcond, if_pos hkj, if_neg hle]
      norm_num
  · have hcond : ¬ ((k.val = m - 1 ∧ j.val = 0) ∨ (j.val = k.val + 1 ∧ j.val ≤ m - 2)) := by
      rintro (⟨_, h1⟩ | ⟨h2, _⟩)
      · omega
      · exact hkj h2
    rw [if_neg hkj, if_neg hcond, if_neg hkj]
    norm_num

lemma Qmat_mul_P (m : ℕ) (hm : 2 ≤ m) :
    Qmat m * (Nmat m + Cmat m) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hjeq : j = (⟨0, by omega⟩ : Fin m) := Fin.ext (by simpa using hj0)
    rw [hjeq]
    have hP : ∀ k : Fin m, (Nmat m + Cmat m) k (⟨0, by omega⟩ : Fin m) =
        if k.val = m - 1 then (1:ℂ) else 0 := by
      intro k; exact P_apply_of_val_zero m (⟨0, by omega⟩ : Fin m) rfl k
    rw [Finset.sum_congr rfl (fun k _ => by rw [hP k])]
    let k0 : Fin m := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · have hQ : Qmat m i k0 = if i.val = 0 then (1:ℂ) else 0 := by
        have hA1 : ¬ (i.val = k0.val + 1 ∧ i.val ≤ m - 2) := by simp [k0]; omega
        have hA3 : ¬ (i.val = m - 1 ∧ k0.val = m - 2) := by simp [k0]; omega
        rw [Qmat_apply, if_neg hA1]
        by_cases hi0 : i.val = 0
        · rw [if_pos ⟨hi0, by simp [k0]⟩, if_pos hi0]
        · have hA2 : ¬ (i.val = 0 ∧ k0.val = m - 1) := by
            rintro ⟨h, _⟩; exact hi0 h
          rw [if_neg hA2, if_neg hA3, if_neg hi0]
      rw [hQ, Matrix.one_apply]
      by_cases hi0 : i.val = 0
      · have hieq : i = (⟨0, by omega⟩ : Fin m) := Fin.ext (by simpa using hi0)
        rw [if_pos hi0, if_pos hieq]
        simp [k0]
      · have hieq : ¬ i = (⟨0, by omega⟩ : Fin m) := by
          intro h; exact hi0 (by simpa using congrArg Fin.val h)
        rw [if_neg hi0, if_neg hieq]
        simp [k0]
    · intro b _ hb
      by_cases hbm : b.val = m - 1
      · exfalso; apply hb; ext; simp [k0, hbm]
      · simp [hbm]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · have hP : ∀ k : Fin m, (Nmat m + Cmat m) k j =
        if j.val = k.val + 1 then (if j.val ≤ m - 2 then (2:ℂ) else 1) else 0 := by
      intro k; exact P_apply_of_val_pos m j hjpos k
    rw [Finset.sum_congr rfl (fun k _ => by rw [hP k])]
    let k0 : Fin m := ⟨j.val - 1, by omega⟩
    have hk0 : j.val = k0.val + 1 := by simp [k0]; omega
    rw [Finset.sum_eq_single k0]
    · rw [if_pos hk0]
      by_cases hij : i = j
      · subst i
        by_cases hle : j.val ≤ m - 2
        · have hQ : Qmat m j k0 = (1/2 : ℂ) := by
            rw [Qmat_apply, if_pos ⟨hk0, hle⟩]
          rw [hQ]
          simp [hle]
        · have hjm : j.val = m - 1 := by omega
          have hk0m : k0.val = m - 2 := by simp [k0]; omega
          have hA1 : ¬ (j.val = k0.val + 1 ∧ j.val ≤ m - 2) := by omega
          have hA2 : ¬ (j.val = 0 ∧ k0.val = m - 1) := by omega
          have hQ : Qmat m j k0 = (1:ℂ) := by
            rw [Qmat_apply, if_neg hA1, if_neg hA2, if_pos ⟨hjm, hk0m⟩]
          rw [hQ]
          simp [hle]
      · have hne : i.val ≠ j.val := by
          intro h; exact hij (Fin.ext h)
        have hQ : Qmat m i k0 = 0 := by
          have hA1 : ¬ (i.val = k0.val + 1 ∧ i.val ≤ m - 2) := by
            intro h; exact hne (by omega)
          have hA2 : ¬ (i.val = 0 ∧ k0.val = m - 1) := by omega
          have hA3 : ¬ (i.val = m - 1 ∧ k0.val = m - 2) := by
            intro h; exact hne (by omega)
          rw [Qmat_apply, if_neg hA1, if_neg hA2, if_neg hA3]
        rw [hQ]
        simp [hij]
    · intro b _ hb
      by_cases hbj : j.val = b.val + 1
      · have : b = k0 := by ext; simp [k0]; omega
        exact absurd this hb
      · simp [hbj]
    · intro h; exact absurd (Finset.mem_univ k0) h

end Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum
open Matrix

lemma Nmat_pow_apply (m k : ℕ) (i j : Fin m) :
    (Nmat m ^ k) i j = if j.val = i.val + k then (1:ℂ) else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      by_cases hj : j.val = 0
      · have hzero : ∀ t : Fin m, Nmat m t j = 0 := by
          intro t
          rw [Nmat_apply]
          simp [hj]
        rw [Finset.sum_eq_zero (fun t _ => by rw [ih, hzero]; simp)]
        have : ¬ j.val = i.val + (k+1) := by omega
        simp [this]
      · obtain ⟨j', hj'⟩ : ∃ j' : ℕ, j' + 1 = j.val := ⟨j.val - 1, by omega⟩
        have hj'lt : j' < m := by omega
        let t : Fin m := ⟨j', hj'lt⟩
        have htval : t.val = j' := rfl
        have hNtj : Nmat m t j = 1 := by
          rw [Nmat_apply]; simp [htval, hj']
        have hother : ∀ s : Fin m, s ≠ t → Nmat m s j = 0 := by
          intro s hs
          rw [Nmat_apply]
          have hsv : s.val ≠ j' := by
            intro h; apply hs; ext; simpa [htval] using h
          by_cases hcase : j.val = s.val + 1
          · simp [hcase]
            omega
          · simp [hcase]
        rw [Finset.sum_eq_single t]
        · rw [ih, hNtj]
          by_cases h : j.val = i.val + (k+1)
          · have ht : t.val = i.val + k := by omega
            simp [h, ht]
          · have ht : ¬ t.val = i.val + k := by omega
            simp [h, ht]
        · intro s _ hs; rw [hother s hs, mul_zero]
        · intro h; exact absurd (Finset.mem_univ t) h

lemma Nmat_pow_self_eq_zero (m : ℕ) : Nmat m ^ m = 0 := by
  ext i j
  rw [Nmat_pow_apply, Matrix.zero_apply]
  have : ¬ j.val = i.val + m := by omega
  simp [this]

lemma Nmat_pow_pred_ne_zero (m : ℕ) (hm : 2 ≤ m) : Nmat m ^ (m - 1) ≠ 0 := by
  intro h
  have h0 : (Nmat m ^ (m - 1)) (⟨0, by omega⟩ : Fin m) (⟨m - 1, by omega⟩ : Fin m) = 0 := by
    rw [h]; simp
  rw [Nmat_pow_apply] at h0
  simp at h0

end Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum
open Matrix

noncomputable def Smat (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if i.val + 1 = j.val ∨ (i.val = m - 1 ∧ j.val = 0) then 1 else 0

noncomputable def Sinvmat (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val = m - 1) then 1 else 0

lemma Smat_apply (m : ℕ) (i j : Fin m) :
    Smat m i j = if i.val + 1 = j.val ∨ (i.val = m - 1 ∧ j.val = 0) then (1:ℂ) else 0 := by
  simp [Smat]

lemma Sinvmat_apply (m : ℕ) (i j : Fin m) :
    Sinvmat m i j = if i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val = m - 1) then (1:ℂ) else 0 := by
  simp [Sinvmat]

lemma Smat_mul_Sinvmat (m : ℕ) (hm : 2 ≤ m) : Smat m * Sinvmat m = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val = m - 1
  · have hS : ∀ k : Fin m, Smat m i k = if k.val = 0 then (1:ℂ) else 0 := by
      intro k
      rw [Smat_apply]
      by_cases hk0 : k.val = 0
      · rw [if_pos (Or.inr ⟨hi, hk0⟩), if_pos hk0]
      · have hcond : ¬ (i.val + 1 = k.val ∨ (i.val = m - 1 ∧ k.val = 0)) := by
          rintro (h | ⟨_, h0⟩)
          · omega
          · exact hk0 h0
        rw [if_neg hcond, if_neg hk0]
    rw [Finset.sum_congr rfl (fun k _ => by rw [hS k])]
    let k0 : Fin m := ⟨0, by omega⟩
    rw [Finset.sum_eq_single k0]
    · rw [if_pos (by simp [k0])]
      simp only [one_mul, Sinvmat_apply, Matrix.one_apply]
      split_ifs <;> simp_all [k0] <;> omega
    · intro b _ hb
      by_cases hb0 : b.val = 0
      · exfalso; apply hb; ext; simp [k0, hb0]
      · simp [hb0]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · have hS : ∀ k : Fin m, Smat m i k = if k.val = i.val + 1 then (1:ℂ) else 0 := by
      intro k
      rw [Smat_apply]
      by_cases hk : k.val = i.val + 1
      · rw [if_pos (Or.inl hk.symm), if_pos hk]
      · have hcond : ¬ (i.val + 1 = k.val ∨ (i.val = m - 1 ∧ k.val = 0)) := by
          rintro (h | ⟨h, _⟩)
          · omega
          · exact hi h
        rw [if_neg hcond, if_neg hk]
    rw [Finset.sum_congr rfl (fun k _ => by rw [hS k])]
    let k0 : Fin m := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · rw [if_pos (by simp [k0])]
      rw [Sinvmat_apply, Matrix.one_apply]
      simp only [one_mul]
      split_ifs <;> simp_all [k0] <;> omega
    · intro b _ hb
      by_cases hb1 : b.val = i.val + 1
      · exfalso; apply hb; ext; simp [k0, hb1]
      · simp [hb1]
    · intro h; exact absurd (Finset.mem_univ k0) h

lemma Sinvmat_mul_Smat (m : ℕ) (hm : 2 ≤ m) : Sinvmat m * Smat m = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · have hS : ∀ k : Fin m, Sinvmat m i k = if k.val = m - 1 then (1:ℂ) else 0 := by
      intro k
      rw [Sinvmat_apply]
      by_cases hk : k.val = m - 1
      · rw [if_pos (Or.inr ⟨hi0, hk⟩), if_pos hk]
      · have hcond : ¬ (i.val = k.val + 1 ∨ (i.val = 0 ∧ k.val = m - 1)) := by
          rintro (h | ⟨_, h0⟩)
          · omega
          · exact hk h0
        rw [if_neg hcond, if_neg hk]
    rw [Finset.sum_congr rfl (fun k _ => by rw [hS k])]
    let k0 : Fin m := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · rw [if_pos (by simp [k0])]
      rw [Smat_apply, Matrix.one_apply]
      simp only [one_mul]
      split_ifs <;> simp_all [k0] <;> omega
    · intro b _ hb
      by_cases hbm : b.val = m - 1
      · exfalso; apply hb; ext; simp [k0, hbm]
      · simp [hbm]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · obtain ⟨i', hi'⟩ : ∃ i' : ℕ, i' + 1 = i.val := ⟨i.val - 1, by omega⟩
    have hi'lt : i' < m := by omega
    have hS : ∀ k : Fin m, Sinvmat m i k = if k.val = i' then (1:ℂ) else 0 := by
      intro k
      rw [Sinvmat_apply]
      by_cases hk : k.val = i' 
      · rw [if_pos (Or.inl (by omega)), if_pos hk]
      · have hcond : ¬ (i.val = k.val + 1 ∨ (i.val = 0 ∧ k.val = m - 1)) := by
          rintro (h | ⟨h0, _⟩)
          · omega
          · exact hi0 h0
        rw [if_neg hcond, if_neg hk]
    rw [Finset.sum_congr rfl (fun k _ => by rw [hS k])]
    let k0 : Fin m := ⟨i', hi'lt⟩
    rw [Finset.sum_eq_single k0]
    · rw [if_pos (by simp [k0])]
      rw [Smat_apply, Matrix.one_apply]
      simp only [one_mul]
      split_ifs <;> simp_all [k0] <;> omega
    · intro b _ hb
      by_cases hb' : b.val = i'
      · exfalso; apply hb; ext; simp [k0, hb']
      · simp [hb']
    · intro h; exact absurd (Finset.mem_univ k0) h

end Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum
open Matrix

lemma Cmat_mul_Smat (m : ℕ) (hm : 2 ≤ m) : Cmat m * Smat m = Smat m * Nmat m := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hilast : i.val = m - 1
  · have hC : ∀ k : Fin m, Cmat m i k = if k.val = 0 then (1:ℂ) else 0 := by
      intro k
      rw [Cmat_apply]
      by_cases hk : k.val = 0
      · rw [if_pos (Or.inl ⟨hilast, hk⟩), if_pos hk]
      · have hcond : ¬ ((i.val = m - 1 ∧ k.val = 0) ∨ (k.val = i.val + 1 ∧ k.val ≤ m - 2)) := by
          rintro (⟨_, h0⟩ | ⟨h1, _⟩)
          · exact hk h0
          · omega
        rw [if_neg hcond, if_neg hk]
    have hS : ∀ k : Fin m, Smat m i k = if k.val = 0 then (1:ℂ) else 0 := by
      intro k
      rw [Smat_apply]
      by_cases hk : k.val = 0
      · rw [if_pos (Or.inr ⟨hilast, hk⟩), if_pos hk]
      · have hcond : ¬ (i.val + 1 = k.val ∨ (i.val = m - 1 ∧ k.val = 0)) := by
          rintro (h1 | ⟨_, h0⟩)
          · omega
          · exact hk h0
        rw [if_neg hcond, if_neg hk]
    simp only [hC, hS]
    let k0 : Fin m := ⟨0, by omega⟩
    rw [Finset.sum_eq_single k0]
    · rw [Finset.sum_eq_single k0]
      · simp only [k0, if_pos, one_mul]
        rw [Smat_apply, Nmat_apply]
        split_ifs <;> simp_all <;> omega
      · intro b _ hb
        by_cases hb0 : b.val = 0
        · exfalso; apply hb; ext; simp [k0, hb0]
        · simp [hb0]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · intro b _ hb
      by_cases hb0 : b.val = 0
      · exfalso; apply hb; ext; simp [k0, hb0]
      · simp [hb0]
    · intro h; exact absurd (Finset.mem_univ k0) h
  · by_cases him2 : i.val = m - 2
    · have hC : ∀ k : Fin m, Cmat m i k = 0 := by
        intro k
        rw [Cmat_apply]
        have hcond : ¬ ((i.val = m - 1 ∧ k.val = 0) ∨ (k.val = i.val + 1 ∧ k.val ≤ m - 2)) := by
          rintro (⟨h1, _⟩ | ⟨h2, h3⟩)
          · omega
          · omega
        rw [if_neg hcond]
      simp only [hC]
      rw [Finset.sum_eq_zero (fun k _ => by simp)]
      have hS : ∀ k : Fin m, Smat m i k = if k.val = m - 1 then (1:ℂ) else 0 := by
        intro k
        rw [Smat_apply]
        by_cases hk : k.val = m - 1
        · rw [if_pos (Or.inl (by omega)), if_pos hk]
        · have hcond : ¬ (i.val + 1 = k.val ∨ (i.val = m - 1 ∧ k.val = 0)) := by
            rintro (h1 | ⟨h1, _⟩)
            · omega
            · omega
          rw [if_neg hcond, if_neg hk]
      rw [Finset.sum_congr rfl (fun k _ => by rw [hS k])]
      let k0 : Fin m := ⟨m - 1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · simp only [k0, if_pos, one_mul]
        rw [Nmat_apply]
        have hjm : ¬ j.val = (⟨m - 1, by omega⟩ : Fin m).val + 1 := by
          simp
          omega
        rw [if_neg hjm]
      · intro b _ hb
        by_cases hbm : b.val = m - 1
        · exfalso; apply hb; ext; simp [k0, hbm]
        · simp [hbm]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · have hile : i.val ≤ m - 3 := by omega
      have hlt : i.val + 1 ≤ m - 2 := by omega
      have hC : ∀ k : Fin m, Cmat m i k = if k.val = i.val + 1 then (1:ℂ) else 0 := by
        intro k
        rw [Cmat_apply]
        by_cases hk : k.val = i.val + 1
        · rw [if_pos (Or.inr ⟨hk, by omega⟩), if_pos hk]
        · have hcond : ¬ ((i.val = m - 1 ∧ k.val = 0) ∨ (k.val = i.val + 1 ∧ k.val ≤ m - 2)) := by
            rintro (⟨h1, _⟩ | ⟨h2, _⟩)
            · omega
            · exact hk h2
          rw [if_neg hcond, if_neg hk]
      have hS : ∀ k : Fin m, Smat m i k = if k.val = i.val + 1 then (1:ℂ) else 0 := by
        intro k
        rw [Smat_apply]
        by_cases hk : k.val = i.val + 1
        · rw [if_pos (Or.inl hk.symm), if_pos hk]
        · have hcond : ¬ (i.val + 1 = k.val ∨ (i.val = m - 1 ∧ k.val = 0)) := by
            rintro (h1 | ⟨h1, _⟩)
            · omega
            · omega
          rw [if_neg hcond, if_neg hk]
      simp only [hC, hS]
      let k0 : Fin m := ⟨i.val + 1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · rw [Finset.sum_eq_single k0]
        · simp only [k0, if_pos, one_mul]
          rw [Smat_apply, Nmat_apply]
          split_ifs <;> simp_all <;> omega
        · intro b _ hb
          by_cases hb1 : b.val = i.val + 1
          · exfalso; apply hb; ext; simp [k0, hb1]
          · simp [hb1]
        · intro h; exact absurd (Finset.mem_univ k0) h
      · intro b _ hb
        by_cases hb1 : b.val = i.val + 1
        · exfalso; apply hb; ext; simp [k0, hb1]
        · simp [hb1]
      · intro h; exact absurd (Finset.mem_univ k0) h

end Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum
open Matrix

lemma Cmat_eq_conj (m : ℕ) (hm : 2 ≤ m) :
    Cmat m = Smat m * Nmat m * Sinvmat m := by
  calc Cmat m = Cmat m * 1 := (mul_one _).symm
    _ = Cmat m * (Smat m * Sinvmat m) := by rw [Smat_mul_Sinvmat m hm]
    _ = (Cmat m * Smat m) * Sinvmat m := by rw [mul_assoc]
    _ = (Smat m * Nmat m) * Sinvmat m := by rw [Cmat_mul_Smat m hm]

lemma Cmat_pow_eq (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    Cmat m ^ k = Smat m * Nmat m ^ k * Sinvmat m := by
  induction k with
  | zero => simp [Smat_mul_Sinvmat m hm]
  | succ k ih =>
      rw [pow_succ, ih, Cmat_eq_conj m hm]
      calc (Smat m * Nmat m ^ k * Sinvmat m) * (Smat m * Nmat m * Sinvmat m)
          = Smat m * Nmat m ^ k * (Sinvmat m * Smat m) * Nmat m * Sinvmat m := by
              simp only [Matrix.mul_assoc]
        _ = Smat m * Nmat m ^ k * Nmat m * Sinvmat m := by
              rw [Sinvmat_mul_Smat m hm, mul_one]
        _ = Smat m * (Nmat m ^ k * Nmat m) * Sinvmat m := by
              simp only [Matrix.mul_assoc]
        _ = Smat m * Nmat m ^ (k + 1) * Sinvmat m := by
              rw [← pow_succ]

lemma Cmat_pow_self_eq_zero (m : ℕ) (hm : 2 ≤ m) : Cmat m ^ m = 0 := by
  rw [Cmat_pow_eq m hm m, Nmat_pow_self_eq_zero]
  simp

lemma Smat_isUnit (m : ℕ) (hm : 2 ≤ m) : IsUnit (Smat m) :=
  isUnit_iff_exists.mpr ⟨Sinvmat m, Smat_mul_Sinvmat m hm, Sinvmat_mul_Smat m hm⟩

lemma Sinvmat_isUnit (m : ℕ) (hm : 2 ≤ m) : IsUnit (Sinvmat m) :=
  isUnit_iff_exists.mpr ⟨Smat m, Sinvmat_mul_Smat m hm, Smat_mul_Sinvmat m hm⟩

lemma Cmat_pow_pred_ne_zero (m : ℕ) (hm : 2 ≤ m) : Cmat m ^ (m - 1) ≠ 0 := by
  intro h
  have h' : Smat m * Nmat m ^ (m - 1) * Sinvmat m = 0 := by
    rwa [← Cmat_pow_eq m hm (m - 1)]
  have h1 : Smat m * Nmat m ^ (m - 1) = 0 :=
    (IsUnit.mul_left_eq_zero (Sinvmat_isUnit m hm)).mp (by simpa [Matrix.mul_assoc] using h')
  have h2 : Nmat m ^ (m - 1) = 0 :=
    (IsUnit.mul_right_eq_zero (Smat_isUnit m hm)).mp h1
  exact Nmat_pow_pred_ne_zero m hm h2

end Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum
open Matrix

noncomputable def dvec (m : ℕ) : Fin m → ℂ :=
  fun i => if i.val = m - 1 then 0 else if i.val = m - 2 then 1 else (1/2 : ℂ)

noncomputable def Tmat (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if j.val = i.val + 1 ∧ j.val ≤ m - 2 then (1/2 : ℂ) else 0

lemma Tmat_apply (m : ℕ) (i j : Fin m) :
    Tmat m i j = if j.val = i.val + 1 ∧ j.val ≤ m - 2 then (1/2 : ℂ) else 0 := by
  simp [Tmat]

lemma Nmat_mul_Qmat_eq_diagonal (m : ℕ) (hm : 2 ≤ m) :
    Nmat m * Qmat m = Matrix.diagonal (dvec m) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hilast : i.val = m - 1
  · have hN : ∀ t : Fin m, Nmat m i t = 0 := by
      intro t
      rw [Nmat_apply]
      have : ¬ t.val = i.val + 1 := by omega
      simp [this]
    rw [Finset.sum_eq_zero (fun t _ => by rw [hN t]; simp)]
    simp [dvec, hilast]
  · have hile : i.val ≤ m - 2 := by omega
    let t0 : Fin m := ⟨i.val + 1, by omega⟩
    have ht0 : t0.val = i.val + 1 := rfl
    have hNt0 : Nmat m i t0 = 1 := by
      rw [Nmat_apply]; simp [ht0]
    have hNother : ∀ s : Fin m, s ≠ t0 → Nmat m i s = 0 := by
      intro s hs
      rw [Nmat_apply]
      have hsv : s.val ≠ i.val + 1 := by
        intro h; apply hs; ext; simpa [ht0] using h
      simp [hsv]
    rw [Finset.sum_eq_single t0]
    · rw [hNt0, one_mul]
      by_cases him2 : i.val = m - 2
      · have hQ : Qmat m t0 k = if k.val = i.val then (1:ℂ) else 0 := by
          rw [Qmat_apply]
          split_ifs <;> simp_all [t0, dvec, hilast, him2] <;> omega
        rw [hQ]
        have hd : dvec m i = (1:ℂ) := by
          simp [dvec, hilast, him2]
          omega
        rw [hd]
        by_cases hik : i = k
        · have hk : k.val = i.val := by rw [hik]
          rw [if_pos hk, if_pos hik]
        · have hk : ¬ k.val = i.val := by
            intro h; exact hik (Fin.ext h.symm)
          rw [if_neg hk, if_neg hik]
      · have hile3 : i.val ≤ m - 3 := by omega
        have hQ : Qmat m t0 k = if k.val = i.val then (1/2:ℂ) else 0 := by
          rw [Qmat_apply]
          split_ifs <;> simp_all [t0, dvec, hilast, him2] <;> omega
        rw [hQ]
        have hd : dvec m i = (1/2:ℂ) := by simp [dvec, hilast, him2]
        rw [hd]
        by_cases hik : i = k
        · have hk : k.val = i.val := by rw [hik]
          rw [if_pos hk, if_pos hik]
        · have hk : ¬ k.val = i.val := by
            intro h; exact hik (Fin.ext h.symm)
          rw [if_neg hk, if_neg hik]
    · intro s _ hs
      rw [hNother s hs, zero_mul]
    · intro h; exact absurd (Finset.mem_univ t0) h

end Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum
open Matrix

lemma parallelSum_eq_Tmat (m : ℕ) (hm : 2 ≤ m) :
    parallelSum (Nmat m) (Cmat m) = Tmat m := by
  rw [parallelSum, Matrix.inv_eq_left_inv (Qmat_mul_P m hm), Nmat_mul_Qmat_eq_diagonal m hm]
  ext i j
  rw [Matrix.diagonal_mul, Tmat_apply, Cmat_apply]
  by_cases hilast : i.val = m - 1
  · have hd : dvec m i = 0 := by simp [dvec, hilast]
    rw [hd, zero_mul]
    have hcond : ¬ (j.val = i.val + 1 ∧ j.val ≤ m - 2) := by omega
    rw [if_neg hcond]
  · by_cases him2 : i.val = m - 2
    · have hd : dvec m i = (1:ℂ) := by
        simp [dvec, hilast, him2]
        omega
      rw [hd, one_mul]
      have hC : ¬ ((i.val = m - 1 ∧ j.val = 0) ∨ (j.val = i.val + 1 ∧ j.val ≤ m - 2)) := by
        rintro (⟨h1, _⟩ | ⟨h2, h3⟩)
        · omega
        · omega
      rw [if_neg hC]
      have hT : ¬ (j.val = i.val + 1 ∧ j.val ≤ m - 2) := by
        rintro ⟨h2, h3⟩; omega
      rw [if_neg hT]
    · have hd : dvec m i = (1/2:ℂ) := by
        simp [dvec, hilast, him2]
      rw [hd]
      by_cases hji : j.val = i.val + 1
      · have hle : j.val ≤ m - 2 := by omega
        have hC : (i.val = m - 1 ∧ j.val = 0) ∨ (j.val = i.val + 1 ∧ j.val ≤ m - 2) :=
          Or.inr ⟨hji, hle⟩
        rw [if_pos hC, if_pos ⟨hji, hle⟩]
        norm_num
      · have hC : ¬ ((i.val = m - 1 ∧ j.val = 0) ∨ (j.val = i.val + 1 ∧ j.val ≤ m - 2)) := by
          rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · omega
          · exact hji h2
        have hT : ¬ (j.val = i.val + 1 ∧ j.val ≤ m - 2) := by
          rintro ⟨h2, _⟩; exact hji h2
        rw [if_neg hC, if_neg hT, mul_zero]

end Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum
open Matrix

lemma Tmat_pow_succ_apply (m n : ℕ) (i j : Fin m) :
    (Tmat m ^ (n + 1)) i j =
      if j.val = i.val + (n + 1) ∧ j.val ≤ m - 2 then (1/2 : ℂ) ^ (n + 1) else 0 := by
  induction n generalizing i j with
  | zero =>
      rw [Nat.zero_add, pow_one, Tmat_apply]
      norm_num
  | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      by_cases h : j.val = i.val + ((n + 1) + 1) ∧ j.val ≤ m - 2
      · obtain ⟨hval, hle⟩ := h
        have hjpos : 0 < j.val := by omega
        let t0 : Fin m := ⟨j.val - 1, by omega⟩
        have ht0val : t0.val = i.val + (n + 1) := by simp [t0]; omega
        have ht0le : t0.val ≤ m - 2 := by omega
        rw [Finset.sum_eq_single t0]
        · rw [ih i t0, if_pos ⟨ht0val, ht0le⟩]
          rw [Tmat_apply, if_pos ⟨by omega, hle⟩]
          rw [pow_succ, if_pos ⟨hval, hle⟩]
          ring
        · intro s _ hs
          by_cases h1 : s.val = i.val + (n + 1) ∧ s.val ≤ m - 2
          · rw [ih i s, if_pos h1]
            by_cases h2 : j.val = s.val + 1 ∧ j.val ≤ m - 2
            · exfalso; apply hs; ext; omega
            · rw [Tmat_apply, if_neg h2]; simp
          · rw [ih i s, if_neg h1]; simp
        · intro hmem; exact absurd (Finset.mem_univ t0) hmem
      · rw [Finset.sum_eq_zero]
        · rw [if_neg h]
        · intro t _
          by_cases h1 : t.val = i.val + (n + 1) ∧ t.val ≤ m - 2
          · rw [ih i t, if_pos h1]
            by_cases h2 : j.val = t.val + 1 ∧ j.val ≤ m - 2
            · exfalso; apply h; omega
            · rw [Tmat_apply, if_neg h2]; simp
          · rw [ih i t, if_neg h1]; simp

lemma Tmat_pow_pred_ne_zero (m : ℕ) (hm : 3 ≤ m) : Tmat m ^ (m - 2) ≠ 0 := by
  intro h
  have h0 : (Tmat m ^ (m - 2)) (⟨0, by omega⟩ : Fin m) (⟨m - 2, by omega⟩ : Fin m) = 0 := by
    rw [h]; simp
  have hmn : m - 2 = (m - 3) + 1 := by omega
  have h0' : (Tmat m ^ ((m - 3) + 1)) (⟨0, by omega⟩ : Fin m) (⟨m - 2, by omega⟩ : Fin m) = 0 := by
    simpa [hmn] using h0
  rw [Tmat_pow_succ_apply] at h0'
  rw [if_pos] at h0'
  · exact (pow_ne_zero _ (by norm_num : (1/2:ℂ) ≠ 0)) h0'
  · constructor <;> simp <;> omega

end Golovanov2026ParallelSum

open Golovanov2026ParallelSum
open Matrix

theorem solution (m : ℕ) (hm : 2 ≤ m) :
    let N : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0
    let C : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
      if (i.val = m - 1 ∧ j.val = 0) ∨ (j.val = i.val + 1 ∧ j.val ≤ m - 2) then 1 else 0
    IsRegularNilpotent N ∧ IsRegularNilpotent C ∧ IsUnit (N + C) ∧
      parallelSum N C = Matrix.of (fun i j => if j.val = i.val + 1 ∧ j.val ≤ m - 2 then (1/2 : ℂ) else 0) ∧
      parallelSum N C ^ (m - 2) ≠ 0 := by
  dsimp only
  have hmain : Golovanov2026ParallelSum.IsRegularNilpotent (Golovanov2026ParallelSum.Nmat m) ∧
      Golovanov2026ParallelSum.IsRegularNilpotent (Golovanov2026ParallelSum.Cmat m) ∧
      IsUnit (Golovanov2026ParallelSum.Nmat m + Golovanov2026ParallelSum.Cmat m) ∧
      Golovanov2026ParallelSum.parallelSum (Golovanov2026ParallelSum.Nmat m)
        (Golovanov2026ParallelSum.Cmat m) = Golovanov2026ParallelSum.Tmat m ∧
      Golovanov2026ParallelSum.parallelSum (Golovanov2026ParallelSum.Nmat m)
        (Golovanov2026ParallelSum.Cmat m) ^ (m - 2) ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Golovanov2026ParallelSum.Nmat_pow_self_eq_zero m,
        Golovanov2026ParallelSum.Nmat_pow_pred_ne_zero m hm⟩
    · exact ⟨Golovanov2026ParallelSum.Cmat_pow_self_eq_zero m hm,
        Golovanov2026ParallelSum.Cmat_pow_pred_ne_zero m hm⟩
    · exact isUnit_iff_exists.mpr ⟨Golovanov2026ParallelSum.Qmat m,
        mul_eq_one_comm.mp (Golovanov2026ParallelSum.Qmat_mul_P m hm),
        Golovanov2026ParallelSum.Qmat_mul_P m hm⟩
    · exact Golovanov2026ParallelSum.parallelSum_eq_Tmat m hm
    · rw [Golovanov2026ParallelSum.parallelSum_eq_Tmat m hm]
      by_cases hm3 : 3 ≤ m
      · exact Golovanov2026ParallelSum.Tmat_pow_pred_ne_zero m hm3
      · have hm2 : m = 2 := by omega
        subst m
        simp
  simpa only [Golovanov2026ParallelSum.Nmat, Golovanov2026ParallelSum.Cmat,
    Golovanov2026ParallelSum.Tmat] using hmain
