-- Prove2me | solution 1 for RGGThreshold.rb_alg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:56:21.87127+00:00
-- url     : https://prove2.me/submissions/ba01a530-3c7d-4c41-a0ad-003df9ec7c87

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw

open MeasureTheory
open RGGThreshold

namespace RBOAlg

lemma ite_sum_zero {n : ℕ} (c : Prop) [Decidable c] (g : Fin n → ℝ) :
    (if c then ∑ j, g j else 0) = ∑ j, (if c then g j else 0) := by
  split_ifs <;> simp

lemma tailSet_sum {n : ℕ} (s : ℕ) (g : Fin n → ℝ) :
    ∑ i ∈ tailSet n s, g i = ∑ i, (if s ≤ i.val then g i else 0) := by
  simp [tailSet, Finset.sum_filter]

lemma tri_diff {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) (v : Fin n) :
    (∑ i ∈ tailSet n v.val, ∑ j ∈ tailSet n v.val, ∑ k ∈ tailSet n v.val,
        (if i < j ∧ j < k then F i j k else 0)) -
      (∑ i ∈ tailSet n (v.val + 1), ∑ j ∈ tailSet n (v.val + 1), ∑ k ∈ tailSet n (v.val + 1),
        (if i < j ∧ j < k then F i j k else 0)) =
      ∑ j, ∑ k, (if v < j ∧ j < k then F v j k else 0) := by
  simp only [tailSet_sum, ite_sum_zero]
  rw [← Finset.sum_sub_distrib]
  rw [show (∑ j, ∑ k, (if v < j ∧ j < k then F v j k else 0)) =
      ∑ i, (if i = v then ∑ j, ∑ k, (if v < j ∧ j < k then F v j k else 0) else 0) by
    rw [Finset.sum_ite_eq']; simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_sum_zero]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : i = v
  · subst hi
    simp only [Fin.lt_def] 
    split_ifs <;> first | ring1 | (exfalso; omega) | simp
  · simp only [hi, if_false]
    simp only [Fin.lt_def, Fin.ext_iff] at *
    split_ifs <;> first | ring1 | (exfalso; omega) | simp

lemma quad_diff {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℝ) (v : Fin n) :
    (∑ i ∈ tailSet n v.val, ∑ j ∈ tailSet n v.val, ∑ k ∈ tailSet n v.val, ∑ l ∈ tailSet n v.val,
        (if i < j ∧ j < k ∧ k < l then F i j k l else 0)) -
      (∑ i ∈ tailSet n (v.val + 1), ∑ j ∈ tailSet n (v.val + 1), ∑ k ∈ tailSet n (v.val + 1),
        ∑ l ∈ tailSet n (v.val + 1), (if i < j ∧ j < k ∧ k < l then F i j k l else 0)) =
      ∑ j, ∑ k, ∑ l, (if v < j ∧ j < k ∧ k < l then F v j k l else 0) := by
  simp only [tailSet_sum, ite_sum_zero]
  rw [← Finset.sum_sub_distrib]
  rw [show (∑ j, ∑ k, ∑ l, (if v < j ∧ j < k ∧ k < l then F v j k l else 0)) =
      ∑ i, (if i = v then ∑ j, ∑ k, ∑ l, (if v < j ∧ j < k ∧ k < l then F v j k l else 0)
        else 0) by
    rw [Finset.sum_ite_eq']; simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_sum_zero]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hi : i = v
  · subst hi
    simp only [Fin.lt_def]
    split_ifs <;> first | ring1 | (exfalso; omega) | simp
  · simp only [hi, if_false]
    simp only [Fin.lt_def, Fin.ext_iff] at *
    split_ifs <;> first | ring1 | (exfalso; omega) | simp

/-- Reindexing of the sum over (r, i<j) with r ∉ {i,j} into ordered triples. -/
lemma rij_split {n : ℕ} (G : Fin n → Fin n → Fin n → ℝ) (v : Fin n) :
    ∑ r, ∑ i, ∑ j, (if v < r ∧ v < i ∧ i < j ∧ r ≠ i ∧ r ≠ j then G r i j else 0) =
      ∑ x, ∑ y, ∑ w, (if v < x ∧ x < y ∧ y < w then G x y w + G y x w + G w x y else 0) := by
  have h1 : ∀ r i j : Fin n,
      (if v < r ∧ v < i ∧ i < j ∧ r ≠ i ∧ r ≠ j then G r i j else 0) =
        (if v < r ∧ r < i ∧ i < j then G r i j else 0) +
        (if v < i ∧ i < r ∧ r < j then G r i j else 0) +
        (if v < i ∧ i < j ∧ j < r then G r i j else 0) := by
    intro r i j
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff]
    split_ifs <;> first | ring1 | (exfalso; omega) | simp
  simp only [h1, Finset.sum_add_distrib]
  have e2 : ∑ r, ∑ i, ∑ j, (if v < i ∧ i < r ∧ r < j then G r i j else 0) =
      ∑ x, ∑ y, ∑ w, (if v < x ∧ x < y ∧ y < w then G y x w else 0) := by
    rw [Finset.sum_comm]
  have e3 : ∑ r, ∑ i, ∑ j, (if v < i ∧ i < j ∧ j < r then G r i j else 0) =
      ∑ x, ∑ y, ∑ w, (if v < x ∧ x < y ∧ y < w then G w x y else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [e2, e3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

lemma cA_symm {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    centredAdj p H i j = centredAdj p H j i := by
  unfold centredAdj
  by_cases h : H.Adj i j
  · have h' : H.Adj j i := h.symm
    simp [h, h']
  · have h' : ¬ H.Adj j i := fun h'' => h h''.symm
    simp [h, h']

lemma lam_eq {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    lam p H i j = if i = j then 0 else aCoef p / (p * (1 - p)) * centredAdj p H i j := by
  unfold lam centredAdj
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  split_ifs <;> field_simp <;> ring

lemma sq_cA {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    centredAdj p H i j ^ 2 = (1 - 2 * p) * centredAdj p H i j + p * (1 - p) := by
  unfold centredAdj
  split_ifs <;> ring

end RBOAlg

open RBOAlg in
theorem solution {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (H : SimpleGraph (Fin n))
    (v : Fin n) : lsumStep p d H v = fHs d p H v.val - fHs d p H (v.val + 1) := by
  set A := centredAdj p H with hA
  set c := aCoef p / (p * (1 - p)) with hc
  set z := zp p with hz
  set κ' := z - aCoef p * (1 - 2 * p) / (p * (1 - p)) with hκ'
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  -- triangle part
  have hT1 : (∑ i : Fin n, ∑ j : Fin n,
      if v < i ∧ i < j then lam p H v i * lam p H v j * lam p H i j else 0) =
      c ^ 3 * (signedTri p H (tailSet n v.val) - signedTri p H (tailSet n (v.val + 1))) := by
    unfold signedTri
    rw [tri_diff (fun i j k => centredAdj p H i j * centredAdj p H j k * centredAdj p H i k) v,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · have h1 : v ≠ i := ne_of_lt h.1
      have h2 : v ≠ j := ne_of_lt (h.1.trans h.2)
      have h3 : i ≠ j := ne_of_lt h.2
      rw [lam_eq p hp0 hp1, lam_eq p hp0 hp1, lam_eq p hp0 hp1]
      simp only [h1, h2, h3, if_false]
      ring
    · ring
  -- 4-vertex part
  have hT2 : (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      if v < r ∧ v < i ∧ i < j then
        lam p H v i * lam p H v j * lam p H r i * lam p H r j *
          (1 + lam p H i j * (zp p - lam p H i j) + lam p H v r * (zp p - lam p H v r))
      else 0) =
      (c ^ 4 - 2 * c ^ 6 * (p * (1 - p))) *
          (signedC4 p H (tailSet n v.val) - signedC4 p H (tailSet n (v.val + 1))) +
        c ^ 5 * κ' * (signedDia p H (tailSet n v.val) - signedDia p H (tailSet n (v.val + 1))) := by
    let G : Fin n → Fin n → Fin n → ℝ := fun r i j =>
      (c ^ 4 - 2 * c ^ 6 * (p * (1 - p))) * (A v i * A v j * A r i * A r j) +
        c ^ 5 * κ' * (A v i * A v j * A r i * A r j * (A i j + A v r))
    have hpt : ∀ r i j : Fin n, (if v < r ∧ v < i ∧ i < j then
        lam p H v i * lam p H v j * lam p H r i * lam p H r j *
          (1 + lam p H i j * (zp p - lam p H i j) + lam p H v r * (zp p - lam p H v r))
        else 0) = (if v < r ∧ v < i ∧ i < j ∧ r ≠ i ∧ r ≠ j then G r i j else 0) := by
      intro r i j
      by_cases hc1 : v < r ∧ v < i ∧ i < j
      · by_cases hri : r = i
        · subst hri
          have : lam p H r r = 0 := by simp [lam]
          simp [hc1, this]
        by_cases hrj : r = j
        · subst hrj
          have : lam p H r r = 0 := by simp [lam]
          simp [hc1, this]
        have h1 : v ≠ i := ne_of_lt hc1.2.1
        have h2 : v ≠ j := ne_of_lt (hc1.2.1.trans hc1.2.2)
        have h3 : i ≠ j := ne_of_lt hc1.2.2
        have h4 : v ≠ r := ne_of_lt hc1.1
        rw [if_pos hc1, if_pos ⟨hc1.1, hc1.2.1, hc1.2.2, hri, hrj⟩]
        simp only [lam_eq p hp0 hp1, h1, h2, h3, h4, hri, hrj, if_false]
        have s1 := sq_cA p H i j
        have s2 := sq_cA p H v r
        simp only [G, hA, hκ', hz, hc] at *
        have e1 : aCoef p / (p * (1 - p)) * centredAdj p H i j *
            (zp p - aCoef p / (p * (1 - p)) * centredAdj p H i j) =
            aCoef p / (p * (1 - p)) * (zp p - aCoef p * (1 - 2 * p) / (p * (1 - p))) *
              centredAdj p H i j - (aCoef p / (p * (1 - p))) ^ 2 * (p * (1 - p)) := by
          have : (aCoef p / (p * (1 - p)) * centredAdj p H i j) *
              (aCoef p / (p * (1 - p)) * centredAdj p H i j) =
              (aCoef p / (p * (1 - p))) ^ 2 * centredAdj p H i j ^ 2 := by ring
          rw [mul_sub, this, s1]; field_simp; ring
        have e2 : aCoef p / (p * (1 - p)) * centredAdj p H v r *
            (zp p - aCoef p / (p * (1 - p)) * centredAdj p H v r) =
            aCoef p / (p * (1 - p)) * (zp p - aCoef p * (1 - 2 * p) / (p * (1 - p))) *
              centredAdj p H v r - (aCoef p / (p * (1 - p))) ^ 2 * (p * (1 - p)) := by
          have : (aCoef p / (p * (1 - p)) * centredAdj p H v r) *
              (aCoef p / (p * (1 - p)) * centredAdj p H v r) =
              (aCoef p / (p * (1 - p))) ^ 2 * centredAdj p H v r ^ 2 := by ring
          rw [mul_sub, this, s2]; field_simp; ring
        rw [e1, e2]; ring
      · rw [if_neg hc1, if_neg (fun h => hc1 ⟨h.1, h.2.1, h.2.2.1⟩)]
    simp only [hpt]
    rw [rij_split G v]
    unfold signedC4 signedDia
    simp only []
    rw [quad_diff, quad_diff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · simp only [G, hA]
      simp only [cA_symm p H y x, cA_symm p H w x, cA_symm p H w y, cA_symm p H w v,
        cA_symm p H y v, cA_symm p H x v]
      ring
    · ring
  unfold lsumStep fHs
  rw [hT1, hT2]
  have hk3 : kappaTri p = c ^ 3 := by
    simp only [kappaTri, hc]; field_simp; try ring
  have hk4 : kappaC4 p = c ^ 4 - 2 * c ^ 6 * (p * (1 - p)) := by
    simp only [kappaC4, hc]; field_simp; try ring
  have hk5 : kappaDia p = c ^ 5 * κ' := by
    simp only [kappaDia, hc, hκ', hz]; field_simp; try ring
  rw [hk3, hk4, hk5]
  ring
