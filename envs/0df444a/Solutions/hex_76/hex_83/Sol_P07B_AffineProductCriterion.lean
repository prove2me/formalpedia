-- Prove2me | solution 1 for P07B_AffineProductCriterion
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:05:20.233927+00:00
-- url     : https://prove2.me/submissions/8528f59b-8508-4972-8b6a-83805dae57df

import Definitions.hex_ac.hex_02.Def_P07B_AffineProductIsAffine
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace P07B

lemma linearEval_zero {n : ℕ} (x : Vector n) : linearEval (0 : Vector n) x = 0 := by
  simp [linearEval]

lemma linearEval_at_zero {n : ℕ} (a : Vector n) : linearEval a 0 = 0 := by
  simp [linearEval]

lemma linearEval_add {n : ℕ} (a b x : Vector n) :
    linearEval (a + b) x = linearEval a x + linearEval b x := by
  simp [linearEval, Finset.sum_add_distrib, add_mul]

lemma linearEval_input_add {n : ℕ} (a x y : Vector n) :
    linearEval a (x + y) = linearEval a x + linearEval a y := by
  simp [linearEval, Finset.sum_add_distrib, mul_add]

lemma linearEval_scale {n : ℕ} (r : F2) (a x : Vector n) :
    linearEval (fun i => r * a i) x = r * linearEval a x := by
  unfold linearEval
  calc
    (∑ i : Fin n, (r * a i) * x i) = ∑ i : Fin n, r * (a i * x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = r * ∑ i : Fin n, a i * x i := by rw [Finset.mul_sum]

def unitVector {n : ℕ} (i : Fin n) : Vector n := fun j => if j = i then 1 else 0

lemma linearEval_unitVector {n : ℕ} (a : Vector n) (i : Fin n) :
    linearEval a (unitVector i) = a i := by
  classical
  unfold linearEval unitVector
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    simp [hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

lemma zmodTwo_two : (2 : F2) = 0 := by
  exact (ZMod.natCast_eq_zero_iff_even (n := 2)).2 ⟨1, by norm_num⟩

lemma zmodTwo_four : (4 : F2) = 0 := by
  exact (ZMod.natCast_eq_zero_iff_even (n := 4)).2 ⟨2, by norm_num⟩

lemma affine_parallelogram {n : ℕ} (h : Vector n → F2) (hh : IsAffine h)
    (x y : Vector n) : h 0 + h x + h y + h (x + y) = 0 := by
  rcases hh with ⟨a, c, hr⟩
  simp only [hr, linearEval_at_zero, linearEval_input_add]
  ring_nf
  simp [zmodTwo_two, zmodTwo_four]

lemma product_parallelogram {n : ℕ} (f g : AffineForm n) (i j : Fin n) :
    affineEval f 0 * affineEval g 0 +
      affineEval f (unitVector i) * affineEval g (unitVector i) +
      affineEval f (unitVector j) * affineEval g (unitVector j) +
      affineEval f (unitVector i + unitVector j) *
        affineEval g (unitVector i + unitVector j) =
      f.linear i * g.linear j + f.linear j * g.linear i := by
  simp [affineEval, linearEval_at_zero, linearEval_unitVector, linearEval_input_add]
  ring_nf
  simp [zmodTwo_two, zmodTwo_four]

lemma zmodTwo_cases (z : F2) : z = 0 ∨ z = 1 := by
  have hv := z.val_lt
  have hz : z.val = 0 ∨ z.val = 1 := by omega
  rcases hz with hz | hz
  · left
    apply ZMod.val_injective 2
    simpa [hz, ZMod.val_zero]
  · right
    apply ZMod.val_injective 2
    simpa [hz, ZMod.val_one]

lemma zmodTwo_square (z : F2) : z * z = z := by
  rcases zmodTwo_cases z with hz | hz
  · rw [hz]
    simp
  · rw [hz]
    simp

lemma related_of_cross {n : ℕ} (a b : Vector n)
    (hcross : ∀ i j, a i * b j + a j * b i = 0) : LinearPartsRelated a b := by
  classical
  by_cases ha : a = 0
  · exact Or.inl ha
  · have hnonzero : ∃ i, a i ≠ 0 := by
      by_contra hnone
      apply ha
      funext i
      by_contra hi
      exact hnone ⟨i, hi⟩
    obtain ⟨i, hai⟩ := hnonzero
    have hai1 : a i = 1 := by
      rcases zmodTwo_cases (a i) with hzero | hone
      · exact (hai hzero).elim
      · exact hone
    have hratio : ∀ j, b j = a j * b i := by
      intro j
      have h := hcross i j
      rw [hai1] at h
      have h' : b j + a j * b i = 0 := by simpa only [one_mul] using h
      have hbb : b j + b j = 0 := by
        calc
          b j + b j = (2 : F2) * b j := by ring
          _ = 0 := by rw [zmodTwo_two]; simp
      calc
        b j = b j + 0 := by simp
        _ = b j + (b j + a j * b i) := by simp [h']
        _ = a j * b i := by
          rw [← add_assoc, hbb, zero_add]
    rcases zmodTwo_cases (b i) with hbi0 | hbi1
    · apply Or.inr (Or.inl ?_)
      funext j
      rw [hratio j, hbi0]
      simp
    · apply Or.inr (Or.inr ?_)
      funext j
      rw [hratio j, hbi1]
      simp

lemma product_isAffine_of_related {n : ℕ} (f g : AffineForm n)
    (hrel : LinearPartsRelated f.linear g.linear) :
    IsAffine (fun x => affineEval f x * affineEval g x) := by
  rcases hrel with hf | hg | heq
  · refine ⟨fun i => f.constant * g.linear i, f.constant * g.constant, ?_⟩
    intro x
    simp only [affineEval, hf, linearEval_zero, zero_add]
    rw [linearEval_scale]
    ring
  · refine ⟨fun i => g.constant * f.linear i, f.constant * g.constant, ?_⟩
    intro x
    simp only [affineEval, hg, linearEval_zero, zero_add]
    rw [linearEval_scale]
    ring
  · refine ⟨fun i => (1 + f.constant + g.constant) * f.linear i,
      f.constant * g.constant, ?_⟩
    intro x
    simp only [affineEval]
    have hlin : linearEval g.linear x = linearEval f.linear x := by rw [heq]
    rw [hlin]
    rw [linearEval_scale]
    have hsquare := zmodTwo_square (linearEval f.linear x)
    linear_combination hsquare

theorem solution {n : ℕ} (f g : AffineForm n) :
    IsAffine (fun x => affineEval f x * affineEval g x) ↔
      LinearPartsRelated f.linear g.linear := by
  constructor
  · intro h
    apply related_of_cross
    intro i j
    have hp := affine_parallelogram
      (fun x => affineEval f x * affineEval g x) h (unitVector i) (unitVector j)
    rw [product_parallelogram] at hp
    exact hp
  · exact product_isAffine_of_related f g

end P07B

theorem solution {n : ℕ} (f g : P07B.AffineForm n) :
    P07B.IsAffine (fun x => P07B.affineEval f x * P07B.affineEval g x) ↔
      P07B.LinearPartsRelated f.linear g.linear :=
  P07B.solution f g

#print axioms P07B.solution
