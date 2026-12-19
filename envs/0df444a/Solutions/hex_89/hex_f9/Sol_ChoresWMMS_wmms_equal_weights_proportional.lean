-- Prove2me | solution 1 for ChoresWMMS.wmms_equal_weights_proportional
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:11:16.809439+00:00
-- url     : https://prove2.me/submissions/eceae5ef-0451-4bcb-8eb4-28575d3e456c

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) :
    ((∀ j k, I.w j = I.w k) →
      WMMS I i = (univ : Finset (M → N)).inf' univ_nonempty
        (fun A => univ.sup' univ_nonempty (fun j => I.cost i (bundle A j)))) ∧
    I.w i * I.cost i univ / ∑ j, I.w j ≤ WMMS I i := by
  have hw := hI.1
  have hwi := hw i
  constructor
  · intro heq
    have hmono : Monotone (fun x : ℝ => x / I.w i) := fun x y hxy =>
      div_le_div_of_nonneg_right hxy hwi.le
    have hsup : ∀ A : M → N, unfairness I i A =
        univ.sup' univ_nonempty (fun j => I.cost i (bundle A j)) / I.w i := by
      intro A
      unfold unfairness
      rw [Finset.apply_sup'_eq_sup'_comp univ_nonempty (fun x : ℝ => x / I.w i)
        (fun x y => hmono.map_sup x y)]
      congr 1; funext j; simp [heq j i]
    unfold WMMS
    simp_rw [hsup]
    have h := Finset.apply_inf'_eq_inf'_comp (s := (univ : Finset (M → N))) univ_nonempty
      (f := fun A => univ.sup' univ_nonempty (fun j => I.cost i (bundle A j)))
      (fun x : ℝ => x / I.w i) (fun x y => hmono.map_inf x y)
    simp only [Function.comp_def] at h
    rw [← h]
    field_simp
  · have hW : 0 < ∑ j, I.w j := sum_pos (fun j _ => hw j) univ_nonempty
    have hlow : I.cost i univ / ∑ j, I.w j ≤
        (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I i A) := by
      apply Finset.le_inf'
      intro A _
      set u := unfairness I i A with hu
      have hj : ∀ j, I.cost i (bundle A j) ≤ u * I.w j := by
        intro j
        have : I.cost i (bundle A j) / I.w j ≤ u :=
          Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j)
        rwa [div_le_iff₀ (hw j)] at this
      have hsum : ∑ j, I.cost i (bundle A j) = I.cost i univ := by
        unfold Instance.cost bundle
        exact sum_fiberwise univ A (fun e => I.v i e)
      rw [div_le_iff₀ hW, ← hsum, mul_sum]
      exact sum_le_sum (fun j _ => hj j)
    unfold WMMS
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlow hwi.le
