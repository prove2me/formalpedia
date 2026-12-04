-- Prove2me | solution 1 for RobustCtxPricing.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T06:59:11.172488+00:00
-- url     : https://prove2.me/submissions/ddc1ae53-8d0d-447b-bc27-fd03038b4271

import Mathlib
import Definitions.hex_59.hex_87.Def_RobustCtxPricing_Model
import Definitions.hex_b0.hex_13.Def_RobustCtxPricing_Evidence

namespace RCPAux
open RobustCtxPricing

lemma est_close {d : ℕ} (ϵ : ℝ) (T : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ Theta d)
    (H : List (EuclideanSpace ℝ (Fin d) × ℝ)) (hH : SetCorrect ϵ θ H)
    (u : EuclideanSpace ℝ (Fin d)) (lam : Fin H.length → ℝ) (hlam : PredictsWith ϵ T H u lam) :
    |estimate H lam - inner ℝ θ u| ≤ 1 / (8 * (T : ℝ)) := by
  have hθ1 : ‖θ‖ ≤ 1 := by
    unfold Theta at hθ
    exact mem_closedBall_zero_iff.mp hθ
  have e : estimate H lam - inner ℝ θ u =
      (∑ i, lam i * ((H.get i).2 - inner ℝ θ (H.get i).1)) +
        -(inner ℝ θ (u - ∑ i, lam i • (H.get i).1)) := by
    unfold estimate
    simp only [mul_sub, Finset.sum_sub_distrib, inner_sub_right, inner_sum, inner_smul_right]
    ring
  have h1 : |∑ i, lam i * ((H.get i).2 - inner ℝ θ (H.get i).1)| ≤ ϵ * ∑ i, |lam i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h := hH (H.get i) (List.get_mem H i)
    unfold SampleCorrect at h
    rw [abs_sub_comm]
    exact h
  have h2 : |inner ℝ θ (u - ∑ i, lam i • (H.get i).1)| ≤ ‖u - ∑ i, lam i • (H.get i).1‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖θ‖ * ‖u - ∑ i, lam i • (H.get i).1‖ ≤ 1 * ‖u - ∑ i, lam i • (H.get i).1‖ :=
          mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _)
      _ = _ := one_mul _
  unfold PredictsWith at hlam
  rw [e]
  have h3 : |(∑ i, lam i * ((H.get i).2 - inner ℝ θ (H.get i).1)) +
        -(inner ℝ θ (u - ∑ i, lam i • (H.get i).1))| ≤
      |∑ i, lam i * ((H.get i).2 - inner ℝ θ (H.get i).1)| +
        |-(inner ℝ θ (u - ∑ i, lam i • (H.get i).1))| := by
    first
      | exact abs_add_le _ _
      | exact abs_add _ _
  rw [abs_neg] at h3
  linarith

lemma median_mem (Cb : ℕ) (f : Fin (2 * Cb + 1) → ℝ) (a b : ℝ) (G : Set (Fin (2 * Cb + 1)))
    (hG : ∀ j, j ∉ G → a ≤ f j ∧ f j ≤ b) (hcard : G.ncard ≤ Cb) :
    a ≤ kthLargest f Cb ∧ kthLargest f Cb ≤ b := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = (List.ofFn f).mergeSort (fun a b => decide (b ≤ a)) := ⟨_, rfl⟩
  have hlen : L.length = 2 * Cb + 1 := by
    rw [hL, List.length_mergeSort, List.length_ofFn]
  have hCb : Cb < L.length := by omega
  have hk : kthLargest f Cb = L[Cb] := by
    unfold kthLargest
    rw [← hL]
    exact List.getD_eq_getElem L 0 hCb
  have hpw : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[j] ≤ L[i] := by
    have h := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; linarith)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b a)
      (List.ofFn f)
    rw [← hL, List.pairwise_iff_getElem] at h
    intro i j hi hj hij
    simpa using h i j hi hj hij
  have hcount : L.countP (fun x => decide (¬ (a ≤ x ∧ x ≤ b))) ≤ Cb := by
    have hp : L.Perm (List.ofFn f) := by
      rw [hL]
      exact List.mergeSort_perm _ _
    rw [hp.countP_eq, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
    refine le_trans ?_ hcard
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro j hj
    by_contra hjG
    have hj' := (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hj))).2
    simp only [Function.comp_apply, decide_eq_true_eq] at hj'
    exact hj' (hG j hjG)
  constructor
  · by_contra hlt
    rw [hk, not_le] at hlt
    have hall : ∀ x ∈ L.drop Cb, (fun x => decide (¬ (a ≤ x ∧ x ≤ b))) x = true := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      simp only [decide_eq_true_eq]
      intro hc
      have hi' : Cb + i < L.length := by
        rw [List.length_drop] at hi
        omega
      have hle : L[Cb + i] ≤ L[Cb] := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0
          exact le_rfl
        · exact hpw Cb (Cb + i) hCb hi' (by omega)
      linarith [hc.1]
    have h1 := List.countP_eq_length.mpr hall
    have h2 := (List.drop_sublist Cb L).countP_le (p := fun x => decide (¬ (a ≤ x ∧ x ≤ b)))
    rw [List.length_drop] at h1
    omega
  · by_contra hlt
    rw [hk, not_le] at hlt
    have hall : ∀ x ∈ L.take (Cb + 1), (fun x => decide (¬ (a ≤ x ∧ x ≤ b))) x = true := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      simp only [decide_eq_true_eq]
      intro hc
      rw [List.length_take] at hi
      have hi' : i < L.length := by omega
      have hle : L[Cb] ≤ L[i] := by
        rcases Nat.lt_or_ge i Cb with h0 | h0
        · exact hpw i Cb hi' hCb h0
        · have : i = Cb := by omega
          subst this
          exact le_rfl
      linarith [hc.2]
    have h1 := List.countP_eq_length.mpr hall
    have h2 := (List.take_sublist (Cb + 1) L).countP_le (p := fun x => decide (¬ (a ≤ x ∧ x ≤ b)))
    rw [List.length_take] at h1
    omega

end RCPAux

open RobustCtxPricing

theorem solution (d : ℕ) (hd : 1 ≤ d) (ϵ : ℝ) (T Cb : ℕ) (θ : EuclideanSpace ℝ (Fin d))
    (hθ : θ ∈ Theta d) (H : Fin (2 * Cb + 1) → List (EuclideanSpace ℝ (Fin d) × ℝ))
    (hcorr : {j | ¬ SetCorrect ϵ θ (H j)}.ncard ≤ Cb)
    (u : EuclideanSpace ℝ (Fin d)) (lam : ∀ j, Fin (H j).length → ℝ)
    (hlam : ∀ j, PredictsWith ϵ T (H j) u (lam j)) :
    commitPrice T Cb H lam ∈ Set.Icc (inner ℝ θ u - 1 / (4 * (T : ℝ))) (inner ℝ θ u) := by
  have h48 : 1 / (4 * (T : ℝ)) = 2 * (1 / (8 * (T : ℝ))) := by ring
  have h := RCPAux.median_mem Cb (fun j => estimate (H j) (lam j) - 1 / (8 * (T : ℝ)))
    (inner ℝ θ u - 1 / (4 * (T : ℝ))) (inner ℝ θ u) {j | ¬ SetCorrect ϵ θ (H j)} ?_ hcorr
  · exact h
  · intro j hj
    have hj' : SetCorrect ϵ θ (H j) := by
      by_contra hc
      exact hj hc
    have h1 := abs_le.mp (RCPAux.est_close ϵ T θ hθ (H j) hj' u (lam j) (hlam j))
    constructor
    · show inner ℝ θ u - 1 / (4 * (T : ℝ)) ≤ estimate (H j) (lam j) - 1 / (8 * (T : ℝ))
      linarith [h1.1]
    · show estimate (H j) (lam j) - 1 / (8 * (T : ℝ)) ≤ inner ℝ θ u
      linarith [h1.2]
