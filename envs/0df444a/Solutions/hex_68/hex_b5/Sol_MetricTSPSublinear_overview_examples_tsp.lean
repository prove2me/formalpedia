-- Prove2me | solution 1 for MetricTSPSublinear.overview_examples_tsp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:21:13.826732+00:00
-- url     : https://prove2.me/submissions/7eebfabc-c150-4938-b33d-b68e17e04755

import Mathlib
import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3
import Theorems.hex_a4.hex_54.Thm_MetricTSPSublinear_path_metric_cutLP
import Theorems.hex_41.hex_c6.Thm_MetricTSPSublinear_cycle_metric_cutLP

open MetricTSPSublinear

theorem solution (n : ℕ) (hn : 3 ≤ n) :
    MetricTSP.tspOpt (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) = 2 * ((n : ℝ) - 1) ∧
    MetricTSP.tspOpt (fun i j : Fin n =>
      min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) = (n : ℝ) := by
  -- general facts on tours
  have htsp_le : ∀ {N : ℕ} (c : Fin N → Fin N → ℝ) (π : Equiv.Perm (Fin N)),
      MetricTSP.tspOpt c ≤ MetricTSP.tourCost c π := by
    intro N c π
    apply csInf_le
    · have : {t : ℝ | ∃ σ : Equiv.Perm (Fin N), t = MetricTSP.tourCost c σ} =
          Set.range (fun σ : Equiv.Perm (Fin N) => MetricTSP.tourCost c σ) := by
        ext t; simp [eq_comm]
      rw [this]; exact (Set.finite_range _).bddBelow
    · exact ⟨π, rfl⟩
  have hcoord : ∀ i : Fin n, (0 : ℝ) ≤ ((i : ℕ) : ℝ) ∧ ((i : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    intro i
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have : (i : ℕ) + 1 ≤ n := i.isLt
    have : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hinj : ∀ i j : Fin n, ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) → i = j := fun i j h =>
    Fin.ext (by exact_mod_cast h)
  -- metric properties
  have hpath : DoublingMST.IsMetric (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
    refine ⟨fun x y => ?_, fun x y => abs_sub_comm _ _, fun x y z => abs_sub_le _ _ _⟩
    rw [abs_eq_zero, sub_eq_zero]
    exact ⟨hinj x y, fun h => by rw [h]⟩
  have hcyc : DoublingMST.IsMetric (fun i j : Fin n =>
      min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) := by
    refine ⟨fun x y => ?_, fun x y => by simp only [abs_sub_comm ((x : ℕ) : ℝ)], fun x y z => ?_⟩
    · dsimp only
      have hx := hcoord x
      have hy := hcoord y
      have hlt : |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| < (n : ℝ) := by
        rw [abs_lt]; constructor <;> linarith
      constructor
      · intro h
        rcases min_choice |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| ((n : ℝ) - |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)|)
          with hm | hm
        · rw [hm, abs_eq_zero, sub_eq_zero] at h; exact hinj x y h
        · rw [hm] at h; linarith
      · rintro rfl; simp
    · dsimp only
      have hx := hcoord x
      have hy := hcoord y
      have hz := hcoord z
      set a := |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| with ha
      set b := |((y : ℕ) : ℝ) - ((z : ℕ) : ℝ)| with hb
      set c := |((x : ℕ) : ℝ) - ((z : ℕ) : ℝ)| with hc
      have t1 : c ≤ a + b := abs_sub_le _ _ _
      have t2 : a ≤ c + b := by
        have := abs_sub_le ((x : ℕ) : ℝ) ((z : ℕ) : ℝ) ((y : ℕ) : ℝ)
        rw [abs_sub_comm ((z : ℕ) : ℝ)] at this; exact this
      have t3 : b ≤ a + c := by
        have := abs_sub_le ((y : ℕ) : ℝ) ((x : ℕ) : ℝ) ((z : ℕ) : ℝ)
        rw [abs_sub_comm ((y : ℕ) : ℝ) ((x : ℕ) : ℝ)] at this; exact this
      have t4 : a + b + c ≤ 2 * ((n : ℝ) - 1) := by
        simp only [ha, hb, hc]
        rcases le_total ((x : ℕ) : ℝ) ((y : ℕ) : ℝ) with h1 | h1 <;>
        rcases le_total ((y : ℕ) : ℝ) ((z : ℕ) : ℝ) with h2 | h2 <;>
        rcases le_total ((x : ℕ) : ℝ) ((z : ℕ) : ℝ) with h3 | h3 <;>
        simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h1, h2, h3] <;>
        linarith
      rcases min_choice a ((n : ℝ) - a) with h | h <;> rcases min_choice b ((n : ℝ) - b) with h' | h' <;>
        rw [h, h']
      · exact (min_le_left _ _).trans t1
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (by linarith)
  -- identity-tour costs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hrot_cs : ∀ i : Fin m, ((finRotate (m + 1) (Fin.castSucc i) : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := by
    intro i
    rw [finRotate_apply, Fin.val_add_one_of_lt (by simp [Fin.lt_last_iff_ne_last, Fin.castSucc_ne_last])]
    simp
  have hrot_last : finRotate (m + 1) (Fin.last m) = 0 := by simp
  have hsplit : ∀ c : Fin (m + 1) → Fin (m + 1) → ℝ,
      MetricTSP.tourCost c (Equiv.refl _) =
        ∑ i : Fin m, c (Fin.castSucc i) (finRotate (m + 1) (Fin.castSucc i)) + c (Fin.last m) 0 := by
    intro c
    simp only [MetricTSP.tourCost, Equiv.refl_apply]
    rw [Fin.sum_univ_castSucc, hrot_last]
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hstep : ∀ i : Fin m, ((Fin.castSucc i : Fin (m + 1)) : ℕ) = (i : ℕ) := fun i => rfl
  have hone : ∀ i : Fin m, |(((Fin.castSucc i : Fin (m + 1)) : ℕ) : ℝ) -
      (((finRotate (m + 1) (Fin.castSucc i) : Fin (m + 1)) : ℕ) : ℝ)| = 1 := by
    intro i
    rw [hrot_cs, hstep]; push_cast
    rw [show ((i : ℕ) : ℝ) - ((i : ℕ) + 1) = -1 by ring, abs_neg, abs_one]
  have hlastv : (((Fin.last m : Fin (m + 1)) : ℕ) : ℝ) = (m : ℝ) := by simp
  have hzero : (((0 : Fin (m + 1)) : ℕ) : ℝ) = 0 := by simp
  constructor
  · apply le_antisymm
    · calc _ ≤ MetricTSP.tourCost _ (Equiv.refl _) := htsp_le _ _
        _ = 2 * (((m + 1 : ℕ) : ℝ) - 1) := by
          rw [hsplit]
          simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            hlastv, hzero, sub_zero]
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; push_cast; ring
    · have h1 := (claim_3_3 _ hpath).1
      rw [path_metric_cutLP (m + 1) (by omega)] at h1
      exact (le_max_right _ _).trans h1
  · apply le_antisymm
    · calc _ ≤ MetricTSP.tourCost _ (Equiv.refl _) := htsp_le _ _
        _ = ((m + 1 : ℕ) : ℝ) := by
          rw [hsplit]
          simp only [hone, hlastv, hzero, sub_zero]
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          push_cast
          rw [min_eq_left (by linarith), show (m : ℝ) + 1 - m = 1 by ring, min_eq_right (by linarith)]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · have h1 := (claim_3_3 _ hcyc).1
      rw [cycle_metric_cutLP (m + 1) (by omega)] at h1
      have := (le_max_right _ _).trans h1
      linarith
