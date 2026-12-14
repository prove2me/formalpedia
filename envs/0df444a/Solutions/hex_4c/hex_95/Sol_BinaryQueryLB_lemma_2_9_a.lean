-- Prove2me | solution 1 for BinaryQueryLB.lemma_2_9_a
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:42.069266+00:00
-- url     : https://prove2.me/submissions/ff2565cc-a507-401e-ad93-737f975b1d5d

import Mathlib
import Definitions.hex_85.hex_75.Def_BinaryQueryLB_PhiW
import Definitions.hex_85.hex_d7.Def_BinaryQueryLB_radialProj
import Definitions.hex_19.hex_50.Def_BinaryQueryLB_Wset

open BinaryQueryLB

private lemma fW_scale {m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin m))
    (p : PtSpace m) (c : ℝ) (hc : 0 ≤ c) : fW W (c • p) = c * fW W p := by
  have hz : zPart (c • p) = c • zPart p := rfl
  unfold fW
  rw [Real.mul_iSup_of_nonneg hc]
  apply iSup_congr
  intro i
  have hx : xPart (c • p) i = c * xPart p i := rfl
  rw [hx, hz, real_inner_smul_right]
  ring

private lemma fW_ball_bound {m : ℕ} (hm : 1 ≤ m) (W : Fin m → EuclideanSpace ℝ (Fin m))
    (hW : W ∈ Wset m) (p : PtSpace m) (hp : ‖p‖ ≤ 1) : 0 ≤ fW W p + bConst m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm'
  have hsplit : (∑ i, (xPart p i) ^ 2) + ‖zPart p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    rfl
  have hp2 : ‖p‖ ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ (norm_nonneg p) zero_le_one).2 hp
  have hz : ‖zPart p‖ ≤ 1 := by
    have hsum : 0 ≤ ∑ i, (xPart p i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hsplit, hp2, hsum, sq_nonneg (‖zPart p‖ - 1)]
  have hsmall : (∑ i, (xPart p i) ^ 2) ≤ ∑ _i : Fin m, (1 / Real.sqrt m) ^ 2 := by
    refine le_trans (b := (1 : ℝ)) ?_ ?_
    · linarith only [hsplit, hp2, sq_nonneg ‖zPart p‖]
    · simp [Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt hm'.le, hm'.ne']
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le hne hsmall
  have hx := (abs_le_of_sq_le_sq' hi (by positivity)).1
  have ha : 0 ≤ aConst := by norm_num [aConst]
  have hax : -(aConst / Real.sqrt m) ≤ aConst * xPart p i := by
    simpa only [mul_neg, ← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hx ha
  have hw : ‖W i‖ ≤ tau m := by simpa using (Metric.mem_closedBall.mp (hW i))
  have hinner : |inner ℝ (W i) (zPart p)| ≤ aConst / Real.sqrt m := by
    calc
      _ ≤ ‖W i‖ * ‖zPart p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W i‖ := mul_le_of_le_one_right (norm_nonneg _) hz
      _ ≤ tau m := hw
      _ ≤ _ := by
        unfold tau GammaConst
        exact div_le_div_of_nonneg_left ha hs (by linarith)
  have hf : aConst * xPart p i + inner ℝ (W i) (zPart p) ≤ fW W p :=
    le_ciSup (Finite.bddAbove_range (fun j => aConst * xPart p j + inner ℝ (W j) (zPart p))) i
  rw [bConst, mul_div_assoc]
  linarith only [hf, hax, (abs_le.mp hinner).1]

theorem solution (m : ℕ) (hm : 1 ≤ m) (W : Fin m → EuclideanSpace ℝ (Fin m)) (hW : W ∈ Wset m) (q : PtSpace m) :
    PhiW W q - fW W (radialProj q) = (max 1 ‖q‖ - 1) * (fW W (radialProj q) + bConst m) ∧
      0 ≤ (max 1 ‖q‖ - 1) * (fW W (radialProj q) + bConst m) := by
  have hr : 0 < max 1 ‖q‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp : ‖radialProj q‖ ≤ 1 := by
    rw [radialProj, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr, mul_one]
    exact le_max_right _ _
  have hscale : fW W q = max 1 ‖q‖ * fW W (radialProj q) := by
    rw [← fW_scale W _ _ hr.le, radialProj, smul_inv_smul₀ hr.ne']
  have hpen : max (‖q‖ - 1) 0 = max 1 ‖q‖ - 1 := by
    rw [← max_sub_sub_right, sub_self, max_comm]
  constructor
  · rw [PhiW, hscale, hpen]
    ring
  · exact mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (fW_ball_bound hm W hW _ hp)
