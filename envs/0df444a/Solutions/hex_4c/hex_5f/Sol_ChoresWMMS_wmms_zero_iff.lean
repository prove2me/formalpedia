-- Prove2me | solution 1 for ChoresWMMS.wmms_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:10:06.785377+00:00
-- url     : https://prove2.me/submissions/6341f007-6988-4fda-baa2-0fda8d9a3810

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hpos : ∀ j, 0 < I.w j) (i : N)
    (hnn : ∀ e, 0 ≤ I.v i e) :
    (WMMS I i = 0 ↔ I.cost i univ = 0) ∧ (I.cost i univ = 0 ↔ ∀ e, I.v i e = 0) ∧
      (I.cost i univ = 0 → ∀ (α : ℝ) (A : M → N), I.cost i (bundle A i) ≤ α * WMMS I i) ∧
      (0 < I.cost i univ → 0 < WMMS I i) := by
  have hS : 0 < ∑ j, I.w j := Finset.sum_pos (fun j _ => hpos j) univ_nonempty
  have hcnn : ∀ S, 0 ≤ I.cost i S := fun S => Finset.sum_nonneg (fun e _ => hnn e)
  -- proportional lower bound
  have hlow : I.w i * I.cost i univ / ∑ j, I.w j ≤ WMMS I i := by
    unfold WMMS
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hpos i).le
    apply Finset.le_inf'; intro A _
    have hle : ∀ j, I.cost i (bundle A j) ≤ unfairness I i A * I.w j := by
      intro j
      have h := Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j)
      rw [div_le_iff₀ (hpos j)] at h; exact h
    have htot : I.cost i univ = ∑ j, I.cost i (bundle A j) := by
      unfold Instance.cost bundle; rw [← Finset.sum_fiberwise univ A]
    rw [div_le_iff₀ hS, htot, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hle j)
  -- upper bound: give everything to agent i
  have hup : WMMS I i ≤ I.cost i univ := by
    unfold WMMS
    have h1 : unfairness I i (fun _ => i) ≤ I.cost i univ / I.w i := by
      unfold unfairness
      apply Finset.sup'_le; intro k _
      by_cases hk : k = i
      · subst hk
        have : bundle (fun _ : M => k) k = univ := by ext e; simp [bundle]
        rw [this]
      · have : bundle (fun _ : M => i) k = ∅ := by ext e; simp [bundle, Ne.symm hk]
        rw [this]; simp only [Instance.cost, Finset.sum_empty, zero_div]
        exact div_nonneg (hcnn _) (hpos i).le
    calc I.w i * univ.inf' univ_nonempty (fun A => unfairness I i A)
        ≤ I.w i * unfairness I i (fun _ => i) :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ _)) (hpos i).le
      _ ≤ I.w i * (I.cost i univ / I.w i) := mul_le_mul_of_nonneg_left h1 (hpos i).le
      _ = I.cost i univ := by have := hpos i; field_simp
  have hlow0 : 0 ≤ I.w i * I.cost i univ / ∑ j, I.w j :=
    div_nonneg (mul_nonneg (hpos i).le (hcnn _)) hS.le
  have hz : I.cost i univ = 0 ↔ ∀ e, I.v i e = 0 := by
    unfold Instance.cost
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hnn e)]
    simp
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hz, fun h α A => ?_, fun h => ?_⟩
  · by_contra hne
    have hp : 0 < I.cost i univ := lt_of_le_of_ne (hcnn _) (Ne.symm hne)
    have : 0 < I.w i * I.cost i univ / ∑ j, I.w j := div_pos (mul_pos (hpos i) hp) hS
    linarith
  · linarith
  · have hW0 : WMMS I i = 0 := le_antisymm (by linarith) (by linarith)
    have hb : I.cost i (bundle A i) = 0 := by
      unfold Instance.cost; exact Finset.sum_eq_zero (fun e _ => (hz.1 h) e)
    rw [hb, hW0, mul_zero]
  · exact lt_of_lt_of_le (div_pos (mul_pos (hpos i) h) hS) hlow
