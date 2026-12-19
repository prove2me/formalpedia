-- Prove2me | solution 1 for ChoresWMMS.claim_13_lp_first
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:59:19.601628+00:00
-- url     : https://prove2.me/submissions/5120deaf-8cd3-4509-8e1f-e0043232219f

import Theorems.hex_86.hex_56.Thm_ChoresWMMS_claim_13_base
import Theorems.hex_8b.hex_31.Thm_ChoresWMMS_group_average_ratio
import Theorems.hex_37.hex_6f.Thm_ChoresWMMS_thm4_instance_counts

open ChoresWMMS Finset

theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (X : FractionalAllocation (T4Agent k) (T4Item k))
    (hzB : ∀ a e, T4.inB 2 e = true → T4.agentGroup a ≠ 1 → X.f a e = 0) :
    ∃ a, T4.agentGroup a = 1 ∧
      3 / 2 - 1 / (2 : ℝ) ^ k + betaShare k X 1 * (1 / 2) ≤
        fracCost (thm4Instance k) X a / T4.weight k 1 := by
  have he2 : ε ^ 2 < 1 := by nlinarith
  have h4 : (4 : ℝ) < 4 / ε ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hk5 : 4 < k := by exact_mod_cast lt_trans h4 hk
  obtain ⟨hB2, hM2, -⟩ := claim_13_base ε hε0 hε1 k hk
  set G := univ.filter (fun a : T4Agent k => T4.agentGroup a = 1) with hG
  set SB := univ.filter (fun e : T4Item k => T4.inB 2 e = true) with hSB
  set SN := univ.filter (fun e : T4Item k => T4.isM2 2 e = true) with hSN
  have hwpos : ∀ j, 0 < T4.weight k j := by
    intro j; unfold T4.weight; split_ifs <;> positivity
  have hcnn : ∀ j e, 0 ≤ T4.cost k j e := by
    intro j e
    rcases e with u | ⟨g, q | q⟩
    · simp only [T4.cost]; split_ifs
      · norm_num
      · linarith [hwpos j]
    · simp only [T4.cost]; split_ifs <;> linarith [hwpos j, hwpos (g.val + 2)]
    · simp only [T4.cost]; split_ifs <;> linarith [hwpos j, hwpos (g.val + 2)]
  have hV : (thm4Instance k).Valid := ⟨fun a => hwpos _, fun a e => hcnn _ _⟩
  have hcN : ∀ e ∈ SN, T4.cost k 1 e = T4.weight k 2 / 2 := by
    intro e he
    have he' := (mem_filter.mp he).2
    rcases e with u | ⟨g, q | q⟩
    · simp [T4.isM2] at he'
    · simp [T4.isM2] at he'
    · simp only [T4.isM2, decide_eq_true_eq] at he'
      simp only [T4.cost]; rw [if_neg (by omega), if_neg (by omega), he']
  have hd : Disjoint SB SN := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    rcases e with u | ⟨g, q | q⟩
    · simp [T4.isM2] at h2'
    · simp [T4.isM2] at h2'
    · simp only [T4.isM2, decide_eq_true_eq] at h2'
      simp only [T4.inB, decide_eq_true_eq] at h1'; omega
  have hcnt := (thm4_instance_counts k (by omega)).1 1 le_rfl (by omega)
  have hw1 : T4.weight k 1 = 1 := by simp [T4.weight]
  have hWsum : ∑ b ∈ G, (thm4Instance k).w b = 1 := by
    have : ∀ b ∈ G, (thm4Instance k).w b = 1 := by
      intro b hb; simp [thm4Instance, (mem_filter.mp hb).2, hw1]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hG, hcnt]; simp
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos, hG, hcnt]; simp
  -- group cost bound
  have hagent : ∀ b ∈ G, ∑ e ∈ SB, T4.cost k 1 e * X.f b e +
      ∑ e ∈ SN, T4.cost k 1 e * X.f b e ≤ fracCost (thm4Instance k) X b := by
    intro b hb
    have hb1 : T4.agentGroup b = 1 := (mem_filter.mp hb).2
    have hfc : fracCost (thm4Instance k) X b = ∑ e, T4.cost k 1 e * X.f b e := by
      unfold fracCost thm4Instance; simp only [hb1]
    rw [hfc, ← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => mul_nonneg (hcnn 1 e) (X.nonneg b e))
  have hsum := Finset.sum_le_sum hagent
  rw [Finset.sum_add_distrib] at hsum
  have partB : ∑ b ∈ G, ∑ e ∈ SB, T4.cost k 1 e * X.f b e = ∑ e ∈ SB, T4.cost k 1 e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have he' := (mem_filter.mp he).2
    rw [← Finset.mul_sum]
    have hcol : ∑ b ∈ G, X.f b e = 1 := by
      rw [← X.sum_one e, hG, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs with h
      · rfl
      · exact (hzB b e he' h).symm
    rw [hcol, mul_one]
  have hNN : ((2 : ℝ) ^ k) ^ 1 = (SN.card : ℝ) := by
    have := ((thm4_instance_counts k (by omega)).2.2.1 2 le_rfl (by omega)).2
    rw [hSN, this]; push_cast; simp
  have partN : ∑ b ∈ G, ∑ e ∈ SN, T4.cost k 1 e * X.f b e =
      betaShare k X 1 * ∑ e ∈ SN, T4.cost k 1 e := by
    rw [Finset.sum_congr rfl hcN, Finset.sum_const, nsmul_eq_mul]
    have : ∑ b ∈ G, ∑ e ∈ SN, T4.cost k 1 e * X.f b e =
        T4.weight k 2 / 2 * ∑ b ∈ G, ∑ e ∈ SN, X.f b e := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun e he => by rw [hcN e he])
    have hb : betaShare k X 1 * ((2 : ℝ) ^ k) ^ 1 = ∑ b ∈ G, ∑ e ∈ SN, X.f b e := by
      unfold betaShare
      rw [div_mul_cancel₀ _ (by positivity)]
    rw [this, ← hb, hNN]; ring
  rw [partB, partN, hB2, hM2] at hsum
  obtain ⟨a, ha, hav⟩ := (group_average_ratio (thm4Instance k) hV X.f G hGne).1
  have ha1 : T4.agentGroup a = 1 := (mem_filter.mp ha).2
  refine ⟨a, ha1, ?_⟩
  have hwa : (thm4Instance k).w a = T4.weight k 1 := by simp [thm4Instance, ha1]
  rw [hWsum, hwa, div_one] at hav
  unfold fracCost at hsum ⊢
  linarith
