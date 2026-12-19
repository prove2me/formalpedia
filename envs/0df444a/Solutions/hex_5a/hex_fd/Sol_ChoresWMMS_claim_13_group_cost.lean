-- Prove2me | solution 1 for ChoresWMMS.claim_13_group_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:50:35.192666+00:00
-- url     : https://prove2.me/submissions/4c04c155-a48a-4ba4-b4d3-4cab9d993276

import Theorems.hex_29.hex_f2.Thm_ChoresWMMS_claim_13_share_split
import Theorems.hex_37.hex_6f.Thm_ChoresWMMS_thm4_instance_counts

open ChoresWMMS Finset

theorem solution (k : ℕ) (X : FractionalAllocation (T4Agent k) (T4Item k)) (p : ℕ)
    (hp : 2 ≤ p) (hpk : p + 1 ≤ k)
    (hzM : ∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 → T4.agentGroup a ≠ p →
      X.f a e = 0)
    (hzT : ∀ a e, (T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1) → T4.agentGroup a ≠ p →
      X.f a e = 0) :
    (1 - betaShare k X (p - 1)) *
        (∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 p e = true), T4.cost k p e) +
      (∑ e ∈ univ.filter (fun e : T4Item k => T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1),
        T4.cost k p e) +
      betaShare k X p *
        (∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 (p + 1) e = true), T4.cost k p e) ≤
    ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = p),
      fracCost (thm4Instance k) X a := by
  set G := univ.filter (fun a : T4Agent k => T4.agentGroup a = p) with hG
  set SM := univ.filter (fun e : T4Item k => T4.isM2 p e = true) with hSM
  set ST := univ.filter (fun e : T4Item k => T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1)
    with hST
  set SN := univ.filter (fun e : T4Item k => T4.isM2 (p + 1) e = true) with hSN
  have hwpos : ∀ j, 0 < T4.weight k j := by
    intro j; unfold T4.weight; split_ifs <;> positivity
  have hcnn : ∀ e, 0 ≤ T4.cost k p e := by
    intro e
    rcases e with u | ⟨g, q | q⟩
    · simp only [T4.cost]; split_ifs
      · norm_num
      · linarith [hwpos p]
    · simp only [T4.cost]; split_ifs <;> linarith [hwpos p, hwpos (g.val + 2)]
    · simp only [T4.cost]; split_ifs <;> linarith [hwpos p, hwpos (g.val + 2)]
  -- constant costs on SM and SN
  have hcM : ∀ e ∈ SM, T4.cost k p e = T4.weight k p := by
    intro e he
    have he' := (mem_filter.mp he).2
    rcases e with u | ⟨g, q | q⟩
    · simp [T4.isM2] at he'
    · simp [T4.isM2] at he'
    · simp only [T4.isM2, decide_eq_true_eq] at he'
      simp only [T4.cost]; rw [if_neg (by omega), if_pos he']
  have hcN : ∀ e ∈ SN, T4.cost k p e = T4.weight k (p + 1) / 2 := by
    intro e he
    have he' := (mem_filter.mp he).2
    rcases e with u | ⟨g, q | q⟩
    · simp [T4.isM2] at he'
    · simp [T4.isM2] at he'
    · simp only [T4.isM2, decide_eq_true_eq] at he'
      simp only [T4.cost]; rw [if_neg (by omega), if_neg (by omega), he']
  -- disjointness
  have hd1 : Disjoint SM ST := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    rcases e with u | ⟨g, q | q⟩
    · simp [T4.isM2] at h1'
    · simp [T4.isM2] at h1'
    · simp only [T4.isM2, decide_eq_true_eq] at h1'
      simp only [T4.itemGroup] at h2'; omega
  have hd2 : Disjoint (SM ∪ ST) SN := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h2' := (mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> have h1' := (mem_filter.mp h1).2
    · rcases e with u | ⟨g, q | q⟩
      · simp [T4.isM2] at h1'
      · simp [T4.isM2] at h1'
      · simp only [T4.isM2, decide_eq_true_eq] at h1' h2'; omega
    · rcases e with u | ⟨g, q | q⟩
      · simp [T4.isM2] at h2'
      · simp [T4.isM2] at h2'
      · simp only [T4.inB, decide_eq_true_eq, T4.itemGroup] at h1'
        simp only [T4.isM2, decide_eq_true_eq] at h2'
        rcases h1' with ⟨h1a, h1b⟩
        omega
  -- per-agent bound
  have hagent : ∀ a ∈ G,
      ∑ e ∈ SM, T4.cost k p e * X.f a e + ∑ e ∈ ST, T4.cost k p e * X.f a e +
        ∑ e ∈ SN, T4.cost k p e * X.f a e ≤ fracCost (thm4Instance k) X a := by
    intro a ha
    have hap : T4.agentGroup a = p := (mem_filter.mp ha).2
    have hfc : fracCost (thm4Instance k) X a = ∑ e, T4.cost k p e * X.f a e := by
      unfold fracCost thm4Instance; simp only [hap]
    rw [hfc, ← Finset.sum_union hd1, ← Finset.sum_union hd2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => mul_nonneg (hcnn e) (X.nonneg a e))
  have hsum := Finset.sum_le_sum hagent
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  refine le_trans (le_of_eq ?_) hsum
  -- the three parts
  have hNM : ((2 : ℝ) ^ k) ^ (p - 1) = (SM.card : ℝ) := by
    have := ((thm4_instance_counts k (by omega)).2.2.1 p hp (by omega)).2
    rw [hSM, this]; push_cast; ring
  have hNN : ((2 : ℝ) ^ k) ^ p = (SN.card : ℝ) := by
    have := ((thm4_instance_counts k (by omega)).2.2.1 (p + 1) (by omega) hpk).2
    rw [hSN, this]; push_cast; simp
  have partM : ∑ a ∈ G, ∑ e ∈ SM, T4.cost k p e * X.f a e =
      (1 - betaShare k X (p - 1)) * ∑ e ∈ SM, T4.cost k p e := by
    have hs := claim_13_share_split k X p hp (by omega) hzM
    rw [Finset.sum_congr rfl hcM, Finset.sum_const, nsmul_eq_mul]
    have : ∑ a ∈ G, ∑ e ∈ SM, T4.cost k p e * X.f a e =
        T4.weight k p * ∑ a ∈ G, ∑ e ∈ SM, X.f a e := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun e he => by rw [hcM e he])
    rw [this, hs, ← hNM]; ring
  have partT : ∑ a ∈ G, ∑ e ∈ ST, T4.cost k p e * X.f a e = ∑ e ∈ ST, T4.cost k p e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have he' := (mem_filter.mp he).2
    rw [← Finset.mul_sum]
    have hcol : ∑ a ∈ G, X.f a e = 1 := by
      rw [← X.sum_one e, hG, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs with h
      · rfl
      · exact (hzT a e he' h).symm
    rw [hcol, mul_one]
  have partN : ∑ a ∈ G, ∑ e ∈ SN, T4.cost k p e * X.f a e =
      betaShare k X p * ∑ e ∈ SN, T4.cost k p e := by
    rw [Finset.sum_congr rfl hcN, Finset.sum_const, nsmul_eq_mul]
    have : ∑ a ∈ G, ∑ e ∈ SN, T4.cost k p e * X.f a e =
        T4.weight k (p + 1) / 2 * ∑ a ∈ G, ∑ e ∈ SN, X.f a e := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun e he => by rw [hcN e he])
    have hb : betaShare k X p * ((2 : ℝ) ^ k) ^ p = ∑ a ∈ G, ∑ e ∈ SN, X.f a e := by
      unfold betaShare
      rw [div_mul_cancel₀ _ (by positivity)]
    rw [this, ← hb, hNN]; ring
  rw [partM, partT, partN]
