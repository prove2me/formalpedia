-- Prove2me | solution 1 for ParallelLotteries.budget_lp_two_support
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:55:11.932205+00:00
-- url     : https://prove2.me/submissions/5116bdbb-3857-468f-97d1-4afae3146a06

import Mathlib
import Definitions.hex_df.hex_d4.Def_ParallelLotteries_Budget

open ParallelLotteries

lemma parlot2_cost_eq {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (y : Fin n → ℝ) :
    cost k p y = (1 / (k : ℝ)) * ∑ i, y i * (1 / p i) := by
  unfold cost
  rw [Finset.filter_true_of_mem (fun i _ => hp i)]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma parlot2_sum_d {n : ℕ} (a b c : Fin n) (α β γ : ℝ) (g : Fin n → ℝ) :
    ∑ i, (Pi.single a α + Pi.single b β + Pi.single c γ : Fin n → ℝ) i * g i
      = α * g a + β * g b + γ * g c := by
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]

lemma parlot2_triple (wa wb wc va vb vc : ℝ) :
    ∃ α β γ : ℝ, α + β + γ = 0 ∧ α * wa + β * wb + γ * wc = 0 ∧
      0 ≤ α * va + β * vb + γ * vc ∧ (α < 0 ∨ β < 0 ∨ γ < 0) := by
  obtain ⟨α, β, γ, h1, h2, hne⟩ : ∃ α β γ : ℝ, α + β + γ = 0 ∧ α * wa + β * wb + γ * wc = 0 ∧
      (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) := by
    by_cases h : wa = wb
    · exact ⟨1, -1, 0, by ring, by rw [h]; ring, Or.inl one_ne_zero⟩
    · refine ⟨wc - wb, wa - wc, wb - wa, by ring, by ring, Or.inr (Or.inr ?_)⟩
      intro h'; exact h (by linarith)
  have hneg : ∀ α β γ : ℝ, α + β + γ = 0 → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) →
      (α < 0 ∨ β < 0 ∨ γ < 0) := by
    intro α β γ hs hn
    by_contra hc
    push Not at hc
    obtain ⟨ha, hb, hg⟩ := hc
    rcases hn with h | h | h <;> exact h (by linarith)
  by_cases hd : 0 ≤ α * va + β * vb + γ * vc
  · exact ⟨α, β, γ, h1, h2, hd, hneg α β γ h1 hne⟩
  · refine ⟨-α, -β, -γ, by linarith, by linarith, by linarith, hneg _ _ _ (by linarith) ?_⟩
    rcases hne with h | h | h
    · exact Or.inl (neg_ne_zero.mpr h)
    · exact Or.inr (Or.inl (neg_ne_zero.mpr h))
    · exact Or.inr (Or.inr (neg_ne_zero.mpr h))

lemma parlot2_reduce {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (v y : Fin n → ℝ)
    (hy : IsBudgetOptimal k p v y) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : y a ≠ 0) (hb : y b ≠ 0) (hc : y c ≠ 0) :
    ∃ z, IsBudgetOptimal k p v z ∧ (support z).card < (support y).card := by
  obtain ⟨⟨hy01, hysum, hycost⟩, hyopt⟩ := hy
  obtain ⟨α, β, γ, hs, hw, hv, hneg⟩ :=
    parlot2_triple (1 / p a) (1 / p b) (1 / p c) (v a) (v b) (v c)
  set d : Fin n → ℝ := Pi.single a α + Pi.single b β + Pi.single c γ with hd
  have hdval : ∀ j, d j = (Pi.single a α : Fin n → ℝ) j + (Pi.single b β : Fin n → ℝ) j +
      (Pi.single c γ : Fin n → ℝ) j := fun j => by
    rw [hd]; simp only [Pi.add_apply]
  have hda : d a = α := by simp [hdval, hab, hac]
  have hdb : d b = β := by simp [hdval, hab.symm, hbc]
  have hdc : d c = γ := by simp [hdval, hac.symm, hbc.symm]
  have hdzero : ∀ j, y j = 0 → d j = 0 := by
    intro j hj
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    have hjb : j ≠ b := fun h => hb (h ▸ hj)
    have hjc : j ≠ c := fun h => hc (h ▸ hj)
    simp [hdval, hja, hjb, hjc]
  have hN : (Finset.univ.filter (fun i => d i < 0)).Nonempty := by
    rcases hneg with h | h | h
    · exact ⟨a, by simp [hda, h]⟩
    · exact ⟨b, by simp [hdb, h]⟩
    · exact ⟨c, by simp [hdc, h]⟩
  obtain ⟨i0, hi0N, hi0min⟩ := Finset.exists_min_image _ (fun i => y i / -d i) hN
  have hi0 : d i0 < 0 := (Finset.mem_filter.mp hi0N).2
  set t := y i0 / -d i0 with ht
  have ht0 : 0 ≤ t := div_nonneg (hy01 i0).1 (by linarith)
  set z : Fin n → ℝ := fun i => y i + t * d i with hz
  have hlin : ∀ g : Fin n → ℝ, ∑ i, z i * g i = ∑ i, y i * g i + t * ∑ i, d i * g i := by
    intro g
    simp only [hz, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hd1 : ∑ i, d i * (1 : ℝ) = 0 := by
    rw [hd, parlot2_sum_d]; linarith
  have hdw : ∑ i, d i * (1 / p i) = 0 := by
    rw [hd, parlot2_sum_d]; linarith
  have hdv : 0 ≤ ∑ i, d i * v i := by
    rw [hd, parlot2_sum_d]; linarith
  have hzsum : ∑ i, z i = ∑ i, y i := by
    have := hlin (fun _ => 1)
    simp only [mul_one] at this hd1
    rw [this, hd1, mul_zero, add_zero]
  have hznn : ∀ j, 0 ≤ z j := by
    intro j
    show 0 ≤ y j + t * d j
    by_cases hj : d j < 0
    · have hle := hi0min j (by simp [hj])
      have : t * -d j ≤ y j := (le_div_iff₀ (by linarith)).mp hle
      linarith
    · push Not at hj
      have := mul_nonneg ht0 hj
      linarith [(hy01 j).1]
  have hzfeas : IsBudgetFeasible k p z := by
    refine ⟨fun j => ⟨hznn j, ?_⟩, by linarith, ?_⟩
    · have := Finset.single_le_sum (fun i _ => hznn i) (Finset.mem_univ j)
      linarith
    · rw [parlot2_cost_eq p hp] at hycost ⊢
      rw [hlin, hdw, mul_zero, add_zero]; exact hycost
  refine ⟨z, ⟨hzfeas, fun w hw => ?_⟩, ?_⟩
  · have := hyopt w hw
    rw [hlin]; nlinarith
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i0, ?_, ?_⟩
      · simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; exact (ne_of_lt hi0) (hdzero i0 h)
      · simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        show y i0 + t * d i0 = 0
        have hne : d i0 ≠ 0 := ne_of_lt hi0
        rw [ht]; field_simp; ring
    · intro j
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hzj hyj
      apply hzj
      show y j + t * d j = 0
      rw [hyj, hdzero j hyj]; ring

lemma parlot2_exists_opt {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (v : Fin n → ℝ) :
    ∃ y, IsBudgetOptimal k p v y := by
  set S : Set (Fin n → ℝ) := {y | IsBudgetFeasible k p y} with hS
  have hclosed : IsClosed S := by
    have : S = (⋂ i, {y : Fin n → ℝ | 0 ≤ y i}) ∩ (⋂ i, {y : Fin n → ℝ | y i ≤ 1}) ∩
        {y | ∑ i, y i ≤ 1} ∩ {y | (1 / (k : ℝ)) * ∑ i, y i * (1 / p i) ≤ 1} := by
      ext y
      simp only [hS, IsBudgetFeasible, parlot2_cost_eq p hp, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter, forall_and, and_assoc]
    rw [this]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  have hsub : S ⊆ Set.Icc 0 1 := fun y hy => ⟨fun i => (hy.1 i).1, fun i => (hy.1 i).2⟩
  have hcpt : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hne : S.Nonempty := ⟨0, by
    refine ⟨fun i => ⟨le_refl _, zero_le_one⟩, by simp, ?_⟩
    rw [parlot2_cost_eq p hp]; simp⟩
  obtain ⟨y, hyS, hymax⟩ := hcpt.exists_isMaxOn hne
    (f := fun y : Fin n → ℝ => ∑ i, y i * v i) (by fun_prop)
  exact ⟨y, hyS, fun z hz => hymax hz⟩

theorem solution {n k : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (v : Fin n → ℝ) :
    ∃ y : Fin n → ℝ, ParallelLotteries.IsBudgetOptimal k p v y ∧
      (ParallelLotteries.support y).card ≤ 2 := by
  have hp0 : ∀ i, 0 < p i := fun i => (hp i).1
  have hex : ∃ m, ∃ y, IsBudgetOptimal k p v y ∧ (support y).card = m := by
    obtain ⟨y, hy⟩ := parlot2_exists_opt p hp0 v
    exact ⟨_, y, hy, rfl⟩
  classical
  obtain ⟨y, hy, hym⟩ := Nat.find_spec hex
  refine ⟨y, hy, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  obtain ⟨z, hz, hzc⟩ := parlot2_reduce p hp0 v y hy a b c hab hac hbc ha hb hc
  exact Nat.find_min hex (hym ▸ hzc) ⟨z, hz, rfl⟩
