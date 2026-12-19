-- Prove2me | solution 1 for MixedPB.bos_two_voters_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:33:03.626476+00:00
-- url     : https://prove2.me/submissions/868a2862-17db-43f2-8375-c645fccf99b5

import Theorems.hex_c9.hex_fb.Thm_MixedPB_bos_run_properties
import Theorems.hex_16.hex_90.Thm_MixedPB_bos_total_charge_between_alpha_cost_and_cost
import Theorems.hex_0a.hex_71.Thm_MixedPB_bos_two_voters_individual_ejr_plus
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace BOSTwoFullAux
variable {P : Type*} [Fintype P] [DecidableEq P]

lemma costSet_mono (I : Instance 2 P) {S T : Finset P} (h : S ⊆ T) :
    costSet I S ≤ costSet I T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun q _ _ => (I.cost_pos q).le

/-- If every selected project is approved by `l`, the selection's cost is `l`'s satisfaction. -/
lemma cost_eq_sat (I : Instance 2 P) (l : Fin 2) (S : Finset P) (h : ∀ q ∈ S, q ∈ I.approvals l) :
    costSet I S = costSet I (S ∩ I.approvals l) := by
  congr 1; ext q; simp only [Finset.mem_inter]; exact ⟨fun hq => ⟨hq, h q hq⟩, fun hq => hq.1⟩

lemma supp_single (I : Instance 2 P) (k l : Fin 2) (hall : ∀ m : Fin 2, m = k ∨ m = l)
    (q : P) (hq : q ∉ I.approvals l) : supporters I q = {k} := by
  obtain ⟨m, hm⟩ := I.support_nonempty q
  ext x
  unfold supporters
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hx
    rcases hall x with rfl | rfl
    · rfl
    · exact absurd hx hq
  · rintro rfl
    have hm' : q ∈ I.approvals m := (Finset.mem_filter.mp hm).2
    rcases hall m with rfl | rfl
    · exact hm'
    · exact absurd hm' hq

/-- A single-supporter project never has BOS ratio below `1`. -/
lemma single_ratio (I : Instance 2 P) (b : Fin 2 → ℝ) (q : P) (k : Fin 2)
    (hsupp : supporters I q = {k}) (α ρ : ℝ) (h : BOSAffordable I b q α ρ) : 1 ≤ ρ / α := by
  obtain ⟨hα0, hα1, hρ, heq⟩ := h
  rw [hsupp, Finset.sum_singleton] at heq
  have hc := I.cost_pos q
  have h1 : α * I.cost q ≤ α * ρ * I.cost q := by have := min_le_right (b k) (α * ρ * I.cost q); linarith
  have hρ1 : 1 ≤ ρ := by
    by_contra hlt; push_neg at hlt
    have : α * ρ * I.cost q < α * 1 * I.cost q :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hα0) hc
    linarith
  rw [le_div_iff₀ hα0]; linarith

/-- A single-supporter project of a voter without budget is not BOS-affordable. -/
lemma single_broke (I : Instance 2 P) (b : Fin 2 → ℝ) (q : P) (k : Fin 2)
    (hsupp : supporters I q = {k}) (hk : b k ≤ 0) (α ρ : ℝ) (h : BOSAffordable I b q α ρ) :
    False := by
  obtain ⟨hα0, _, _, heq⟩ := h
  rw [hsupp, Finset.sum_singleton] at heq
  have := min_le_left (b k) (α * ρ * I.cost q)
  have := mul_pos hα0 (I.cost_pos q)
  linarith

lemma water (s g c : ℝ) (hs : 0 < s) (hsg : s ≤ g) (hsum : c ≤ s + g) (hc : 0 < c) :
    ∃ x, 0 ≤ x ∧ x < c ∧ min s x + min g x = c := by
  refine ⟨max (c / 2) (c - s), le_trans (by linarith) (le_max_left _ _),
    max_lt (by linarith) (by linarith), ?_⟩
  by_cases h2 : c / 2 ≤ s
  · rw [max_eq_left (by linarith), min_eq_right h2, min_eq_right (by linarith)]; ring
  · push_neg at h2
    rw [max_eq_right (by linarith), min_eq_left (by linarith), min_eq_right (by linarith)]; ring

/-- A project approved by both voters has a certificate of ratio below `1` while both voters
have positive budget and their budgets sum to at least its cost. -/
lemma shared_ratio (I : Instance 2 P) (b : Fin 2 → ℝ) (p : P)
    (hsupp : supporters I p = Finset.univ) (h0 : 0 < b 0) (h1 : 0 < b 1)
    (hsum : I.cost p ≤ b 0 + b 1) : ∃ α ρ, BOSAffordable I b p α ρ ∧ ρ / α < 1 := by
  have hc := I.cost_pos p
  obtain ⟨x, hx0, hxc, hx⟩ : ∃ x, 0 ≤ x ∧ x < I.cost p ∧ min (b 0) x + min (b 1) x = I.cost p := by
    rcases le_total (b 0) (b 1) with h | h
    · exact water _ _ _ h0 h hsum hc
    · obtain ⟨x, a, b', e⟩ := water _ _ _ h1 h (by linarith) hc
      exact ⟨x, a, b', by linarith⟩
  refine ⟨1, x / I.cost p, ⟨one_pos, le_rfl, div_nonneg hx0 hc.le, ?_⟩, ?_⟩
  · have hxx : 1 * (x / I.cost p) * I.cost p = x := by rw [one_mul, div_mul_cancel₀ _ hc.ne']
    rw [hsupp, Fin.sum_univ_two, hxx, one_mul, hx]
  · rw [div_one, div_lt_one hc]; exact hxc

/-- The run invariant: everything bought so far is approved by both voters, or some voter is
out of budget and everything bought so far is approved by the other voter. -/
def Inv (I : Instance 2 P) (b : Fin 2 → ℝ) (S : Finset P) : Prop :=
  (∀ q ∈ S, q ∈ I.approvals 0 ∧ q ∈ I.approvals 1) ∨
  (b 0 ≤ 0 ∧ ∀ q ∈ S, q ∈ I.approvals 1) ∨ (b 1 ≤ 0 ∧ ∀ q ∈ S, q ∈ I.approvals 0)

lemma hall01 : ∀ m : Fin 2, m = 0 ∨ m = 1 := by intro m; fin_cases m <;> simp
lemma hall10 : ∀ m : Fin 2, m = 1 ∨ m = 0 := by intro m; fin_cases m <;> simp

lemma update_nonpos (I : Instance 2 P) (b : Fin 2 → ℝ) (q : P) (ρ : ℝ) (hρ : 0 ≤ ρ) (k : Fin 2)
    (hk : b k ≤ 0) : bosUpdate I b q ρ k ≤ 0 := by
  unfold bosUpdate; split_ifs
  · exact max_le le_rfl (by nlinarith [mul_nonneg hρ (I.cost_pos q).le])
  · exact hk

lemma update_nonneg (I : Instance 2 P) (b : Fin 2 → ℝ) (hb : ∀ k, 0 ≤ b k) (q : P) (ρ : ℝ)
    (k : Fin 2) : 0 ≤ bosUpdate I b q ρ k := by
  unfold bosUpdate; split_ifs
  · exact le_max_left _ _
  · exact hb k

/-- One BOS step lowers the total budget by at most the project's cost. -/
lemma update_sum (I : Instance 2 P) (b : Fin 2 → ℝ) (hb : ∀ k, 0 ≤ b k) (q : P) (α ρ : ℝ)
    (h : BOSAffordable I b q α ρ) :
    b 0 + b 1 - I.cost q ≤ bosUpdate I b q ρ 0 + bosUpdate I b q ρ 1 := by
  obtain ⟨hα0, hα1, hρ, heq⟩ := h
  have hch := (bos_total_charge_between_alpha_cost_and_cost I b hb q α ρ hα0 hα1 hρ heq).2
  have hterm : ∀ k, bosUpdate I b q ρ k
      = b k - (if k ∈ supporters I q then b k - max 0 (b k - ρ * I.cost q) else 0) := by
    intro k; unfold bosUpdate; split_ifs <;> ring
  have : ∑ k, bosUpdate I b q ρ k = ∑ k, b k - ∑ k ∈ supporters I q, (b k - max 0 (b k - ρ * I.cost q)) := by
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at this
  linarith

lemma key (I : Instance 2 P) (p : P) (hp0 : p ∈ I.approvals 0) (hp1 : p ∈ I.approvals 1)
    (B : ℝ) (b : Fin 2 → ℝ) (S : Finset P) (bf : Fin 2 → ℝ) (T : Finset P)
    (h : BOSRun I B b S bf T) :
    (∀ k, 0 ≤ b k) → Inv I b S → AffordableAt I B S p → B ≤ b 0 + b 1 + costSet I S →
      costSatisfaction I 0 T + I.cost p ≤ B → costSatisfaction I 1 T + I.cost p ≤ B →
      p ∉ T → False := by
  have hc := I.cost_pos p
  have hsuppP : supporters I p = Finset.univ := by
    ext k; unfold supporters
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hall01 k with rfl | rfl
    · exact hp0
    · exact hp1
  induction h with
  | stop b S hstop =>
    intro hb _ hpaff hsum _ _ _
    rcases hstop with hex | hnone
    · have := hex p hpaff.1; linarith [hpaff.2]
    · have h0 := hnone p hpaff 0 (by rw [hsuppP]; exact Finset.mem_univ _)
      have h1 := hnone p hpaff 1 (by rw [hsuppP]; exact Finset.mem_univ _)
      linarith [hpaff.2]
  | step b S bf T q α ρ haffq hbos hmin hrest ih =>
    intro hb hinv hpaff hsum hv0 hv1 hpT
    have hb' := update_nonneg I b hb q ρ
    obtain ⟨hsubT, -, -, -⟩ := bos_run_properties I B _ bf _ T hrest hb'
    have hqp : q ≠ p := by
      rintro rfl; exact hpT (hsubT (Finset.mem_insert_self _ _))
    have hρ := hbos.2.2.1
    have hbsum : I.cost p ≤ b 0 + b 1 := by linarith [hpaff.2]
    -- the invariant is preserved by the step
    have hinv' : Inv I (bosUpdate I b q ρ) (insert q S) := by
      -- case: some voter is broke
      have broke : ∀ k l : Fin 2, (∀ m : Fin 2, m = k ∨ m = l) → b k ≤ 0 →
          (∀ q' ∈ S, q' ∈ I.approvals l) →
          bosUpdate I b q ρ k ≤ 0 ∧ ∀ q' ∈ insert q S, q' ∈ I.approvals l := by
        intro k l hkl hk hS
        refine ⟨update_nonpos I b q ρ hρ k hk, ?_⟩
        intro q' hq'
        rcases Finset.mem_insert.mp hq' with rfl | hq'
        · by_contra hql
          exact single_broke I b q' k (supp_single I k l hkl q' hql) hk α ρ hbos
        · exact hS q' hq'
      rcases hinv with hall | ⟨h0, hS⟩ | ⟨h1, hS⟩
      · by_cases h0 : b 0 ≤ 0
        · exact Or.inr (Or.inl (broke 0 1 hall01 h0 fun q' hq' => (hall q' hq').2))
        by_cases h1 : b 1 ≤ 0
        · exact Or.inr (Or.inr (broke 1 0 hall10 h1 fun q' hq' => (hall q' hq').1))
        push_neg at h0 h1
        -- both voters have budget: only projects of ratio below 1, hence shared ones
        obtain ⟨α', ρ', hcert, hr'⟩ := shared_ratio I b p hsuppP h0 h1 hbsum
        have hlt : ρ / α < 1 := lt_of_le_of_lt (hmin p α' ρ' hpaff hcert) hr'
        refine Or.inl fun q' hq' => ?_
        rcases Finset.mem_insert.mp hq' with rfl | hq'
        · by_contra hboth
          rw [not_and_or] at hboth
          rcases hboth with hn | hn
          · have := single_ratio I b q' 1 (supp_single I 1 0 hall10 q' hn) α ρ hbos; linarith
          · have := single_ratio I b q' 0 (supp_single I 0 1 hall01 q' hn) α ρ hbos; linarith
        · exact hall q' hq'
      · exact Or.inr (Or.inl (broke 0 1 hall01 h0 hS))
      · exact Or.inr (Or.inr (broke 1 0 hall10 h1 hS))
    have hsum' : B ≤ bosUpdate I b q ρ 0 + bosUpdate I b q ρ 1 + costSet I (insert q S) := by
      have := update_sum I b hb q α ρ hbos
      have hcins : costSet I (insert q S) = costSet I S + I.cost q := by
        unfold costSet; rw [Finset.sum_insert haffq.1]; ring
      rw [hcins]; linarith
    have hpS' : p ∉ insert q S := by
      rw [Finset.mem_insert, not_or]; exact ⟨fun h => hqp h.symm, hpaff.1⟩
    by_cases hp' : costSet I (insert q S) + I.cost p ≤ B
    · exact ih hb' hinv' ⟨hpS', hp'⟩ hsum' hv0 hv1 hpT
    · push_neg at hp'
      have hl : ∃ l : Fin 2, ∀ q' ∈ insert q S, q' ∈ I.approvals l := by
        rcases hinv' with hall | ⟨_, hS⟩ | ⟨_, hS⟩
        · exact ⟨0, fun q' hq' => (hall q' hq').1⟩
        · exact ⟨1, hS⟩
        · exact ⟨0, hS⟩
      obtain ⟨l, hl⟩ := hl
      have hA : costSet I (insert q S ∩ I.approvals l) ≤ costSatisfaction I l T :=
        costSet_mono I (Finset.inter_subset_inter_right hsubT)
      rw [cost_eq_sat I l _ hl] at hp'
      rcases hall01 l with rfl | rfl <;> linarith

end BOSTwoFullAux

open BOSTwoFullAux in
theorem solution {P : Type*} [Fintype P] [DecidableEq P] (I : Instance 2 P) (Q : Finset P)
    (hQ : IsBOSOutcome I I.budget (fun _ => I.budget / 2) ∅ Q) :
    EJRPlus I 1 Q := by
  have hind := bos_two_voters_individual_ejr_plus I Q hQ
  obtain ⟨bf, hrun⟩ := hQ
  intro N' hN' p hp
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hpc, hpQ⟩ := hp
  have hpN : ∀ i ∈ N', p ∈ I.approvals i := (Finset.mem_filter.mp hpc).2
  -- N' is {0}, {1} or {0, 1}
  by_cases h0 : (0 : Fin 2) ∈ N'
  · by_cases h1 : (1 : Fin 2) ∈ N'
    · have hN : N' = Finset.univ := by
        ext k; simp only [Finset.mem_univ, iff_true]
        rcases hall01 k with rfl | rfl
        · exact h0
        · exact h1
      subst hN
      by_contra hcon
      push_neg at hcon
      rw [Finset.card_univ, Fintype.card_fin] at hcon
      have hv0 := hcon 0 (Finset.mem_univ _)
      have hv1 := hcon 1 (Finset.mem_univ _)
      norm_num at hv0 hv1
      have hb0 : ∀ k : Fin 2, 0 ≤ (fun _ => I.budget / 2) k := fun _ => by
        have := I.budget_pos; positivity
      have hc := I.cost_pos p
      have hsat : 0 ≤ costSatisfaction I 0 Q := Finset.sum_nonneg fun q _ => (I.cost_pos q).le
      exact key I p (hpN 0 h0) (hpN 1 h1) I.budget _ ∅ bf Q hrun hb0
        (Or.inl fun q hq => absurd hq (Finset.notMem_empty _))
        ⟨Finset.notMem_empty _, by simp [costSet]; linarith⟩
        (by simp [costSet])
        (by linarith) (by linarith) hpQ
    · have hN : N' = {0} := by
        ext k; simp only [Finset.mem_singleton]
        constructor
        · intro hk; rcases hall01 k with rfl | rfl
          · rfl
          · exact absurd hk h1
        · rintro rfl; exact h0
      subst hN
      refine ⟨0, Finset.mem_singleton_self _, ?_⟩
      have := hind 0 p (Finset.mem_sdiff.mpr ⟨hpN 0 h0, hpQ⟩)
      rw [Finset.card_singleton]; norm_num; linarith
  · obtain ⟨k, hk⟩ := hN'
    have hk1 : k = 1 := by
      rcases hall01 k with rfl | rfl
      · exact absurd hk h0
      · rfl
    subst hk1
    have hN : N' = {1} := by
      ext m; simp only [Finset.mem_singleton]
      constructor
      · intro hm; rcases hall01 m with rfl | rfl
        · exact absurd hm h0
        · rfl
      · rintro rfl; exact hk
    subst hN
    refine ⟨1, Finset.mem_singleton_self _, ?_⟩
    have := hind 1 p (Finset.mem_sdiff.mpr ⟨hpN 1 hk, hpQ⟩)
    rw [Finset.card_singleton]; norm_num; linarith
