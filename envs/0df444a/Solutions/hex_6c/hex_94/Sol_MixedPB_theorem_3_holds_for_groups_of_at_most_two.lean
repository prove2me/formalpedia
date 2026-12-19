-- Prove2me | solution 1 for MixedPB.theorem_3_holds_for_groups_of_at_most_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:45:00.060587+00:00
-- url     : https://prove2.me/submissions/9d875a0b-825e-4143-86ba-cdd79420c166

import Theorems.hex_cb.hex_8d.Thm_MixedPB_greedy_low_support_picks_cost_lt_rejected
import Theorems.hex_27.hex_6b.Thm_MixedPB_mes_ejr_plus_core_individual
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.T3Small

open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem vs_eq (I : Instance n P) (i : Fin n) (S : Finset P) :
    voterSatisfaction I I.cost i S = costSatisfaction I i S := by
  unfold voterSatisfaction costSatisfaction costSet
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- The Equal-Split overcharge bound for groups of at most two voters. -/
theorem pay_bound (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) (k : ℕ)
    (hk : k ≤ 2) (hkp : k ≤ (supporters I p).card) :
    (k : ℝ) * equalSplitPayment I pre i ≤ costSet I (pre ∩ I.approvals i) +
      costSet I (pre.filter fun q => (supporters I q).card < (supporters I p).card) := by
  have hsub : (pre ∩ I.approvals i).filter (fun q => (supporters I q).card < (supporters I p).card)
      ⊆ pre.filter fun q => (supporters I q).card < (supporters I p).card := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_inter] at hq
    exact Finset.mem_filter.2 ⟨hq.1.1, hq.2⟩
  have hle2 : costSet I ((pre ∩ I.approvals i).filter
      (fun q => (supporters I q).card < (supporters I p).card)) ≤
      costSet I (pre.filter fun q => (supporters I q).card < (supporters I p).card) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => (I.cost_pos q).le
  refine le_trans ?_ (add_le_add (le_refl _) hle2)
  unfold equalSplitPayment costSet
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have hc := (I.cost_pos q).le
  set m := (supporters I q).card with hm
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · rcases Nat.lt_or_ge m 1 with hm1 | hm1
    · have : m = 0 := by omega
      rw [this]; simp only [Nat.cast_zero, div_zero, mul_zero]
      split_ifs <;> linarith
    · have hm1' : m = 1 := by omega
      rw [hm1']
      simp only [Nat.cast_one, div_one]
      by_cases hk2 : k = 2
      · rw [if_pos (by omega)]; rw [hk2]; push_cast; linarith
      · have : k ≤ 1 := by omega
        have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast this
        split_ifs <;> nlinarith
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
    have : (k : ℝ) * (I.cost q / m) ≤ I.cost q := by
      rw [mul_div_assoc', div_le_iff₀ hmpos]; nlinarith
    split_ifs <;> linarith

end MixedPB.T3Small

open MixedPB MixedPB.T3Small in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ 2)
    (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = 2) :
    ∃ i ∈ N', αE * (N'.card : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + costSet I Q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨L, ⟨hL1, _⟩, hαE⟩ := hmin
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hthr : αE * (N'.card : ℝ) * I.budget / (n : ℝ) = (N'.card : ℝ) * L := by
    rw [hαE]; field_simp
  rw [hthr] at hcon
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hQc
  have hx := hQ (by simp : x ∈ ({x, y} : Finset P))
  have hy := hQ (by simp : y ∈ ({x, y} : Finset P))
  have hcQ : costSet I {x, y} = I.cost x + I.cost y := by
    rw [costSet, Finset.sum_pair hxy]
  rw [hcQ] at hcon
  -- the key claim for the cheaper project `p` and the other project `p'`
  have key : ∀ p p' : P, p ∈ commonApproved I N' \ Pstar → I.cost p ≤ I.cost p' →
      (∀ i ∈ N', costSatisfaction I i Pstar + I.cost p + I.cost p' ≤ (N'.card : ℝ) * L) →
      False := by
    intro p p' hp hle hviol
    rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter] at hp
    have hN'p : N' ⊆ supporters I p := fun i hi => by
      simp [supporters]; exact hp.1.2 i hi
    have hkp : N'.card ≤ (supporters I p).card := Finset.card_le_card hN'p
    obtain ⟨u, hrun, hterm, hch⟩ := hmes
    have hmono : ∀ s t : MESState n P, MESRun I I.cost s t → s.chosen ⊆ t.chosen := by
      intro s t hst
      induction hst with
      | refl s => exact le_rfl
      | step s t u q ρ _ ht _ ih =>
        subst ht; exact (Finset.subset_insert _ _).trans ih
    have hppre : p ∉ pre := fun hpre => hp.2 (by rw [← hch]; exact hmono _ _ hrun hpre)
    have hlow := greedy_low_support_picks_cost_lt_rejected I v B_G ∅ pre hgreedy
      (by simp [costSet]; exact hBG) p hppre
    simp only [Finset.sdiff_empty] at hlow
    apply mes_ejr_plus_core_individual I pre b hb0 u hrun hterm p (by rw [hch]; exact hp.2)
      N' hne hN'p
    intro i hi
    rw [vs_eq, vs_eq, hch]
    have hpb := pay_bound I pre p i N'.card hcard hkp
    have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
    have hLi := hL1 i
    have hv := hviol i hi
    have hk0 : (0 : ℝ) ≤ N'.card := by positivity
    have hpre_le : (N'.card : ℝ) * π i ≤ costSatisfaction I i pre + I.cost p' := by
      rw [hπi]; unfold costSatisfaction; linarith
    nlinarith
  rcases le_total (I.cost x) (I.cost y) with hle | hle
  · exact key x y hx hle (fun i hi => by linarith [hcon i hi])
  · exact key y x hy hle (fun i hi => by linarith [hcon i hi])
