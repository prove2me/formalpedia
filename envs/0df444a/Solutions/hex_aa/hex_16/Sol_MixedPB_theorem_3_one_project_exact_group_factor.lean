-- Prove2me | solution 1 for MixedPB.theorem_3_one_project_exact_group_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:11:56.99293+00:00
-- url     : https://prove2.me/submissions/316a7a5a-1d25-41e7-bfe9-6ee475982192

import Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
import Theorems.hex_03.hex_51.Thm_MixedPB_mes_rate_threshold_potential
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.T3Exact

open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem vs_eq (I : Instance n P) (i : Fin n) (S : Finset P) :
    voterSatisfaction I I.cost i S = costSatisfaction I i S := by
  unfold voterSatisfaction costSatisfaction costSet
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- Low-support Equal-Split payment of voter `i`, relative to project `p`. -/
noncomputable def low (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) : ℝ :=
  ∑ q ∈ (pre.filter fun q => (supporters I q).card < (supporters I p).card) ∩ I.approvals i,
    I.cost q / ((supporters I q).card : ℝ)

theorem low_nonneg (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) :
    0 ≤ low I pre p i :=
  Finset.sum_nonneg fun q _ => div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)

/-- For a group size `g ≤ |N_p|`: `g π_i ≤ c(A_i ∩ P₀) + g · low_i`. -/
theorem pay_bound (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) (g : ℕ)
    (hg : g ≤ (supporters I p).card) :
    (g : ℝ) * equalSplitPayment I pre i ≤
      costSet I (pre ∩ I.approvals i) + (g : ℝ) * low I pre p i := by
  have hlow : low I pre p i = ∑ q ∈ pre ∩ I.approvals i,
      (if (supporters I q).card < (supporters I p).card then
        I.cost q / ((supporters I q).card : ℝ) else 0) := by
    unfold low
    rw [← Finset.sum_filter]
    congr 1
    ext q; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  rw [hlow]
  unfold equalSplitPayment costSet
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  have hc := (I.cost_pos q).le
  set m := (supporters I q).card with hm
  by_cases hlt : m < (supporters I p).card
  · rw [if_pos hlt]; linarith
  · rw [if_neg hlt, mul_zero, add_zero]
    have hgm : g ≤ m := by omega
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have : g = 0 := by omega
      subst this; simp [hc]
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast hpos
      have hgm' : (g : ℝ) ≤ m := by exact_mod_cast hgm
      rw [mul_div_assoc', div_le_iff₀ hmpos]
      nlinarith

/-- For `1 ≤ g ≤ |N_p|`: `g π_i ≤ c(A_i ∩ P₀) + (g - 1) low_i`. -/
theorem pay_bound2 (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) (g : ℕ)
    (hg1 : 1 ≤ g) (hg : g ≤ (supporters I p).card) :
    (g : ℝ) * equalSplitPayment I pre i ≤
      costSet I (pre ∩ I.approvals i) + ((g : ℝ) - 1) * low I pre p i := by
  have hlow : low I pre p i = ∑ q ∈ pre ∩ I.approvals i,
      (if (supporters I q).card < (supporters I p).card then
        I.cost q / ((supporters I q).card : ℝ) else 0) := by
    unfold low
    rw [← Finset.sum_filter]
    congr 1
    ext q; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  rw [hlow]
  unfold equalSplitPayment costSet
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  have hc := (I.cost_pos q).le
  have hg1R : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  set m := (supporters I q).card with hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · have : (m : ℝ) = 0 := by exact_mod_cast h0
    rw [this, div_zero, mul_zero]
    split_ifs <;> nlinarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
  have hcm : I.cost q / m ≤ I.cost q := div_le_self hc hm1
  have hcm0 : 0 ≤ I.cost q / m := div_nonneg hc hmpos.le
  by_cases hgm : g ≤ m
  · have hgm' : (g : ℝ) ≤ m := by exact_mod_cast hgm
    have : (g : ℝ) * (I.cost q / m) ≤ I.cost q := by
      rw [mul_div_assoc', div_le_iff₀ hmpos]; nlinarith
    split_ifs <;> nlinarith
  · have hlt : m < (supporters I p).card := by omega
    rw [if_pos hlt]
    nlinarith


theorem low_le_cost (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) :
    low I pre p i ≤ costSet I (pre ∩ I.approvals i) := by
  unfold low costSet
  calc ∑ q ∈ (pre.filter fun q => (supporters I q).card < (supporters I p).card) ∩ I.approvals i,
        I.cost q / ((supporters I q).card : ℝ)
      ≤ ∑ q ∈ (pre.filter fun q => (supporters I q).card < (supporters I p).card) ∩ I.approvals i,
        I.cost q := by
        apply Finset.sum_le_sum
        intro q _
        have hc := (I.cost_pos q).le
        rcases Nat.eq_zero_or_pos (supporters I q).card with h0 | hpos
        · rw [h0]; simp [hc]
        · exact div_le_self hc (by exact_mod_cast hpos)
    _ ≤ ∑ q ∈ pre ∩ I.approvals i, I.cost q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rw [Finset.mem_inter, Finset.mem_filter] at hq
          exact Finset.mem_inter.2 ⟨hq.1.1, hq.2⟩
        · intro q _ _; exact (I.cost_pos q).le

end MixedPB.T3Exact

open MixedPB MixedPB.T3Exact in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (q : P) (hq : q ∈ commonApproved I N' \ Pstar) :
    ∃ i ∈ N', αE * (((N'.card : ℝ) + 1) / (2 * (N'.card : ℝ))) * (N'.card : ℝ) *
      I.budget / (n : ℝ) < costSatisfaction I i Pstar + I.cost q := by
  obtain ⟨L, ⟨hL1, ⟨j0, hj0⟩⟩, hαE⟩ := hmin
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
  have hL0 : 0 ≤ L := by rw [← hj0]; linarith [hb0 j0, hπ0 j0]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  set g := N'.card with hg
  have hgpos : 0 < g := Finset.card_pos.2 hne
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
  set A : ℝ := ((g : ℝ) + 1) / 2 * L with hAdef
  have hthr : αE * (((g : ℝ) + 1) / (2 * (g : ℝ))) * (g : ℝ) * I.budget / (n : ℝ) = A := by
    rw [hαE, hAdef]; field_simp
  rw [hthr]
  have hx := hq
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter] at hx
  have hN'p : N' ⊆ supporters I q := fun i hi => by
    simp [supporters]; exact hx.1.2 i hi
  have hgp : g ≤ (supporters I q).card := Finset.card_le_card hN'p
  obtain ⟨u, hrun, hterm, hch⟩ := hmes
  have hmono : ∀ s t : MESState n P, MESRun I I.cost s t → s.chosen ⊆ t.chosen := by
    intro s t hst
    induction hst with
    | refl s => exact le_rfl
    | step s t u q ρ _ ht _ ih =>
      subst ht; exact (Finset.subset_insert _ _).trans ih
  have hpreP : pre ⊆ Pstar := by rw [← hch]; exact hmono _ _ hrun
  have hxpre : q ∉ pre := fun hpre => hx.2 (hpreP hpre)
  have hlow : ∑ i, low I pre q i < I.cost q := by
    have := equal_split_low_support_payments_lt_rejected_cost I v B_G ∅ pre hgreedy
      (by simp [costSet]; exact hBG) q hxpre
    simpa [low] using this
  have hcq := I.cost_pos q
  by_contra hcon
  push_neg at hcon
  have hsat0 : ∀ m, 0 ≤ costSatisfaction I m Pstar :=
    fun m => Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  have hLpos : 0 < L := by
    rcases hL0.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨m0, hm0⟩ := hne
      have := hcon m0 hm0
      rw [hAdef, ← h, mul_zero] at this
      linarith [hsat0 m0]
  -- the rate
  set ρ : ℝ := 2 / ((g : ℝ) + 1) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρdef, div_le_one (by linarith)]; linarith
  have hρA : ρ * A = L := by rw [hρdef, hAdef]; field_simp
  have hgρ : 1 ≤ (g : ℝ) * ρ := by
    rw [hρdef, mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
  have hthrp := mes_rate_threshold_potential I I.cost (fun q => (I.cost_pos q).le) pre b hb0 u
    hrun hterm q (by rw [hch]; exact hx.2) ρ hρ0.le
  -- per-voter lower bound
  have hterm_lb : ∀ i ∈ N', ρ * I.cost q - (1 - ρ) * low I pre q i ≤
      min (max 0 (b i - ρ * (voterSatisfaction I I.cost i u.chosen -
        voterSatisfaction I I.cost i pre))) (ρ * I.cost q) := by
    intro i hi
    rw [vs_eq, vs_eq, hch]
    have hpb := pay_bound2 I pre q i g hgpos hgp
    have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
    rw [← hπi] at hpb
    have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
    rw [hsat] at hpb
    have hle := low_le_cost I pre q i
    rw [hsat] at hle
    have hl0 := low_nonneg I pre q i
    have hc := hcon i hi
    have hLi := hL1 i
    -- π_i ≤ ρ e_i + (1-ρ) ℓ_i
    have hπ : π i ≤ ρ * costSatisfaction I i pre + (1 - ρ) * low I pre q i := by
      have h1 : 0 ≤ ((g : ℝ) * ρ - 1) * (costSatisfaction I i pre - low I pre q i) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : (g : ℝ) * π i ≤
          (g : ℝ) * (ρ * costSatisfaction I i pre + (1 - ρ) * low I pre q i) := by
        nlinarith
      exact le_of_mul_le_mul_left h2 (by linarith)
    have hρs : ρ * (costSatisfaction I i Pstar + I.cost q) ≤ ρ * A :=
      mul_le_mul_of_nonneg_left hc hρ0.le
    apply le_min
    · apply le_max_of_le_right
      nlinarith
    · have : 0 ≤ (1 - ρ) * low I pre q i := mul_nonneg (by linarith) hl0
      linarith
  have hsum_lb : ∑ i ∈ N', (ρ * I.cost q - (1 - ρ) * low I pre q i) ≤
      ∑ i ∈ supporters I q, min (max 0 (b i - ρ * (voterSatisfaction I I.cost i u.chosen -
        voterSatisfaction I I.cost i pre))) (ρ * I.cost q) := by
    refine (Finset.sum_le_sum hterm_lb).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg hN'p fun i _ _ => ?_
    exact le_min (le_max_left _ _) (by positivity)
  have hsub : ∑ i ∈ N', low I pre q i ≤ ∑ i, low I pre q i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => low_nonneg I pre q i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_lb
  have hkey : I.cost q ≤ (g : ℝ) * (ρ * I.cost q) - (1 - ρ) * ∑ i ∈ N', low I pre q i := by
    have h1 : (1 - ρ) * ∑ i ∈ N', low I pre q i ≤ (1 - ρ) * I.cost q :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (g : ℝ) * (ρ * I.cost q) - (1 - ρ) * I.cost q = I.cost q := by
      rw [hρdef]; field_simp; ring
    linarith
  linarith
