-- Prove2me | solution 1 for MixedPB.theorem_3_ejr_plus_k_combined_group_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:17:15.415695+00:00
-- url     : https://prove2.me/submissions/de85e8e8-d8ed-4a29-a2cb-afe18fabfc70

import Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
import Theorems.hex_27.hex_6b.Thm_MixedPB_mes_ejr_plus_core_individual
import Theorems.hex_03.hex_51.Thm_MixedPB_mes_rate_threshold_potential
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.T3Comb

open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem vs_eq (I : Instance n P) (i : Fin n) (S : Finset P) :
    voterSatisfaction I I.cost i S = costSatisfaction I i S := by
  unfold voterSatisfaction costSatisfaction costSet
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- Peeling lemma with a size-dependent threshold `f`. -/
theorem peel_bound {ι : Type*} [DecidableEq ι] (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (f : ℕ → ℝ) : ∀ (m : ℕ) (N : Finset ι), N.card = m →
      (∀ S ⊆ N, S.Nonempty → ∃ i ∈ S, f S.card ≤ ℓ i) →
      ∑ j ∈ Finset.range m, max 0 (f (j + 1)) ≤ ∑ i ∈ N, ℓ i := by
  intro m
  induction m with
  | zero =>
      intro N _ _
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ => hℓ i
  | succ m ih =>
      intro N hN hP
      have hne : N.Nonempty := by rw [← Finset.card_pos, hN]; omega
      obtain ⟨i0, hi0, hle⟩ := hP N subset_rfl hne
      rw [hN] at hle
      have hcard : (N.erase i0).card = m := by rw [Finset.card_erase_of_mem hi0, hN]; rfl
      have hP' : ∀ S ⊆ N.erase i0, S.Nonempty → ∃ i ∈ S, f S.card ≤ ℓ i :=
        fun S hS hSne => hP S (hS.trans (Finset.erase_subset _ _)) hSne
      have h1 := ih (N.erase i0) hcard hP'
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase N ℓ hi0]
      have h2 : max 0 (f (m + 1)) ≤ ℓ i0 := max_le (hℓ i0) hle
      linarith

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

/-- Threshold branch: if the per-voter cap `A` is at most `(g+1)L/2`, the rate-threshold
potential at `ρ = 2/(g+1)` gives a contradiction. -/
theorem thr_branch (I : Instance n P) (pre Pstar : Finset P) (π b : Fin n → ℝ)
    (hequal : IsEqualSplitPayment I pre π) (L A : ℝ) (hL1 : ∀ i, L ≤ π i + b i)
    (q : P) (N' : Finset (Fin n)) (hN'p : N' ⊆ supporters I q) (hgpos : 0 < N'.card)
    (hA : A ≤ ((N'.card : ℝ) + 1) / 2 * L)
    (hcon : ∀ i ∈ N', costSatisfaction I i Pstar + I.cost q ≤ A)
    (hlow : ∑ i, low I pre q i < I.cost q)
    (hpot : ∀ ρ : ℝ, 0 ≤ ρ → ∑ i ∈ supporters I q, min (max 0 (b i - ρ *
      (costSatisfaction I i Pstar - costSatisfaction I i pre))) (ρ * I.cost q) < I.cost q) :
    False := by
  have hgp : N'.card ≤ (supporters I q).card := Finset.card_le_card hN'p
  have hgR : (1 : ℝ) ≤ N'.card := by exact_mod_cast hgpos
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 2 / ((N'.card : ℝ) + 1) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρdef, div_le_one (by linarith)]; linarith
  have hρA : ρ * A ≤ L := by
    have h1 : ρ * A ≤ ρ * (((N'.card : ℝ) + 1) / 2 * L) := mul_le_mul_of_nonneg_left hA hρ0.le
    have h2 : ρ * (((N'.card : ℝ) + 1) / 2 * L) = L := by rw [hρdef]; field_simp
    linarith
  have hgρ : 1 ≤ (N'.card : ℝ) * ρ := by
    rw [hρdef, mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
  have hcq := I.cost_pos q
  have hterm_lb : ∀ i ∈ N', ρ * I.cost q - (1 - ρ) * low I pre q i ≤
      min (max 0 (b i - ρ * (costSatisfaction I i Pstar - costSatisfaction I i pre)))
        (ρ * I.cost q) := by
    intro i hi
    have hpb := pay_bound2 I pre q i N'.card hgpos hgp
    have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
    rw [← hπi] at hpb
    have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
    rw [hsat] at hpb
    have hle := low_le_cost I pre q i
    rw [hsat] at hle
    have hl0 := low_nonneg I pre q i
    have hc := hcon i hi
    have hLi := hL1 i
    have hπ : π i ≤ ρ * costSatisfaction I i pre + (1 - ρ) * low I pre q i := by
      have h1 : 0 ≤ ((N'.card : ℝ) * ρ - 1) * (costSatisfaction I i pre - low I pre q i) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : (N'.card : ℝ) * π i ≤
          (N'.card : ℝ) * (ρ * costSatisfaction I i pre + (1 - ρ) * low I pre q i) := by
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
      ∑ i ∈ supporters I q, min (max 0 (b i - ρ *
        (costSatisfaction I i Pstar - costSatisfaction I i pre))) (ρ * I.cost q) := by
    refine (Finset.sum_le_sum hterm_lb).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg hN'p fun i _ _ => ?_
    exact le_min (le_max_left _ _) (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_lb
  have hsub : ∑ i ∈ N', low I pre q i ≤ ∑ i, low I pre q i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => low_nonneg I pre q i)
  have hkey : I.cost q ≤ (N'.card : ℝ) * (ρ * I.cost q) - (1 - ρ) * ∑ i ∈ N', low I pre q i := by
    have h1 : (1 - ρ) * ∑ i ∈ N', low I pre q i ≤ (1 - ρ) * I.cost q :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (N'.card : ℝ) * (ρ * I.cost q) - (1 - ρ) * I.cost q = I.cost q := by
      rw [hρdef]; field_simp; ring
    linarith
  have := hpot ρ hρ0.le
  linarith

end MixedPB.T3Comb

open MixedPB MixedPB.T3Comb in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (N' : Finset (Fin n)) (hg2 : 2 ≤ N'.card) (γ : ℝ)
    (hcrit : ∀ c a : ℝ, 0 < c → (k : ℝ) * c ≤ γ * (N'.card : ℝ) →
      a = γ * (N'.card : ℝ) - ((k : ℝ) - 1) * c →
      a ≤ ((N'.card : ℝ) + 1) / 2 ∨ c ≤ ∑ j ∈ Finset.range (N'.card - 1), max 0 (((j : ℝ) + 2 - a) / ((j : ℝ) + 1)) ∨
      a - ((N'.card : ℝ) - a) / ((N'.card : ℝ) - 1) ≤ c)
    (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = k) :
    ∃ i ∈ N', αE * γ * (N'.card : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + costSet I Q := by
  obtain ⟨L, ⟨hL1, ⟨j0, hj0⟩⟩, hαE⟩ := hmin
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
  have hL0 : 0 ≤ L := by rw [← hj0]; linarith [hb0 j0, hπ0 j0]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set g := N'.card with hg
  have hne : N'.Nonempty := by rw [← Finset.card_pos]; omega
  have hg2R : (2 : ℝ) ≤ g := by exact_mod_cast hg2
  have hthr : αE * γ * (g : ℝ) * I.budget / (n : ℝ) = γ * (g : ℝ) * L := by
    rw [hαE]; field_simp
  rw [hthr]
  have hQne : Q.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨q, hqQ, hqmin⟩ := Finset.exists_min_image Q I.cost hQne
  have hcQ : (k : ℝ) * I.cost q ≤ costSet I Q := by
    have := Finset.card_nsmul_le_sum Q I.cost (I.cost q) hqmin
    rw [hQc, nsmul_eq_mul] at this
    exact this
  have hx := hQ hqQ
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter] at hx
  have hN'p : N' ⊆ supporters I q := fun i hi => by
    simp [supporters]; exact hx.1.2 i hi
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
  -- L > 0
  have hLpos : 0 < L := by
    rcases hL0.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨m0, hm0⟩ := hne
      have := hcon m0 hm0
      rw [← h, mul_zero] at this
      nlinarith [hsat0 m0, hcQ, hcq, hkR]
  set c : ℝ := I.cost q / L with hcdef
  set a : ℝ := γ * (g : ℝ) - ((k : ℝ) - 1) * c with hadef
  set A : ℝ := a * L with hAdef
  have hCc : I.cost q = c * L := by rw [hcdef]; field_simp
  have hAexp : A = γ * (g : ℝ) * L - ((k : ℝ) - 1) * I.cost q := by
    rw [hAdef, hadef, hCc]; ring
  have hcon' : ∀ i ∈ N', costSatisfaction I i Pstar + I.cost q ≤ A := by
    intro i hi
    have := hcon i hi
    rw [hAexp]; nlinarith
  have hpre_le : ∀ i, costSatisfaction I i pre ≤ costSatisfaction I i Pstar := by
    intro i
    unfold costSatisfaction costSet
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter_right hpreP)
      (fun p _ _ => (I.cost_pos p).le)
  have hlsat : ∀ i, low I pre q i ≤ costSatisfaction I i Pstar := by
    intro i
    have := low_le_cost I pre q i
    have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
    rw [hsat] at this; linarith [hpre_le i]
  -- subgroup property
  have hprop : ∀ S ⊆ N', S.Nonempty →
      ∃ i ∈ S, (S.card : ℝ) * L - A < ((S.card : ℝ) - 1) * low I pre q i := by
    intro S hSN' hSne
    by_contra hS
    push_neg at hS
    apply mes_ejr_plus_core_individual I pre b hb0 u hrun hterm q (by rw [hch]; exact hx.2)
      S hSne (hSN'.trans hN'p)
    intro i hi
    have hiN' := hSN' hi
    rw [vs_eq, vs_eq, hch]
    have hs1 : 1 ≤ S.card := Finset.card_pos.2 hSne
    have hsp : S.card ≤ (supporters I q).card :=
      Finset.card_le_card (hSN'.trans hN'p)
    have hpb := pay_bound2 I pre q i S.card hs1 hsp
    have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
    rw [← hπi] at hpb
    have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
    rw [hsat] at hpb
    have hc := hcon' i hiN'
    have hLi := hL1 i
    have hSpos : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hSb : (S.card : ℝ) * L ≤ (S.card : ℝ) * π i + (S.card : ℝ) * b i := by
      have := mul_le_mul_of_nonneg_left hLi hSpos
      linarith
    have := hS i hi
    linarith
  -- threshold function
  set f : ℕ → ℝ := fun s => ((s : ℝ) * L - A) / ((s : ℝ) - 1) with hfdef
  have hfprop : ∀ S ⊆ N', S.Nonempty → ∃ i ∈ S, f S.card ≤ low I pre q i := by
    intro S hSN' hSne
    obtain ⟨i, hi, hlt⟩ := hprop S hSN' hSne
    refine ⟨i, hi, ?_⟩
    have hs1 : 1 ≤ S.card := Finset.card_pos.2 hSne
    rcases Nat.eq_or_lt_of_le hs1 with h1 | h2
    · rw [hfdef]; simp only; rw [← h1]; simp [low_nonneg]
    · have hs2 : (1 : ℝ) < S.card := by exact_mod_cast h2
      rw [hfdef]; simp only
      rw [div_le_iff₀ (by linarith)]
      linarith
  have hpeel := peel_bound (low I pre q) (low_nonneg I pre q) f g N' rfl hfprop
  have hsub : ∑ i ∈ N', low I pre q i ≤ ∑ i, low I pre q i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => low_nonneg I pre q i)
  -- top voter
  obtain ⟨i0, hi0, hlt0⟩ := hprop N' subset_rfl hne
  have hc0 := hcon' i0 hi0
  have hl0 := hlsat i0
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have htop : I.cost q < A - f g := by
    rw [hfdef]; simp only
    have : ((g : ℝ) * L - A) / ((g : ℝ) - 1) < low I pre q i0 := by
      rw [div_lt_iff₀ hg1]; linarith
    linarith
  -- reindex the peeled sum
  obtain ⟨m, hm⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have hreidx : ∑ j ∈ Finset.range g, max 0 (f (j + 1)) =
      L * ∑ j ∈ Finset.range (g - 1), max 0 (((j : ℝ) + 2 - a) / ((j : ℝ) + 1)) := by
    rw [hm, Finset.sum_range_succ', Nat.add_sub_cancel, Finset.mul_sum]
    have h0 : f (0 + 1) = 0 := by rw [hfdef]; simp
    rw [h0, max_self, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_max_of_nonneg _ _ hLpos.le, mul_zero]
    congr 1
    rw [hfdef]; simp only
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    push_cast
    rw [hAdef]
    field_simp
    ring
  have htopeq : A - f g = L * (a - ((g : ℝ) - a) / ((g : ℝ) - 1)) := by
    rw [hfdef]; simp only
    rw [hAdef]
    field_simp
  -- apply the criterion
  have hc0pos : 0 < c := div_pos hcq hLpos
  have hkc : (k : ℝ) * c ≤ γ * (g : ℝ) := by
    obtain ⟨m0, hm0⟩ := hne
    have h1 := hcon m0 hm0
    have h2 : (k : ℝ) * c * L ≤ γ * (g : ℝ) * L := by
      have e : (k : ℝ) * c * L = (k : ℝ) * I.cost q := by rw [hCc]; ring
      rw [e]
      linarith [hsat0 m0]
    exact le_of_mul_le_mul_right h2 hLpos
  rcases hcrit c a hc0pos hkc rfl with h | h | h
  · have hA : A ≤ ((g : ℝ) + 1) / 2 * L := by
      rw [hAdef]; exact mul_le_mul_of_nonneg_right h hLpos.le
    have hgpos : 0 < g := by omega
    refine thr_branch I pre Pstar π b hequal L A hL1 q N' hN'p hgpos hA hcon' hlow ?_
    intro ρ hρ
    have := mes_rate_threshold_potential I I.cost (fun q => (I.cost_pos q).le) pre b hb0 u
      hrun hterm q (by rw [hch]; exact hx.2) ρ hρ
    simpa only [vs_eq, hch] using this
  · have := mul_le_mul_of_nonneg_left h hLpos.le
    rw [← hreidx] at this
    have : I.cost q ≤ L * c := by rw [hCc]; ring_nf; rfl
    linarith
  · have := mul_le_mul_of_nonneg_left h hLpos.le
    rw [← htopeq] at this
    have : L * c = I.cost q := by rw [hCc]; ring
    linarith
