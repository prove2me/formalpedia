-- Prove2me | solution 1 for MixedPB.theorem_3_standard_greedy_ejr_plus_k_theta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:47:02.455683+00:00
-- url     : https://prove2.me/submissions/029c1481-23a6-4eb9-beb6-0c574fed8ee9

import Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
import Theorems.hex_27.hex_6b.Thm_MixedPB_mes_ejr_plus_core_individual
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.T3Theta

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

/-- Core estimate with a threshold `θ > 1`: some member `m` of the group has
`(θ - 1) |N'| L < θ (c(A_m ∩ P*) + (θ + 1) c(p))`. -/
theorem core_bound (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (π b : Fin n → ℝ) (L : ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hb0 : ∀ i, 0 ≤ b i) (hπ0 : ∀ i, 0 ≤ π i) (hL : ∀ i, L ≤ π i + b i) (hL0 : 0 ≤ L)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty) (p : P)
    (hp : p ∈ commonApproved I N' \ Pstar) (θ : ℝ) (hθ : 1 < θ) :
    ∃ m ∈ N', (θ - 1) * ((N'.card : ℝ) * L) <
      θ * (costSatisfaction I m Pstar + (θ + 1) * I.cost p) := by
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter] at hp
  have hN'p : N' ⊆ supporters I p := fun i hi => by
    simp [supporters]; exact hp.1.2 i hi
  have hgp : N'.card ≤ (supporters I p).card := Finset.card_le_card hN'p
  obtain ⟨u, hrun, hterm, hch⟩ := hmes
  have hmono : ∀ s t : MESState n P, MESRun I I.cost s t → s.chosen ⊆ t.chosen := by
    intro s t hst
    induction hst with
    | refl s => exact le_rfl
    | step s t u q ρ _ ht _ ih =>
      subst ht; exact (Finset.subset_insert _ _).trans ih
  have hppre : p ∉ pre := fun hpre => hp.2 (by rw [← hch]; exact hmono _ _ hrun hpre)
  have hlow : ∑ i, low I pre p i < I.cost p := by
    have := equal_split_low_support_payments_lt_rejected_cost I v B_G ∅ pre hgreedy
      (by simp [costSet]; exact hBG) p hppre
    simpa [low] using this
  set g := N'.card with hg
  have hgpos : 0 < g := Finset.card_pos.2 hne
  have hcp := I.cost_pos p
  set S := N'.filter (fun i => (g : ℝ) * low I pre p i < θ * I.cost p) with hS
  set H := N'.filter (fun i => ¬ ((g : ℝ) * low I pre p i < θ * I.cost p)) with hH
  have hSH : S.card + H.card = g := Finset.card_filter_add_card_filter_not _
  have hHsum : (H.card : ℝ) * (θ * I.cost p) ≤ (g : ℝ) * ∑ i, low I pre p i := by
    have h1 : (H.card : ℝ) * (θ * I.cost p) ≤ ∑ i ∈ H, (g : ℝ) * low I pre p i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro i hi
      rw [hH, Finset.mem_filter] at hi
      exact not_lt.1 hi.2
    have h2 : ∑ i ∈ H, (g : ℝ) * low I pre p i ≤ ∑ i, (g : ℝ) * low I pre p i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (low_nonneg I pre p i))
    rw [Finset.mul_sum]
    exact h1.trans h2
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hθH : θ * (H.card : ℝ) < g := by
    have : (H.card : ℝ) * (θ * I.cost p) < (g : ℝ) * I.cost p :=
      lt_of_le_of_lt hHsum (mul_lt_mul_of_pos_left hlow hgR)
    have h' : (θ * (H.card : ℝ)) * I.cost p < (g : ℝ) * I.cost p := by linarith
    exact lt_of_mul_lt_mul_right h' hcp.le
  have hθS : (θ - 1) * (g : ℝ) < θ * S.card := by
    have : (S.card : ℝ) + H.card = g := by exact_mod_cast hSH
    nlinarith
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < S.card := by
      by_contra h0
      push_neg at h0
      have : (θ - 1) * (g : ℝ) > 0 := mul_pos (by linarith) hgR
      nlinarith
    exact_mod_cast this
  have hSN' : S ⊆ N' := Finset.filter_subset _ _
  by_contra hcon
  push_neg at hcon
  apply mes_ejr_plus_core_individual I pre b hb0 u hrun hterm p (by rw [hch]; exact hp.2)
    S hSne (hSN'.trans hN'p)
  intro i hi
  have hiN' := hSN' hi
  rw [hS, Finset.mem_filter] at hi
  rw [vs_eq, vs_eq, hch]
  have hpb := pay_bound I pre p i g hgp
  have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
  rw [← hπi] at hpb
  have hc := hcon i hiN'
  have hLi := hL i
  have hScard : (S.card : ℝ) ≤ g := by exact_mod_cast Finset.card_le_card hSN'
  have hπ := hπ0 i
  have hSπ : (S.card : ℝ) * π i ≤ (g : ℝ) * π i := mul_le_mul_of_nonneg_right hScard hπ
  have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
  rw [hsat] at hpb
  -- θ |S| L ≥ (θ-1) g L ≥ θ (sat + (θ+1) c)
  have hθpos : 0 < θ := by linarith
  have hSL1 : (θ - 1) * ((g : ℝ) * L) ≤ θ * ((S.card : ℝ) * L) := by
    have := mul_le_mul_of_nonneg_right hθS.le hL0
    linarith
  have hSL : costSatisfaction I i Pstar + (θ + 1) * I.cost p ≤ (S.card : ℝ) * L := by
    have h3 : θ * (costSatisfaction I i Pstar + (θ + 1) * I.cost p) ≤ θ * ((S.card : ℝ) * L) :=
      hc.trans hSL1
    exact le_of_mul_le_mul_left h3 hθpos
  have hSb : (S.card : ℝ) * L ≤ (S.card : ℝ) * π i + (S.card : ℝ) * b i := by
    have := mul_le_mul_of_nonneg_left hLi (Nat.cast_nonneg S.card)
    linarith
  linarith

end MixedPB.T3Theta

open MixedPB MixedPB.T3Theta in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) (hθ : 1 < θ) :
    EJRPlusK I (αE * ((θ - 1) / θ) * min 1 ((k : ℝ) / (θ + 1))) k Pstar := by
  obtain ⟨L, ⟨hL1, ⟨j, hj⟩⟩, hαE⟩ := hmin
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
  have hL0 : 0 ≤ L := by rw [← hj]; linarith [hb0 j, hπ0 j]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hθpos : 0 < θ := by linarith
  intro N' hne Q hQ hQc
  have hQne : Q.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨x, hxQ, hxmin⟩ := Finset.exists_min_image Q I.cost hQne
  have hx := hQ hxQ
  obtain ⟨m, hm, hlt⟩ := core_bound I v B_G hBG pre Pstar π b L hgreedy hequal hb0 hπ0 hL1 hL0
    hmes N' hne x hx θ hθ
  refine ⟨m, hm, ?_⟩
  have hcQ : (k : ℝ) * I.cost x ≤ costSet I Q := by
    have := Finset.card_nsmul_le_sum Q I.cost (I.cost x) hxmin
    rw [hQc, nsmul_eq_mul] at this
    exact this
  set M := min 1 ((k : ℝ) / (θ + 1)) with hMdef
  have hM1 : M ≤ 1 := min_le_left _ _
  have hMpos : 0 < M := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hMk : M * (θ + 1) ≤ k := by
    have : M ≤ (k : ℝ) / (θ + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have hthr : αE * ((θ - 1) / θ) * M * (N'.card : ℝ) * I.budget / (n : ℝ) =
      M * ((θ - 1) / θ * ((N'.card : ℝ) * L)) := by
    rw [hαE]; field_simp
  rw [hthr]
  have hdiv : (θ - 1) / θ * ((N'.card : ℝ) * L) <
      costSatisfaction I m Pstar + (θ + 1) * I.cost x := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hθpos]; linarith
  have hsat0 : 0 ≤ costSatisfaction I m Pstar :=
    Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  have hcx := I.cost_pos x
  have h1 := mul_lt_mul_of_pos_left hdiv hMpos
  have h2 : M * costSatisfaction I m Pstar ≤ costSatisfaction I m Pstar := by nlinarith
  have h3 : M * ((θ + 1) * I.cost x) ≤ (k : ℝ) * I.cost x := by nlinarith
  nlinarith
