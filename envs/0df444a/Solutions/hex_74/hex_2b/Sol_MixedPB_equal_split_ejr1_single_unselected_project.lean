-- Prove2me | solution 1 for MixedPB.equal_split_ejr1_single_unselected_project
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:03:01.604143+00:00
-- url     : https://prove2.me/submissions/8f8ee9ff-0ed1-4885-937d-c30f205f5b1f

import Theorems.hex_03.hex_51.Thm_MixedPB_mes_rate_threshold_potential
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB.ESOneMiss

open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem vs_eq (I : Instance n P) (i : Fin n) (S : Finset P) :
    voterSatisfaction I I.cost i S = costSatisfaction I i S := by
  unfold voterSatisfaction costSatisfaction costSet
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- If every pre-selected project approved by `i` is approved by all of a group of size `g`,
Equal-Split charges `i` at most `c(A_i ∩ P₀) / g`. -/
theorem pay_le (I : Instance n P) (pre : Finset P) (i : Fin n) (g : ℕ)
    (h : ∀ p ∈ pre ∩ I.approvals i, g ≤ (supporters I p).card) :
    (g : ℝ) * equalSplitPayment I pre i ≤ costSet I (pre ∩ I.approvals i) := by
  unfold equalSplitPayment costSet
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hc := (I.cost_pos p).le
  have hgp := h p hp
  rcases Nat.eq_zero_or_pos (supporters I p).card with h0 | hpos
  · have : g = 0 := by omega
    subst this; simp only [Nat.cast_zero, zero_mul]; exact hc
  · have hmpos : (0 : ℝ) < (supporters I p).card := by exact_mod_cast hpos
    have hgm : (g : ℝ) ≤ (supporters I p).card := by exact_mod_cast hgp
    rw [mul_div_assoc', div_le_iff₀ hmpos]
    nlinarith

end MixedPB.ESOneMiss

open MixedPB MixedPB.ESOneMiss in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (T : Finset P) (hcoh : IsCohesive I αE N' T)
    (q : P) (hq : T \ Pstar = {q}) :
    ∃ i ∈ N', costSet I T < costSatisfaction I i Pstar + I.cost q := by
  obtain ⟨hne, hTsub, hTc⟩ := hcoh
  obtain ⟨L, ⟨hL1, -⟩, hαE⟩ := hmin
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  set g := N'.card with hg
  have hgpos : 0 < g := Finset.card_pos.2 hne
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  -- cohesion: c(T) ≤ g L
  have hTL : costSet I T ≤ (g : ℝ) * L := by
    rw [hαE] at hTc
    have : L * (n : ℝ) / I.budget * (g : ℝ) * I.budget / (n : ℝ) = (g : ℝ) * L := by
      field_simp
    linarith
  have hqT : q ∈ T := by
    have : q ∈ T \ Pstar := by rw [hq]; exact Finset.mem_singleton_self q
    exact (Finset.mem_sdiff.1 this).1
  have hqP : q ∉ Pstar := by
    have : q ∈ T \ Pstar := by rw [hq]; exact Finset.mem_singleton_self q
    exact (Finset.mem_sdiff.1 this).2
  have hcommon : ∀ p ∈ T, ∀ i ∈ N', p ∈ I.approvals i := by
    intro p hp i hi
    have := hTsub hp
    rw [commonApproved, Finset.mem_filter] at this
    exact this.2 i hi
  have hsuppT : ∀ p ∈ T, N' ⊆ supporters I p := fun p hp i hi => by
    simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcommon p hp i hi
  -- c(T) = c(T ∩ P*) + c(q)
  have hTsplit : costSet I T = costSet I (T ∩ Pstar) + I.cost q := by
    unfold costSet
    rw [← Finset.sum_inter_add_sum_sdiff T Pstar, hq, Finset.sum_singleton]
  obtain ⟨u, hrun, hterm, hch⟩ := hmes
  have hmono : ∀ s t : MESState n P, MESRun I I.cost s t → s.chosen ⊆ t.chosen := by
    intro s t hst
    induction hst with
    | refl s => exact le_rfl
    | step s t u q ρ _ ht _ ih =>
      subst ht; exact (Finset.subset_insert _ _).trans ih
  have hpreP : pre ⊆ Pstar := by rw [← hch]; exact hmono _ _ hrun
  have hcq := I.cost_pos q
  by_contra hcon
  push_neg at hcon
  -- every pre-selected project approved by `i ∈ N'` lies in `T`
  have hinT : ∀ i ∈ N', ∀ p ∈ Pstar ∩ I.approvals i, p ∈ T := by
    intro i hi p hp
    by_contra hpT
    have hsat : costSatisfaction I i Pstar =
        costSet I (T ∩ Pstar) + costSet I ((Pstar ∩ I.approvals i) \ T) := by
      unfold costSatisfaction costSet
      rw [← Finset.sum_inter_add_sum_sdiff (Pstar ∩ I.approvals i) T]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, hcommon x h1 i hi⟩, h1⟩
    have hpos : I.cost p ≤ costSet I ((Pstar ∩ I.approvals i) \ T) := by
      unfold costSet
      exact Finset.single_le_sum (f := I.cost) (fun x _ => (I.cost_pos x).le)
        (Finset.mem_sdiff.2 ⟨hp, hpT⟩)
    have := hcon i hi
    have := I.cost_pos p
    linarith
  set ρ : ℝ := 1 / (g : ℝ) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hthrp := mes_rate_threshold_potential I I.cost (fun q => (I.cost_pos q).le) pre b hb0 u
    hrun hterm q (by rw [hch]; exact hqP) ρ hρ0
  have hterm_lb : ∀ i ∈ N', ρ * I.cost q ≤
      min (max 0 (b i - ρ * (voterSatisfaction I I.cost i u.chosen -
        voterSatisfaction I I.cost i pre))) (ρ * I.cost q) := by
    intro i hi
    rw [vs_eq, vs_eq, hch]
    have hpay := pay_le I pre i g (fun p hp => by
      have hpS : p ∈ Pstar ∩ I.approvals i :=
        Finset.mem_inter.2 ⟨hpreP (Finset.mem_inter.1 hp).1, (Finset.mem_inter.1 hp).2⟩
      exact Finset.card_le_card (hsuppT p (hinT i hi p hpS)))
    have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
    rw [← hπi] at hpay
    have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
    rw [hsat] at hpay
    have hc := hcon i hi
    have hLi := hL1 i
    -- b_i - ρ u_i ≥ L - sat_i / g ≥ c(q) / g
    have key : ρ * I.cost q ≤ b i - ρ * (costSatisfaction I i Pstar - costSatisfaction I i pre) := by
      have e1 : (g : ℝ) * (ρ * I.cost q) = I.cost q := by rw [hρdef]; field_simp
      have e2 : (g : ℝ) * (b i - ρ * (costSatisfaction I i Pstar - costSatisfaction I i pre)) =
          (g : ℝ) * b i - (costSatisfaction I i Pstar - costSatisfaction I i pre) := by
        rw [hρdef]; field_simp
      have : (g : ℝ) * (ρ * I.cost q) ≤
          (g : ℝ) * (b i - ρ * (costSatisfaction I i Pstar - costSatisfaction I i pre)) := by
        rw [e1, e2]; nlinarith
      exact le_of_mul_le_mul_left this hgR
    exact le_min (le_max_of_le_right key) le_rfl
  have hsum_lb : ∑ i ∈ N', ρ * I.cost q ≤
      ∑ i ∈ supporters I q, min (max 0 (b i - ρ * (voterSatisfaction I I.cost i u.chosen -
        voterSatisfaction I I.cost i pre))) (ρ * I.cost q) := by
    refine (Finset.sum_le_sum hterm_lb).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (hsuppT q hqT) fun i _ _ => ?_
    exact le_min (le_max_left _ _) (by positivity)
  rw [Finset.sum_const, nsmul_eq_mul, ← hg] at hsum_lb
  have : (g : ℝ) * (ρ * I.cost q) = I.cost q := by rw [hρdef]; field_simp
  linarith
