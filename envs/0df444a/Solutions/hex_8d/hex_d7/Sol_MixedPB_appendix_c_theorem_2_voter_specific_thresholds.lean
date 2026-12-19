-- Prove2me | solution 1 for MixedPB.appendix_c_theorem_2_voter_specific_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:35:24.243624+00:00
-- url     : https://prove2.me/submissions/876b2838-a775-4300-8891-041e65d16e35

import Theorems.hex_4c.hex_90.Thm_MixedPB_mixed_stage_nested
import Theorems.hex_ce.hex_d6.Thm_MixedPB_mes_strong_ejr_plus_core
import Theorems.hex_39.hex_f7.Thm_MixedPB_value_based_charge_le_strong_ejr_bound_of_value_le
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

namespace MixedPB.VBVoterT2
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma card_supp_pos (I : Instance n P) (q : P) : (0 : ℝ) < (supporters I q).card := by
  exact_mod_cast Finset.card_pos.2 (by simpa [supporters] using I.support_nonempty q)

lemma value_cost (I : Instance n P) (q : P) : projectValue I I.cost q = (supporters I q).card := by
  have := (I.cost_pos q).ne'
  unfold projectValue; field_simp

/-- With cost satisfaction and `N' ⊆ N_p`, the Strong-EJR+ term of an approved project is `c(q)/|N'|`. -/
lemma term_cost (I : Instance n P) (N' : Finset (Fin n)) (p q : P)
    (hNp : N' ⊆ supporters I p) (hq : (N' ∩ supporters I q).Nonempty) :
    I.cost q * min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q))
      (I.cost p / (((N' ∩ supporters I p).card : ℝ) * I.cost p)) = I.cost q / (N'.card : ℝ) := by
  have hNp' : N' ∩ supporters I p = N' := Finset.inter_eq_left.2 hNp
  rw [hNp']
  have hkq : (0 : ℝ) < ((N' ∩ supporters I q).card : ℝ) := by exact_mod_cast hq.card_pos
  have hkN : ((N' ∩ supporters I q).card : ℝ) ≤ (N'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hcq := I.cost_pos q
  have hcp := I.cost_pos p
  have e1 : I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q) =
      1 / ((N' ∩ supporters I q).card : ℝ) := by field_simp
  have e2 : I.cost p / ((N'.card : ℝ) * I.cost p) = 1 / (N'.card : ℝ) := by field_simp
  rw [e1, e2, min_eq_right (one_div_le_one_div_of_le hkq hkN)]
  ring

lemma sum_inter_split (f : P → ℝ) (S U : Finset P) (A : Finset P) (hU : U ⊆ S) :
    ∑ q ∈ S ∩ A, f q = ∑ q ∈ U ∩ A, f q + ∑ q ∈ (S \ U) ∩ A, f q := by
  rw [← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hx, ha⟩; by_cases hxU : x ∈ U
      · exact Or.inl ⟨hxU, ha⟩
      · exact Or.inr ⟨⟨hx, hxU⟩, ha⟩
    · rintro (⟨hx, ha⟩ | ⟨⟨hx, _⟩, ha⟩)
      · exact ⟨hU hx, ha⟩
      · exact ⟨hx, ha⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx').1).2 (Finset.mem_inter.1 hx).1

lemma equal_split_total (I : Instance n P) (S : Finset P) :
    ∑ i, ∑ q ∈ S ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) = costSet I S := by
  have : ∀ i, ∑ q ∈ S ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) =
      ∑ q ∈ S, if i ∈ supporters I q then I.cost q / ((supporters I q).card : ℝ) else 0 := by
    intro i
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q; simp [supporters]
  simp_rw [this]
  rw [Finset.sum_comm]
  unfold costSet
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_filter]
  have hfil : (Finset.univ.filter fun i => i ∈ supporters I q) = supporters I q := by
    ext i; simp
  rw [hfil, Finset.sum_const, nsmul_eq_mul]
  have := card_supp_pos I q
  field_simp

end MixedPB.VBVoterT2

open MixedPB MixedPB.VBVoterT2 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p ∧
          projectValue I I.cost p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre q →
          projectValue I I.cost q ≤ w i))
    (hπ : π = fun i => ∑ q ∈ pre ∩ I.approvals i, I.cost q / max (projectValue I I.cost q) (w i))
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hprinted : α ≤ αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αV final := by
  classical
  obtain ⟨_, hpremes, hmesfin, _, _⟩ := mixed_stage_nested I rules budgets initial final R B_MES
    pre mesOut hmix hstage
  obtain ⟨_, _, ⟨⟨hbnn, hbsum⟩, _⟩⟩ := hprofile
  obtain ⟨L, ⟨hLle, _⟩, hαV⟩ := hmin
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hLdef : αV * I.budget / n = L := by rw [hαV]; field_simp
  have hcpos : ∀ q, (0 : ℝ) < I.cost q := I.cost_pos
  have hvpos : ∀ q, 0 < projectValue I I.cost q := fun q => by
    rw [value_cost]; exact card_supp_pos I q
  have hπi : ∀ i, π i = ∑ q ∈ pre ∩ I.approvals i,
      I.cost q / max (projectValue I I.cost q) (w i) := by intro i; rw [hπ]
  have hfnn : ∀ i q, 0 ≤ I.cost q / max (projectValue I I.cost q) (w i) := fun i q =>
    div_nonneg (hcpos q).le ((hvpos q).le.trans (le_max_left _ _))
  have hcostmono : ∀ S T : Finset P, S ⊆ T → costSet I S ≤ costSet I T := fun S T h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun q _ _ => (hcpos q).le)
  intro N' hN' p hp
  have hpc : p ∈ commonApproved I N' := (Finset.mem_sdiff.1 hp).1
  have hpf : p ∉ final := (Finset.mem_sdiff.1 hp).2
  have hNsub : N' ⊆ supporters I p := by
    intro i hi
    simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at hpc
    simpa [supporters] using hpc i hi
  have hk : (0 : ℝ) < (N'.card : ℝ) := by exact_mod_cast hN'.card_pos
  have hkNp : (N'.card : ℝ) ≤ (supporters I p).card := by exact_mod_cast Finset.card_le_card hNsub
  have hpm : p ∉ mesOut := fun h => hpf (hmesfin h)
  have hpp : p ∉ pre := fun h => hpm (hpremes h)
  by_contra hcon
  push Not at hcon
  -- violation, normalized: c(A_i ∩ final) + c(p) ≤ |N'| L
  have hviol : ∀ i ∈ N', costSet I (final ∩ I.approvals i) + I.cost p ≤ N'.card * L := by
    intro i hi
    have := hcon i hi
    unfold costSatisfaction at this
    rw [← hLdef]
    calc costSet I (final ∩ I.approvals i) + I.cost p ≤ αV * N'.card * I.budget / n := this
      _ = N'.card * (αV * I.budget / n) := by ring
  -- split costs along pre ⊆ mesOut ⊆ final
  have hsplit : ∀ i, costSet I (pre ∩ I.approvals i) + costSet I ((mesOut \ pre) ∩ I.approvals i)
      ≤ costSet I (final ∩ I.approvals i) := by
    intro i
    have h1 : costSet I (mesOut ∩ I.approvals i) = costSet I (pre ∩ I.approvals i) +
        costSet I ((mesOut \ pre) ∩ I.approvals i) := sum_inter_split I.cost mesOut pre _ hpremes
    rw [← h1]
    exact hcostmono _ _ (Finset.inter_subset_inter_right hmesfin)
  by_cases hcase : ∀ i ∈ N', projectValue I I.cost p ≤ w i
  · -- Case 1: every voter of N' has threshold at least v(p)
    obtain ⟨u, hrun, hterm, hu⟩ := hmes
    apply mes_strong_ejr_plus_core I I.cost hcpos pre b hbnn u hrun hterm p (hu ▸ hpm) N'
      (by rw [Finset.inter_eq_left.2 hNsub]; exact hN')
    intro i hi
    have hterm_eq : ∀ q ∈ I.approvals i,
        I.cost q * min (I.cost q / ((N' ∩ supporters I q).card * I.cost q))
          (I.cost p / ((N' ∩ supporters I p).card * I.cost p)) = I.cost q / (N'.card : ℝ) :=
      fun q hq => term_cost I N' p q hNsub ⟨i, Finset.mem_inter.2 ⟨hi, by simpa [supporters]⟩⟩
    -- π_i ≤ c(pre ∩ A_i)/|N'|
    have hπle : π i ≤ costSet I (pre ∩ I.approvals i) / N'.card := by
      rw [hπi i, costSet, Finset.sum_div]
      apply Finset.sum_le_sum
      intro q hq
      have hqa := (Finset.mem_inter.1 hq).2
      rw [← hterm_eq q hqa]
      exact value_based_charge_le_strong_ejr_bound_of_value_le I I.cost hcpos (w i) p q
        ((hcase i hi).trans (le_max_right _ _)) N'
        ⟨i, Finset.mem_inter.2 ⟨hi, by simpa [supporters]⟩⟩
        (by rw [Finset.inter_eq_left.2 hNsub]; exact hN')
    have hvs : voterSatisfaction I (fun q => I.cost q *
        min (I.cost q / ((N' ∩ supporters I q).card * I.cost q))
          (I.cost p / ((N' ∩ supporters I p).card * I.cost p))) i (insert p (u.chosen \ pre)) =
        (costSet I ((mesOut \ pre) ∩ I.approvals i) + I.cost p) / N'.card := by
      unfold voterSatisfaction
      rw [← Finset.sum_filter, hu]
      have hfil : (insert p (mesOut \ pre)).filter (fun q => q ∈ I.approvals i) =
          insert p ((mesOut \ pre) ∩ I.approvals i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_inter]
        have hpa : p ∈ I.approvals i := by simpa [supporters] using hNsub hi
        constructor
        · rintro ⟨rfl | hx, ha⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, ha⟩
        · rintro (rfl | ⟨hx, ha⟩)
          · exact ⟨Or.inl rfl, hpa⟩
          · exact ⟨Or.inr hx, ha⟩
      rw [hfil, Finset.sum_insert (fun h => hpm (Finset.mem_sdiff.1
        (Finset.mem_inter.1 h).1).1)]
      have hpa : p ∈ I.approvals i := by simpa [supporters] using hNsub hi
      rw [hterm_eq p hpa, Finset.sum_congr rfl (fun q hq => hterm_eq q (Finset.mem_inter.1 hq).2),
        ← Finset.sum_div, costSet]
      ring
    rw [hvs, div_le_iff₀ hk]
    have h1 := hviol i hi
    have h2 := hsplit i
    have h3 := hLle i
    have h4 : π i * N'.card ≤ costSet I (pre ∩ I.approvals i) := by
      rwa [le_div_iff₀ hk] at hπle
    nlinarith
  · -- Case 2: some voter of N' has threshold below v(p), so p is not eligible
    push Not at hcase
    obtain ⟨i₀, hi₀, hlt⟩ := hcase
    have hnotelig : ¬ ThresholdEligible I I.cost B_MES pre p := by
      intro hel
      have hpa : p ∈ I.approvals i₀ := by simpa [supporters] using hNsub hi₀
      rcases hw i₀ with ⟨hno, _⟩ | ⟨_, hall⟩
      · exact hno ⟨p, hpa, hel⟩
      · exact absurd (hall p hpa hel) (not_le.2 hlt)
    have hU : B_MES < costSet I (upperContour I I.cost pre p) + I.cost p := by
      by_contra h; push Not at h; exact hnotelig ⟨hpp, h⟩
    set U := upperContour I I.cost pre p with hUdef
    have hUpre : U ⊆ pre := Finset.filter_subset _ _
    have hUval : ∀ q ∈ U, projectValue I I.cost p ≤ projectValue I I.cost q :=
      fun q hq => (Finset.mem_filter.1 hq).2
    set π'' : Fin n → ℝ := fun i => ∑ q ∈ U ∩ I.approvals i,
      I.cost q / max (projectValue I I.cost q) (w i) with hπ''
    -- (a) the remaining payments are bounded by equal split, summing to c(pre \ U)
    have hrest : ∀ i, π i - π'' i ≤
        ∑ q ∈ (pre \ U) ∩ I.approvals i, I.cost q / ((supporters I q).card : ℝ) := by
      intro i
      rw [hπi i, sum_inter_split _ pre U _ hUpre]
      simp only [hπ'', add_sub_cancel_left]
      apply Finset.sum_le_sum
      intro q _
      rw [← value_cost]
      exact div_le_div_of_nonneg_left (hcpos q).le (hvpos q) (le_max_left _ _)
    have hπ''le : ∀ i, π'' i ≤ π i := by
      intro i
      rw [hπi i, sum_inter_split _ pre U _ hUpre]
      have : 0 ≤ ∑ q ∈ (pre \ U) ∩ I.approvals i,
          I.cost q / max (projectValue I I.cost q) (w i) :=
        Finset.sum_nonneg fun q _ => hfnn i q
      simp only [hπ'']
      linarith
    have hrestsum : ∑ i, (π i - π'' i) ≤ costSet I pre - costSet I U := by
      calc ∑ i, (π i - π'' i) ≤ ∑ i, ∑ q ∈ (pre \ U) ∩ I.approvals i,
            I.cost q / ((supporters I q).card : ℝ) := Finset.sum_le_sum fun i _ => hrest i
        _ = costSet I (pre \ U) := equal_split_total I _
        _ = costSet I pre - costSet I U := by
            have := Finset.sum_sdiff (f := I.cost) hUpre
            unfold costSet; linarith
    -- (b) each voter of N' keeps c(p)/|N'| beyond its U-payments
    have he : ∀ i ∈ N', I.cost p / N'.card ≤ b i + π i - π'' i := by
      intro i hi
      have hπ''i : π'' i ≤ costSet I (U ∩ I.approvals i) / N'.card := by
        simp only [hπ'']
        rw [costSet, Finset.sum_div]
        apply Finset.sum_le_sum
        intro q hq
        have hv := hUval q (Finset.mem_inter.1 hq).1
        rw [value_cost, value_cost] at hv
        calc I.cost q / max (projectValue I I.cost q) (w i)
            ≤ I.cost q / projectValue I I.cost q :=
              div_le_div_of_nonneg_left (hcpos q).le (hvpos q) (le_max_left _ _)
          _ = I.cost q / ((supporters I q).card : ℝ) := by rw [value_cost]
          _ ≤ I.cost q / N'.card := div_le_div_of_nonneg_left (hcpos q).le hk (hkNp.trans hv)
      have hUfin : costSet I (U ∩ I.approvals i) ≤ costSet I (final ∩ I.approvals i) :=
        hcostmono _ _ (Finset.inter_subset_inter_right
          (hUpre.trans (hpremes.trans hmesfin)))
      have h1 := hviol i hi
      have h3 := hLle i
      rw [le_div_iff₀ hk] at hπ''i
      rw [div_le_iff₀ hk]
      nlinarith
    have hsumN : I.cost p ≤ ∑ i ∈ N', (b i + π i - π'' i) := by
      calc I.cost p = ∑ _i ∈ N', I.cost p / N'.card := by
            rw [Finset.sum_const, nsmul_eq_mul]; field_simp
        _ ≤ _ := Finset.sum_le_sum he
    have hsumall : ∑ i ∈ N', (b i + π i - π'' i) ≤ ∑ i, (b i + π i - π'' i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _; linarith [hbnn i, hπ''le i]
    have hall : ∑ i, (b i + π i - π'' i) = α * I.budget + ∑ i, (π i - π'' i) := by
      rw [← hbsum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hαB : α * I.budget = B_MES - costSet I pre := by
      rw [hshare]; field_simp
    linarith
