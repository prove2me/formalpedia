-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr_plus_k_rate_chain_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:31:38.129736+00:00
-- url     : https://prove2.me/submissions/f7ec0fae-74c4-4a64-adf4-4ecce61412f5

import Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
import Theorems.hex_03.hex_51.Thm_MixedPB_mes_rate_threshold_potential
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.T3Chain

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


/-- Telescoping bound for the geometric chain of rates. -/
theorem tele (L q ℓ : ℝ) (hL : 0 ≤ L) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hℓ0 : 0 ≤ ℓ) :
    ∀ m : ℕ, max 0 (L * (1 - q ^ m) - ℓ) ≤
      ∑ j ∈ Finset.range m, min (max 0 (L * (1 - q ^ (j + 1)) - ℓ)) (L * q ^ j * (1 - q)) := by
  intro m
  induction m with
  | zero => simp [hℓ0]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hqm : 0 ≤ q ^ m := pow_nonneg hq0 m
    have hqm1 : q ^ (m + 1) = q ^ m * q := pow_succ q m
    have hseg : 0 ≤ L * q ^ m * (1 - q) := mul_nonneg (mul_nonneg hL hqm) (by linarith)
    by_cases hℓ : ℓ ≤ L * (1 - q ^ m)
    · have h1 : max 0 (L * (1 - q ^ m) - ℓ) = L * (1 - q ^ m) - ℓ := max_eq_right (by linarith)
      rw [h1] at ih
      have h2 : L * q ^ m * (1 - q) ≤ max 0 (L * (1 - q ^ (m + 1)) - ℓ) := by
        apply le_max_of_le_right
        rw [hqm1]; nlinarith
      rw [min_eq_right h2]
      apply max_le
      · linarith
      · rw [hqm1]; nlinarith
    · push_neg at hℓ
      have h0 : 0 ≤ ∑ j ∈ Finset.range m,
          min (max 0 (L * (1 - q ^ (j + 1)) - ℓ)) (L * q ^ j * (1 - q)) :=
        Finset.sum_nonneg fun j _ => le_min (le_max_left _ _)
          (mul_nonneg (mul_nonneg hL (pow_nonneg hq0 j)) (by linarith))
      have h3 : max 0 (L * (1 - q ^ (m + 1)) - ℓ) ≤ L * q ^ m * (1 - q) := by
        apply max_le hseg
        rw [hqm1]; nlinarith
      rw [min_eq_left h3]
      linarith

/-- Per-voter bound: `b_i - ρ u_i ≥ L - ρ A' - ℓ_i`. -/
theorem voter_lb (b π e ℓ u L ρ A' g : ℝ) (hb : L ≤ π + b) (hpb : g * π ≤ e + (g - 1) * ℓ)
    (hle : ℓ ≤ e) (hl0 : 0 ≤ ℓ) (hu : u ≤ A' - e) (hgρ : 1 ≤ g * ρ) (hρ : 0 ≤ ρ)
    (hg : 0 < g) : L - ρ * A' - ℓ ≤ b - ρ * u := by
  have hπ : π ≤ ρ * e + (1 - ρ) * ℓ := by
    have h1 : 0 ≤ (g * ρ - 1) * (e - ℓ) := mul_nonneg (by linarith) (by linarith)
    have h2 : g * π ≤ g * (ρ * e + (1 - ρ) * ℓ) := by nlinarith
    exact le_of_mul_le_mul_left h2 hg
  have h3 : ρ * u ≤ ρ * (A' - e) := mul_le_mul_of_nonneg_left hu hρ
  have h4 : 0 ≤ ρ * ℓ := mul_nonneg hρ hl0
  nlinarith

end MixedPB.T3Chain

open MixedPB MixedPB.T3Chain in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ0 : 0 < γ)
    (hC : ∀ u : ℝ, 0 < u → (k : ℝ) * u ≤ γ →
      ∃ m : ℕ, 1 ≤ m ∧
        γ - ((k : ℝ) - 1) * u ≤ (1 - u / (γ - ((k : ℝ) - 1) * u)) ^ (m - 1) ∧
        ((m : ℝ) + 1) * u ≤ 1 - (1 - u / (γ - ((k : ℝ) - 1) * u)) ^ m) :
    EJRPlusK I (αE * γ) k Pstar := by
  obtain ⟨L, ⟨hL1, ⟨j0, hj0⟩⟩, hαE⟩ := hmin
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
  have hL0 : 0 ≤ L := by rw [← hj0]; linarith [hb0 j0, hπ0 j0]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  intro N' hne Q hQ hQc
  set g := N'.card with hg
  have hgpos : 0 < g := Finset.card_pos.2 hne
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hthr : αE * γ * (g : ℝ) * I.budget / (n : ℝ) = γ * ((g : ℝ) * L) := by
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
  have hgp : g ≤ (supporters I q).card := Finset.card_le_card hN'p
  have hmes0 := hmes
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
      rw [← h, mul_zero, mul_zero] at this
      nlinarith [hsat0 m0, hcQ, hcq, hkR]
  have hgL : 0 < (g : ℝ) * L := mul_pos hgR hLpos
  -- normalized quantities
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = I.cost q / ((g : ℝ) * L) := ⟨_, rfl⟩
  have hCc : I.cost q = c * ((g : ℝ) * L) := by rw [hcdef]; field_simp
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos hcq hgL
  have hkc : (k : ℝ) * c ≤ γ := by
    obtain ⟨m0, hm0⟩ := hne
    have h1 := hcon m0 hm0
    have h2 : (k : ℝ) * c * ((g : ℝ) * L) ≤ γ * ((g : ℝ) * L) := by
      rw [mul_assoc, ← hCc]; linarith [hsat0 m0]
    exact le_of_mul_le_mul_right h2 hgL
  obtain ⟨m, hm1, hpow1, hpow2⟩ := hC c hc0 hkc
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = γ - ((k : ℝ) - 1) * c := ⟨_, rfl⟩
  rw [← hadef] at hpow1 hpow2
  have hca : c ≤ a := by rw [hadef]; nlinarith
  have ha0 : 0 < a := lt_of_lt_of_le hc0 hca
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 1 - c / a := ⟨_, rfl⟩
  rw [← hrdef] at hpow1 hpow2
  have hr0 : 0 ≤ r := by rw [hrdef, sub_nonneg, div_le_one ha0]; exact hca
  have hr1 : r ≤ 1 := by rw [hrdef]; linarith [div_pos hc0 ha0]
  have har : a * (1 - r) = c := by rw [hrdef]; field_simp; ring
  -- the cap A' = γ g L - k C
  set A' : ℝ := γ * ((g : ℝ) * L) - (k : ℝ) * I.cost q with hA'def
  have hA'eq : A' = a * r * ((g : ℝ) * L) := by
    rw [hA'def, hCc]
    have : a * r = γ - (k : ℝ) * c := by
      rw [hrdef, mul_sub, mul_one, mul_div_cancel₀ _ ha0.ne', hadef]; ring
    rw [this]; ring
  -- the rates
  have hrate : ∀ j < m, ∀ i ∈ N',
      min (max 0 (L * (1 - r ^ (j + 1)) - low I pre q i)) (L * r ^ j * (1 - r)) ≤
      min (max 0 (b i - (r ^ j / (a * g)) * (voterSatisfaction I I.cost i u.chosen -
        voterSatisfaction I I.cost i pre))) ((r ^ j / (a * g)) * I.cost q) := by
    intro j hj i hi
    rw [vs_eq, vs_eq, hch]
    have hρ0 : 0 ≤ r ^ j / (a * g) := div_nonneg (pow_nonneg hr0 j) (mul_pos ha0 hgR).le
    have hrj : a ≤ r ^ j := by
      refine hpow1.trans ?_
      exact pow_le_pow_of_le_one hr0 hr1 (by omega)
    have hgρ : 1 ≤ (g : ℝ) * (r ^ j / (a * g)) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos ha0 hgR)]; nlinarith
    have hpb := pay_bound2 I pre q i g hgpos hgp
    have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
    rw [← hπi] at hpb
    have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
    rw [hsat] at hpb
    have hle := low_le_cost I pre q i
    rw [hsat] at hle
    have hu : costSatisfaction I i Pstar - costSatisfaction I i pre ≤
        A' - costSatisfaction I i pre := by
      have := hcon i hi; rw [hA'def]; linarith
    have hv := voter_lb (b i) (π i) (costSatisfaction I i pre) (low I pre q i)
      (costSatisfaction I i Pstar - costSatisfaction I i pre) L (r ^ j / (a * g)) A' g
      (hL1 i) hpb hle (low_nonneg I pre q i) hu hgρ hρ0 hgR
    have e1 : (r ^ j / (a * g)) * A' = L * r ^ (j + 1) := by
      rw [hA'eq, pow_succ]; field_simp
    have e2 : (r ^ j / (a * g)) * I.cost q = L * r ^ j * (1 - r) := by
      rw [hCc, ← har]; field_simp
    rw [e2]
    apply min_le_min_right
    apply max_le_max_left
    rw [e1] at hv
    linarith
  -- potential at each rate
  have hpot : ∀ j < m, ∑ i ∈ N', min (max 0 (L * (1 - r ^ (j + 1)) - low I pre q i))
      (L * r ^ j * (1 - r)) < I.cost q := by
    intro j hj
    have hρ0 : 0 ≤ r ^ j / (a * g) := div_nonneg (pow_nonneg hr0 j) (mul_pos ha0 hgR).le
    have hP := mes_rate_threshold_potential I I.cost (fun q => (I.cost_pos q).le) pre b hb0 u
      hrun hterm q (by rw [hch]; exact hx.2) (r ^ j / (a * g)) hρ0
    refine lt_of_le_of_lt ?_ hP
    refine (Finset.sum_le_sum fun i hi => hrate j hj i hi).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg hN'p fun i _ _ => ?_
    exact le_min (le_max_left _ _) (mul_nonneg hρ0 hcq.le)
  have hsum_pot : ∑ j ∈ Finset.range m, ∑ i ∈ N',
      min (max 0 (L * (1 - r ^ (j + 1)) - low I pre q i)) (L * r ^ j * (1 - r)) <
      (m : ℝ) * I.cost q := by
    have hmpos : (Finset.range m).Nonempty := ⟨0, by simp; omega⟩
    have := Finset.sum_lt_sum_of_nonempty hmpos (fun j hj => hpot j (Finset.mem_range.1 hj))
    simpa using this
  rw [Finset.sum_comm] at hsum_pot
  -- per-voter telescoping
  have htel : ∀ i ∈ N', L * (1 - r ^ m) ≤ ∑ j ∈ Finset.range m,
      min (max 0 (L * (1 - r ^ (j + 1)) - low I pre q i)) (L * r ^ j * (1 - r)) +
      low I pre q i := by
    intro i _
    have := tele L r (low I pre q i) hLpos.le hr0 hr1 (low_nonneg I pre q i) m
    have h2 := le_max_right 0 (L * (1 - r ^ m) - low I pre q i)
    linarith
  have hsub : ∑ i ∈ N', low I pre q i ≤ ∑ i, low I pre q i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => low_nonneg I pre q i)
  have htot := Finset.sum_le_sum htel
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at htot
  have hfin : (g : ℝ) * (L * (1 - r ^ m)) ≥ ((m : ℝ) + 1) * I.cost q := by
    rw [hCc]
    have := mul_le_mul_of_nonneg_left hpow2 hgL.le
    nlinarith
  push_cast at hsum_pot htot
  linarith
