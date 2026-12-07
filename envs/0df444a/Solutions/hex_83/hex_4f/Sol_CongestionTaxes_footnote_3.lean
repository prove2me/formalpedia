-- Prove2me | solution 1 for CongestionTaxes.footnote_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:29:11.052212+00:00
-- url     : https://prove2.me/submissions/0d44b2dd-01a3-476a-aef4-9088c74a116c

import Mathlib
import Definitions.hex_42.hex_98.Def_CongestionPoA_AsymSum_Model
import Definitions.hex_84.hex_e6.Def_CongestionPoA_Mixed_Model
import Definitions.hex_68.hex_dc.Def_RobustPoA_Static_Distribution
import Definitions.hex_13.hex_6d.Def_CongestionTaxes_taxedGame
import Definitions.hex_65.hex_dc.Def_CongestionTaxes_perceivedCost
import Definitions.hex_4e.hex_71.Def_CongestionTaxes_IsCorrelatedEq
import Definitions.hex_12.hex_ba.Def_CongestionTaxes_EqClass
import Definitions.hex_47.hex_2f.Def_CongestionTaxes_equilibriumCosts

open CongestionPoA.AsymSum

namespace CongestionTaxes.Fn3

set_option linter.unusedSectionVars false

section Pot

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- Rosenthal's potential. -/
noncomputable def pot (G : CongestionGame ι E) (A : ι → Finset E) : ℝ :=
  ∑ e, ∑ x ∈ Finset.Icc 1 (load A e), G.latency e x

lemma load_split (A : ι → Finset E) (i : ι) (e : E) :
    load A e = (Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)).card +
      if e ∈ A i then 1 else 0 := by
  unfold load
  have h : Finset.univ.filter (fun j => e ∈ A j) =
      Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j) ∪
        Finset.univ.filter (fun j => j = i ∧ e ∈ A j) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [h, Finset.card_union_of_disjoint]
  · congr 1
    by_cases hi : e ∈ A i
    · simp only [hi, if_true]
      rw [Finset.card_eq_one]; exact ⟨i, by ext j; by_cases hj : j = i <;> simp [hj, hi]⟩
    · simp only [hi, if_false, Finset.card_eq_zero]
      ext j; by_cases hj : j = i <;> simp [hj, hi]
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1.1 h2.1

lemma others_update (A : ι → Finset E) (i : ι) (T : Finset E) (e : E) :
    Finset.univ.filter (fun j => j ≠ i ∧ e ∈ Function.update A i T j) =
      Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j) := by
  ext j; by_cases hj : j = i <;> simp [hj]

lemma sum_Icc_ite (f : ℕ → ℝ) (n : ℕ) (p : Prop) [Decidable p] :
    ∑ x ∈ Finset.Icc 1 (n + if p then 1 else 0), f x =
      ∑ x ∈ Finset.Icc 1 n, f x + if p then f (n + 1) else 0 := by
  by_cases hp : p
  · simp only [hp, if_true]
    rw [Finset.sum_Icc_succ_top (by omega)]
  · simp [hp]

lemma cost_eq (G : CongestionGame ι E) (A : ι → Finset E) (i : ι) :
    cost G A i = ∑ e, if e ∈ A i then
      G.latency e ((Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)).card + 1) else 0 := by
  unfold cost
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun e => e ∈ A i) = A i := by ext; simp
  rw [this]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [load_split A i e, if_pos he]

lemma potential_change (G : CongestionGame ι E) (S : ι → Finset E) (i : ι) (T : Finset E) :
    pot G (Function.update S i T) - pot G S =
      cost G (Function.update S i T) i - cost G S i := by
  have key : ∀ A : ι → Finset E, pot G A =
      ∑ e, ∑ x ∈ Finset.Icc 1 (Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)).card,
        G.latency e x + cost G A i := by
    intro A
    rw [cost_eq, ← Finset.sum_add_distrib]
    unfold pot
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [load_split A i e, sum_Icc_ite]
  rw [key, key S]
  simp only [others_update]
  ring

theorem exists_pureNash (G : CongestionGame ι E) (hne : ∀ i, (G.strategies i).Nonempty) :
    ∃ a, IsPureNash G a := by
  have hF : (Fintype.piFinset G.strategies).Nonempty := Fintype.piFinset_nonempty.mpr hne
  obtain ⟨P, hPmem, hPmin⟩ := Finset.exists_min_image _ (pot G) hF
  refine ⟨P, fun i => Fintype.mem_piFinset.mp hPmem i, fun i S hS => ?_⟩
  have hprof : Function.update P i S ∈ Fintype.piFinset G.strategies := by
    rw [Fintype.mem_piFinset]; intro j
    by_cases hj : j = i
    · subst hj; simpa using hS
    · simpa [hj] using Fintype.mem_piFinset.mp hPmem j
  have h1 := hPmin _ hprof
  have h2 := potential_change G P i S
  linarith

end Pot

section Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

lemma split_self (i : ι) (t : S i) (r : ∀ j : {j // j ≠ i}, S j) :
    (Equiv.piSplitAt i S).symm (t, r) i = t := by
  simp [Equiv.piSplitAt]

lemma split_ne (i : ι) (t : S i) (r : ∀ j : {j // j ≠ i}, S j) (j : ι) (hj : j ≠ i) :
    (Equiv.piSplitAt i S).symm (t, r) j = r ⟨j, hj⟩ := by
  simp [Equiv.piSplitAt, hj]

lemma split_update (i : ι) (t t' : S i) (r : ∀ j : {j // j ≠ i}, S j) :
    Function.update ((Equiv.piSplitAt i S).symm (t, r)) i t' =
      (Equiv.piSplitAt i S).symm (t', r) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj, split_ne _ _ _ _ hj, split_ne _ _ _ _ hj]

lemma profileProb_split (σ : ∀ j, S j → ℝ) (i : ι) (t : S i) (r : ∀ j : {j // j ≠ i}, S j) :
    AGT.profileProb σ ((Equiv.piSplitAt i S).symm (t, r)) =
      σ i t * ∏ j : {j // j ≠ i}, σ j (r j) := by
  unfold AGT.profileProb
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, split_self]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [split_ne _ _ _ _ j.2]

/-- Expected value of `F` when player `i` plays `t` and the others draw from `σ`. -/
noncomputable def g (σ : ∀ j, S j → ℝ) (i : ι) (F : (∀ j, S j) → ℝ) (t : S i) : ℝ :=
  ∑ r : (∀ j : {j // j ≠ i}, S j), (∏ j : {j // j ≠ i}, σ j (r j)) *
    F ((Equiv.piSplitAt i S).symm (t, r))

lemma sum_split (σ : ∀ j, S j → ℝ) (i : ι) (F : (∀ j, S j) → ℝ) :
    ∑ s, AGT.profileProb σ s * F s = ∑ t, σ i t * g σ i F t := by
  rw [← (Equiv.piSplitAt i S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold g
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [profileProb_split]; ring

lemma g_update (σ : ∀ j, S j → ℝ) (i : ι) (τ : S i → ℝ) (F : (∀ j, S j) → ℝ) :
    g (Function.update σ i τ) i F = g σ i F := by
  funext t; unfold g
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Function.update_of_ne j.2]

lemma sum_split_update (σ : ∀ j, S j → ℝ) (i : ι) (τ : S i → ℝ) (F : (∀ j, S j) → ℝ) :
    ∑ s, AGT.profileProb (Function.update σ i τ) s * F s = ∑ t, τ t * g σ i F t := by
  rw [sum_split _ i, g_update]; simp

lemma sum_comp (σ : ∀ j, S j → ℝ) (i : ι) (F : (∀ j, S j) → ℝ) (φ : S i → S i) :
    ∑ s, AGT.profileProb σ s * F (Function.update s i (φ (s i))) =
      ∑ t, σ i t * g σ i F (φ t) := by
  refine (sum_split σ i (fun s => F (Function.update s i (φ (s i))))).trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1; unfold g
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [split_self, split_update]

/-- The point-mass mixed profile on `b`. -/
def pm (b : ∀ j, S j) : ∀ j, S j → ℝ := fun j t => if t = b j then 1 else 0

lemma profileProb_pm (b s : ∀ j, S j) :
    AGT.profileProb (pm b) s = if s = b then 1 else 0 := by
  unfold AGT.profileProb pm
  by_cases hs : s = b
  · subst hs; simp
  · rw [if_neg hs]
    obtain ⟨j, hj⟩ : ∃ j, s j ≠ b j := by
      by_contra h; push Not at h; exact hs (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma sum_pm (b : ∀ j, S j) (F : (∀ j, S j) → ℝ) :
    ∑ s, AGT.profileProb (pm b) s * F s = F b := by
  simp [profileProb_pm]

lemma pm_update (b : ∀ j, S j) (i : ι) (t : S i) :
    Function.update (pm b) i (fun t' => if t' = t then 1 else 0) = pm (Function.update b i t) := by
  funext j t'
  by_cases hj : j = i
  · subst hj; simp [pm]
  · simp [pm, hj]

lemma mixedNash_of_le (u : ι → (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) (hσ : AGT.IsMixedProfile σ)
    (h : ∀ i t, g σ i (u i) t ≤ AGT.expectedPayoff u σ i) : AGT.IsMixedNash u σ := by
  refine ⟨hσ, fun i τ hτ => ?_⟩
  unfold AGT.expectedPayoff
  rw [sum_split_update]
  calc ∑ t, τ t * g σ i (u i) t ≤ ∑ t, τ t * AGT.expectedPayoff u σ i :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h i t) (hτ.1 t)
    _ = AGT.expectedPayoff u σ i := by rw [← Finset.sum_mul, hτ.2, one_mul]

lemma pm_mixedNash (u : ι → (∀ j, S j) → ℝ) (b : ∀ j, S j)
    (hb : ∀ i t, u i (Function.update b i t) ≤ u i b) : AGT.IsMixedNash u (pm b) := by
  refine mixedNash_of_le u _ (fun i => ⟨fun t => by unfold pm; split_ifs <;> norm_num, by
    simp [pm]⟩) fun i t => ?_
  have h1 := sum_split_update (pm b) i (fun t' => if t' = t then 1 else 0) (u i)
  rw [pm_update, sum_pm] at h1
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  rw [← h1]
  unfold AGT.expectedPayoff
  rw [sum_pm]
  exact hb i t

lemma ce_of_mixedNash (u : ι → (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) (h : AGT.IsMixedNash u σ)
    (i : ι) (φ : S i → S i) :
    ∑ s, AGT.profileProb σ s * u i (Function.update s i (φ (s i))) ≤
      ∑ s, AGT.profileProb σ s * u i s := by
  have hg : ∀ t, g σ i (u i) t ≤ ∑ s, AGT.profileProb σ s * u i s := by
    intro t
    have hτ : AGT.IsLottery (fun t' : S i => if t' = t then (1 : ℝ) else 0) :=
      ⟨fun _ => by dsimp only; split_ifs <;> norm_num, by simp⟩
    have h1 := h.2 i _ hτ
    unfold AGT.expectedPayoff at h1
    rw [sum_split_update] at h1
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      using h1
  rw [sum_comp]
  calc ∑ t, σ i t * g σ i (u i) (φ t) ≤ ∑ t, σ i t * ∑ s, AGT.profileProb σ s * u i s :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hg _) ((h.1 i).1 t)
    _ = _ := by rw [← Finset.sum_mul, (h.1 i).2, one_mul]

lemma expect_eq (P : (∀ j, S j) → ℝ) (f : (∀ j, S j) → ℝ) :
    RobustPoA.Static.expect (Finsupp.equivFunOnFinite.symm P) f = ∑ s, P s * f s := by
  unfold RobustPoA.Static.expect
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp

lemma isDist_prod (σ : ∀ j, S j → ℝ) (hσ : AGT.IsMixedProfile σ) :
    RobustPoA.Static.IsDist (Finsupp.equivFunOnFinite.symm (AGT.profileProb σ)) := by
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact Finset.prod_nonneg fun j _ => (hσ j).1 _
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    unfold AGT.profileProb
    rw [← Fintype.prod_sum]
    simp [(hσ _).2]

end Mixed

end CongestionTaxes.Fn3

open CongestionTaxes CongestionTaxes.Fn3 in
theorem solution {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (G : CongestionPoA.AsymSum.CongestionGame ι E) (hne : ∀ i, (G.strategies i).Nonempty)
    (v : E → ℝ) :
    (∃ a, CongestionPoA.AsymSum.IsPureNash (taxedGame G v) a) ∧
    (∀ a, CongestionPoA.AsymSum.IsPureNash (taxedGame G v) a →
      CongestionPoA.Mixed.IsMixedNash (taxedGame G v)
        (fun i (t : ↥(G.strategies i)) => if (t : Finset E) = a i then (1 : ℝ) else 0)) ∧
    (∀ σ : (∀ i, ↥(G.strategies i) → ℝ), CongestionPoA.Mixed.IsMixedNash (taxedGame G v) σ →
      IsCorrelatedEq (perceivedCost G v) (Finsupp.equivFunOnFinite.symm (AGT.profileProb σ))) ∧
    (∀ σ, IsCorrelatedEq (perceivedCost G v) σ →
      RobustPoA.Static.IsCCE (perceivedCost G v) σ) ∧
    (equilibriumCosts .pure G v ⊆ equilibriumCosts .mixed G v ∧
      equilibriumCosts .mixed G v ⊆ equilibriumCosts .correlated G v ∧
      equilibriumCosts .correlated G v ⊆ equilibriumCosts .coarseCorrelated G v) ∧
    ∀ K : EqClass, (equilibriumCosts K G v).Nonempty := by
  have hδ : ∀ (a : ι → Finset E) (ha : ∀ i, a i ∈ G.strategies i),
      (fun i (t : ↥(G.strategies i)) => if (t : Finset E) = a i then (1 : ℝ) else 0) =
        pm (fun i => (⟨a i, ha i⟩ : ↥(G.strategies i))) := by
    intro a ha
    funext i t
    simp only [pm, Subtype.ext_iff]
  have h1 : ∃ a, IsPureNash (taxedGame G v) a := exists_pureNash (taxedGame G v) hne
  have h2 : ∀ a, IsPureNash (taxedGame G v) a →
      CongestionPoA.Mixed.IsMixedNash (taxedGame G v)
        (fun i (t : ↥(G.strategies i)) => if (t : Finset E) = a i then (1 : ℝ) else 0) := by
    intro a ha
    rw [hδ a ha.1]
    apply pm_mixedNash
    intro i t
    have hupd : (fun j => ((Function.update (fun i => (⟨a i, ha.1 i⟩ : ↥(G.strategies i))) i t j :
        ↥(G.strategies j)) : Finset E)) = Function.update a i (t : Finset E) := by
      funext j
      unfold Function.update
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp only [CongestionPoA.Mixed.payoff, neg_le_neg_iff]
    have hc := ha.2 i t t.2
    rw [← hupd] at hc
    exact hc
  have h3 : ∀ σ : (∀ i, ↥(G.strategies i) → ℝ),
      CongestionPoA.Mixed.IsMixedNash (taxedGame G v) σ →
      IsCorrelatedEq (perceivedCost G v) (Finsupp.equivFunOnFinite.symm (AGT.profileProb σ)) := by
    intro σ hσ
    refine ⟨isDist_prod σ hσ.1, fun i φ => ?_⟩
    rw [expect_eq, expect_eq]
    have := ce_of_mixedNash (CongestionPoA.Mixed.payoff (taxedGame G v)) σ hσ i φ
    simp only [CongestionPoA.Mixed.payoff, mul_neg, Finset.sum_neg_distrib,
      neg_le_neg_iff] at this
    exact this
  have h4 : ∀ σ, IsCorrelatedEq (perceivedCost G v) σ →
      RobustPoA.Static.IsCCE (perceivedCost G v) σ :=
    fun σ h => ⟨h.1, fun i t => h.2 i (fun _ => t)⟩
  have hpm : equilibriumCosts .pure G v ⊆ equilibriumCosts .mixed G v := by
    rintro c ⟨a, ha, rfl⟩
    refine ⟨_, h2 a ha, ?_⟩
    rw [hδ a ha.1]
    unfold CongestionPoA.Mixed.mixedSumCost CongestionPoA.Mixed.expCost sumCost
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_pm]
  have hmc : equilibriumCosts .mixed G v ⊆ equilibriumCosts .correlated G v := by
    rintro c ⟨σ, hσ, rfl⟩
    refine ⟨_, h3 σ hσ, ?_⟩
    rw [expect_eq]
    unfold CongestionPoA.Mixed.mixedSumCost CongestionPoA.Mixed.expCost sumCost
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hcc : equilibriumCosts .correlated G v ⊆ equilibriumCosts .coarseCorrelated G v := by
    rintro c ⟨σ, hσ, rfl⟩
    exact ⟨σ, h4 σ hσ, rfl⟩
  refine ⟨h1, h2, h3, h4, ⟨hpm, hmc, hcc⟩, ?_⟩
  obtain ⟨a, ha⟩ := h1
  have p : sumCost G a ∈ equilibriumCosts .pure G v := ⟨a, ha, rfl⟩
  intro K
  cases K
  exacts [⟨_, p⟩, ⟨_, hpm p⟩, ⟨_, hmc (hpm p)⟩, ⟨_, hcc (hmc (hpm p))⟩]
