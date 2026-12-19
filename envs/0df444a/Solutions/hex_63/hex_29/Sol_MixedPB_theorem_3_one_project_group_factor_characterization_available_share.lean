-- Prove2me | solution 1 for MixedPB.theorem_3_one_project_group_factor_characterization_available_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:43:25.024669+00:00
-- url     : https://prove2.me/submissions/ae00e5c9-61ab-4fc3-bed7-f699e26be896

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Theorems.hex_bc.hex_81.Thm_MixedPB_rebalanced_profile_is_water_filling
import Theorems.hex_10.hex_07.Thm_MixedPB_theorem_3_one_project_group_factor_characterization

set_option autoImplicit false

namespace MixedPB

namespace T3HA

/-! Voters `Fin (g+M)`: the group `G = {i < g}` and `M` idle voters approving nothing.
Projects `Option (Fin g)`: `some j` is voter `j`'s private project (cost 1/2) and `none` is the
common project `q` approved by `G` (cost `g/2 + δ`).  `B = n = g + M`, `B_G = g/2`. -/

theorem card_lt (N k : ℕ) (h : k ≤ N) :
    (Finset.univ.filter fun i : Fin N => i.val < k).card = k := by
  have : (Finset.univ.filter fun i : Fin N => i.val < k) = Finset.univ.image (Fin.castLE h) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, by ext; simp⟩
    · rintro ⟨j, -, rfl⟩; simp
  rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective h)]; simp

variable (g M : ℕ) (hg : 0 < g) (δ : ℝ) (hδ : 0 < δ)

def memA (i : Fin (g + M)) : Option (Fin g) → Bool
  | some j => j.val == i.val
  | none => decide (i.val < g)

def A (i : Fin (g + M)) : Finset (Option (Fin g)) := Finset.univ.filter fun p => memA g M i p = true

theorem mem_A_some (i : Fin (g + M)) (j : Fin g) : some j ∈ A g M i ↔ j.val = i.val := by
  rw [A, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, memA, beq_iff_eq]

theorem mem_A_none (i : Fin (g + M)) : (none : Option (Fin g)) ∈ A g M i ↔ i.val < g := by
  rw [A, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, memA, decide_eq_true_eq]

noncomputable def cst : Option (Fin g) → ℝ
  | some _ => 1 / 2
  | none => (g : ℝ) / 2 + δ

include hδ in
theorem cst_pos (p : Option (Fin g)) : 0 < cst g δ p := by
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rcases p with _ | j
  · show 0 < (g : ℝ) / 2 + δ; positivity
  · show (0 : ℝ) < 1 / 2; norm_num

noncomputable def I0 : Instance (g + M) (Option (Fin g)) where
  budget := ((g + M : ℕ) : ℝ)
  approvals := A g M
  cost := cst g δ
  n_pos := by omega
  budget_pos := by have : 0 < g + M := by omega
                   exact_mod_cast this
  cost_pos := cst_pos g δ hδ
  support_nonempty := by
    intro p
    rcases p with _ | j
    · exact ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_A_none g M _).2 (by show 0 < g; omega)⟩⟩
    · exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_A_some g M _ j).2 rfl⟩⟩

theorem I0_app : (I0 g M hg δ hδ).approvals = A g M := rfl
theorem I0_budget : (I0 g M hg δ hδ).budget = ((g + M : ℕ) : ℝ) := rfl
theorem cost_some (j : Fin g) : (I0 g M hg δ hδ).cost (some j) = 1 / 2 := rfl
theorem cost_none : (I0 g M hg δ hδ).cost none = (g : ℝ) / 2 + δ := rfl

def Gset : Finset (Fin (g + M)) := Finset.univ.filter fun i => i.val < g

theorem card_Gset : (Gset g M).card = g := card_lt _ _ (by omega)

theorem supp_some (j : Fin g) :
    supporters (I0 g M hg δ hδ) (some j) = {⟨j.val, by omega⟩} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I0_app,
    mem_A_some, Finset.mem_singleton]
  constructor
  · intro h; ext; simp [h]
  · rintro rfl; rfl

theorem supp_none : supporters (I0 g M hg δ hδ) none = Gset g M := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I0_app,
    mem_A_none, Gset]

def pre : Finset (Option (Fin g)) := Finset.univ.erase none

theorem mem_pre (p : Option (Fin g)) : p ∈ pre g ↔ p ≠ none := by simp [pre]

theorem card_pre : (pre g).card = g := by
  rw [pre, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option]
  simp

theorem costSet_sub (S : Finset (Option (Fin g))) (hS : S ⊆ pre g) :
    costSet (I0 g M hg δ hδ) S = (S.card : ℝ) * (1 / 2) := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℝ)), Finset.sum_const, nsmul_eq_mul]
  intro p hp
  have := (mem_pre g p).1 (hS hp)
  rcases p with _ | j
  · exact absurd rfl this
  · rfl

theorem costSet_nonneg (S : Finset (Option (Fin g))) : 0 ≤ costSet (I0 g M hg δ hδ) S :=
  Finset.sum_nonneg fun p _ => ((I0 g M hg δ hδ).cost_pos p).le

theorem greedy_aux : ∀ m : ℕ, ∀ S : Finset (Option (Fin g)), S ⊆ pre g →
    (pre g \ S).card = m → GreedyRun (I0 g M hg δ hδ) ((g : ℝ) / 2) .standard S (pre g) := by
  intro m
  induction m with
  | zero =>
    intro S hS hm
    have hsub : pre g ⊆ S := by
      intro p hp; by_contra hpS
      have : p ∈ pre g \ S := Finset.mem_sdiff.2 ⟨hp, hpS⟩
      rw [Finset.card_eq_zero.1 hm] at this; simp at this
    have hSe : S = pre g := Finset.Subset.antisymm hS hsub
    subst hSe
    apply GreedyRun.stop
    intro p hp
    have hpn : p = none := by
      by_contra h; exact hp ((mem_pre g p).2 h)
    subst hpn
    rw [costSet_sub g M hg δ hδ _ le_rfl, card_pre, cost_none]
    linarith
  | succ m ih =>
    intro S hS hm
    obtain ⟨r, hr⟩ : (pre g \ S).Nonempty := by rw [← Finset.card_pos]; omega
    rw [Finset.mem_sdiff] at hr
    have hrn : r ≠ none := (mem_pre g r).1 hr.1
    obtain ⟨j, rfl⟩ : ∃ j, r = some j := Option.ne_none_iff_exists'.1 hrn
    have hcardS : S.card + (m + 1) = g := by
      have h1 := Finset.card_sdiff_add_card_eq_card hS
      rw [hm, card_pre] at h1; omega
    refine GreedyRun.step_standard _ _ (some j) rfl ⟨⟨hr.2, ?_⟩, fun q hq => ?_⟩ ?_
    · rw [costSet_sub g M hg δ hδ S hS, cost_some]
      have : (S.card : ℝ) + 1 ≤ g := by exact_mod_cast (by omega : S.card + 1 ≤ g)
      linarith
    · rcases q with _ | j'
      · exfalso
        have h2 := hq.2
        rw [costSet_sub g M hg δ hδ S hS, cost_none] at h2
        have : (S.card : ℝ) ≥ 0 := Nat.cast_nonneg _
        linarith
      · rw [supp_some, supp_some, Finset.card_singleton, Finset.card_singleton]
    · apply ih
      · intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact hr.1
        · exact hS hp
      · have : pre g \ insert (some j) S = (pre g \ S).erase (some j) := by
          ext p; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hr), hm]; rfl

theorem greedy : IsGreedyOutcome (I0 g M hg δ hδ) .standard ((g : ℝ) / 2) ∅ (pre g) :=
  greedy_aux g M hg δ hδ _ ∅ (Finset.empty_subset _) rfl

noncomputable def πv (i : Fin (g + M)) : ℝ := if i.val < g then 1 / 2 else 0

theorem pre_inter_G (i : Fin (g + M)) (hi : i.val < g) :
    pre g ∩ A g M i = {some ⟨i.val, hi⟩} := by
  ext p
  rcases p with _ | j
  · simp [mem_pre]
  · simp only [Finset.mem_inter, mem_pre, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      mem_A_some, Finset.mem_singleton, Option.some.injEq]
    constructor
    · intro h; ext; exact h
    · rintro rfl; rfl

theorem pre_inter_idle (i : Fin (g + M)) (hi : ¬ i.val < g) : pre g ∩ A g M i = ∅ := by
  ext p
  rcases p with _ | j
  · simp [mem_pre]
  · simp only [Finset.mem_inter, mem_pre, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      mem_A_some, Finset.notMem_empty, iff_false]
    intro h; have := j.isLt; omega

theorem π_val : equalSplitPayment (I0 g M hg δ hδ) (pre g) = πv g M := by
  funext i
  unfold equalSplitPayment πv
  rw [I0_app]
  by_cases hi : i.val < g
  · rw [if_pos hi, pre_inter_G g M i hi, Finset.sum_singleton, supp_some, cost_some]
    simp
  · rw [if_neg hi, pre_inter_idle g M i hi, Finset.sum_empty]

noncomputable def bv (i : Fin (g + M)) : ℝ := 1 - πv g M i

theorem bv_eq (i : Fin (g + M)) : bv g M i = max 0 (1 - πv g M i) := by
  unfold bv πv; split_ifs <;> norm_num

theorem sum_πv : ∑ i, πv g M i = (g : ℝ) / 2 := by
  unfold πv
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter fun i : Fin (g + M) => i.val < g).card = g := card_lt _ _ (by omega)
  rw [this]; ring

theorem sum_bv : ∑ i, bv g M i = ((g + M : ℕ) : ℝ) - (g : ℝ) / 2 := by
  unfold bv
  rw [Finset.sum_sub_distrib, sum_πv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

noncomputable def αv : ℝ := (((g + M : ℕ) : ℝ) - (g : ℝ) / 2) / ((g + M : ℕ) : ℝ)

theorem water : IsRebalanced (I0 g M hg δ hδ) (αv g M) (πv g M) (bv g M) ∧
    IsMinimumEndowment (πv g M) (bv g M) 1 := by
  apply rebalancing_water_filling_is_optimal (I0 g M hg δ hδ) (αv g M) (πv g M) (bv g M) 1
  · exact bv_eq g M
  · rw [I0_budget, αv, sum_bv]
    have : (0 : ℝ) < ((g + M : ℕ) : ℝ) := by
      have : 0 < g + M := by omega
      exact_mod_cast this
    field_simp
  · exact ⟨⟨0, by omega⟩, by unfold πv; split_ifs <;> norm_num⟩

theorem profile : IsPreallocationProfile (I0 g M hg δ hδ) (pre g) (αv g M)
    (equalSplitPayment (I0 g M hg δ hδ) (pre g)) (bv g M) := by
  rw [π_val]
  refine ⟨?_, ⟨fun i => by unfold πv; split_ifs <;> norm_num, ?_⟩, (water g M hg δ hδ).1⟩
  · rw [αv, ← sum_bv]
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun i _ => by rw [bv_eq g M]; exact le_max_left _ _
  · rw [sum_πv, costSet_sub g M hg δ hδ _ le_rfl, card_pre]; ring_nf; rfl

theorem mes : IsCostMESOutcome (I0 g M hg δ hδ) (pre g) (bv g M) (pre g) := by
  refine ⟨⟨pre g, bv g M⟩, MESRun.refl _, ?_, rfl⟩
  intro p hp
  have hpn : p = none := by
    by_contra h; exact hp ((mem_pre g p).2 h)
  subst hpn
  unfold SupporterFunds
  rw [supp_none, cost_none]
  have hb : ∀ i ∈ Gset g M, bv g M i = 1 / 2 := by
    intro i hi
    simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold bv πv; rw [if_pos hi]; norm_num
  show ∑ i ∈ Gset g M, bv g M i < _
  rw [Finset.sum_congr rfl hb, Finset.sum_const, card_Gset, nsmul_eq_mul]
  linarith

theorem none_mem : (none : Option (Fin g)) ∈ commonApproved (I0 g M hg δ hδ) (Gset g M) \ pre g := by
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter, mem_pre]
  refine ⟨⟨Finset.mem_univ _, fun i hi => ?_⟩, fun h => h rfl⟩
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [I0_app]; exact (mem_A_none g M i).2 hi

theorem not_char (a : ℝ) (ha : 1 / 2 + (g : ℝ) / 2 + δ ≤ a * g)
    (h : ∃ i ∈ Gset g M, a * ((Gset g M).card : ℝ) * (I0 g M hg δ hδ).budget / ((g + M : ℕ) : ℝ) <
      costSatisfaction (I0 g M hg δ hδ) i (pre g) + (I0 g M hg δ hδ).cost none) : False := by
  obtain ⟨i, hi, hlt⟩ := h
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [card_Gset, I0_budget] at hlt
  unfold costSatisfaction at hlt
  rw [I0_app, pre_inter_G g M i hi] at hlt
  simp only [costSet, Finset.sum_singleton, cost_some, cost_none] at hlt
  have hN : (0 : ℝ) < ((g + M : ℕ) : ℝ) := by
    have : 0 < g + M := by omega
    exact_mod_cast this
  have e : a * (g : ℝ) * ((g + M : ℕ) : ℝ) / (((g + M : ℕ) : ℝ)) = a * g := by field_simp
  rw [e] at hlt
  linarith

end T3HA

end MixedPB

open MixedPB in
theorem solution (g : ℕ) (hg : 1 ≤ g) (θ : ℝ) :
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ g)
      (q : P) (hq : q ∈ commonApproved I N' \ Pstar),
      ∃ i ∈ N', α * θ * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + I.cost q) ↔ θ ≤ ((g : ℝ) + 1) / (2 * g) := by
  have hg0 : 0 < g := hg
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  constructor
  · intro h
    by_contra hθ
    push Not at hθ
    have hD : 0 < θ * g - ((g : ℝ) + 1) / 2 := by
      rw [div_lt_iff₀ (by positivity)] at hθ; nlinarith
    set D : ℝ := θ * g - ((g : ℝ) + 1) / 2 with hDdef
    have hθ0 : 0 < θ := by
      have : 0 < ((g : ℝ) + 1) / (2 * g) := by positivity
      linarith
    set M : ℕ := ⌈θ * (g : ℝ) ^ 2 / D⌉₊ with hMdef
    have hN : θ * (g : ℝ) ^ 2 / D ≤ ((g + M : ℕ) : ℝ) := by
      have := Nat.le_ceil (θ * (g : ℝ) ^ 2 / D)
      rw [← hMdef] at this; push_cast; linarith
    have hNpos : (0 : ℝ) < ((g + M : ℕ) : ℝ) := by
      have : 0 < g + M := by omega
      exact_mod_cast this
    have hα : θ * (g : ℝ) - D / 2 ≤ θ * T3HA.αv g M * g := by
      unfold T3HA.αv
      have e : (((g + M : ℕ) : ℝ) - (g : ℝ) / 2) / ((g + M : ℕ) : ℝ) =
          1 - (g : ℝ) / 2 / ((g + M : ℕ) : ℝ) := by field_simp
      rw [e]
      have h1 : θ * (g : ℝ) * ((g : ℝ) / 2 / ((g + M : ℕ) : ℝ)) ≤ D / 2 := by
        rw [div_le_iff₀ hD] at hN
        rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hNpos]; nlinarith
      nlinarith
    set δ : ℝ := (θ * T3HA.αv g M * g - (1 / 2 + (g : ℝ) / 2)) / 2 with hδdef
    have hδ : 0 < δ := by rw [hδdef]; nlinarith
    have hBG : (0 : ℝ) ≤ (g : ℝ) / 2 := by positivity
    have h1 := h (T3HA.I0 g M hg0 δ hδ) .standard ((g : ℝ) / 2) hBG (T3HA.pre g) (T3HA.pre g)
      (T3HA.αv g M) (equalSplitPayment (T3HA.I0 g M hg0 δ hδ) (T3HA.pre g)) (T3HA.bv g M)
      (T3HA.greedy g M hg0 δ hδ) rfl (T3HA.profile g M hg0 δ hδ) (T3HA.mes g M hg0 δ hδ)
      (T3HA.Gset g M) ⟨⟨0, by omega⟩, by simp [T3HA.Gset]; omega⟩
      (by rw [T3HA.card_Gset]) none (T3HA.none_mem g M hg0 δ hδ)
    exact T3HA.not_char g M hg0 δ hδ (T3HA.αv g M * θ) (by rw [hδdef]; nlinarith) h1
  · intro hθ n P _ _ I v B_G hBG pre Pstar α π b hgreedy hequal hprofile hmes N' hne hcard q hq
    have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
    have hB := I.budget_pos
    have hsat : ∀ i, 0 ≤ costSatisfaction I i Pstar := fun i =>
      Finset.sum_nonneg fun p _ => (I.cost_pos p).le
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · obtain ⟨i, hi⟩ := hne
      refine ⟨i, hi, ?_⟩
      have h1 : α * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hprofile.1 hθ0
      have h2 : α * θ * (N'.card : ℝ) * I.budget / (n : ℝ) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hn.le
        apply mul_nonpos_of_nonpos_of_nonneg _ hB.le
        exact mul_nonpos_of_nonpos_of_nonneg h1 (Nat.cast_nonneg _)
      linarith [hsat i, I.cost_pos q]
    · obtain ⟨L, hbL, hL⟩ := rebalanced_profile_is_water_filling I α hprofile.1 π b hprofile.2.2
      have hmin : IsMinimumVoterBudgetShare I π b (L * (n : ℝ) / I.budget) := ⟨L, hL, rfl⟩
      obtain ⟨i, hi, hlt⟩ := (theorem_3_one_project_group_factor_characterization g hg θ).2 hθ
        I v B_G hBG pre Pstar α (L * (n : ℝ) / I.budget) π b hgreedy hequal hprofile hmin hmes
        N' hne hcard q hq
      refine ⟨i, hi, lt_of_le_of_lt ?_ hlt⟩
      -- α ≤ αE
      have hπ := hprofile.2.1.1
      have hL0 : 0 ≤ L := by
        obtain ⟨j, hj⟩ := hL.2
        rw [← hj, hbL j]
        exact add_nonneg (hπ j) (le_max_left _ _)
      have hsum : ∑ j, b j ≤ (n : ℝ) * L := by
        calc ∑ j, b j ≤ ∑ _j : Fin n, L := Finset.sum_le_sum fun j _ => by
              rw [hbL j]; exact max_le hL0 (by linarith [hπ j])
          _ = (n : ℝ) * L := by simp
      have hαB : α * I.budget = ∑ j, b j := hprofile.2.2.1.2.symm
      have hαle : α ≤ L * (n : ℝ) / I.budget := by
        rw [le_div_iff₀ hB]; linarith
      have hc : (0 : ℝ) ≤ θ * (N'.card : ℝ) * I.budget / (n : ℝ) := by positivity
      have e1 : α * θ * (N'.card : ℝ) * I.budget / (n : ℝ) =
          α * (θ * (N'.card : ℝ) * I.budget / (n : ℝ)) := by ring
      have e2 : L * (n : ℝ) / I.budget * θ * (N'.card : ℝ) * I.budget / (n : ℝ) =
          L * (n : ℝ) / I.budget * (θ * (N'.card : ℝ) * I.budget / (n : ℝ)) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hαle hc
