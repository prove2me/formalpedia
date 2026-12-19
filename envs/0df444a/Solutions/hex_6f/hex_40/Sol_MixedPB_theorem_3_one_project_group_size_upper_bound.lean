-- Prove2me | solution 1 for MixedPB.theorem_3_one_project_group_size_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:43:46.753734+00:00
-- url     : https://prove2.me/submissions/098d6835-f82d-417f-a801-4a8c91e46e1c

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

namespace MixedPB

namespace T3GFail

/-! `g` voters; projects `Option (Fin g)`: `some i` is voter `i`'s private project (cost 1/2),
`none` is the common project `q` (cost `g/2 + δ`).  `B = g`, `B_G = g/2`. -/

variable (g : ℕ) (hg : 0 < g) (δ : ℝ) (hδ : 0 < δ)

def A (i : Fin g) : Finset (Option (Fin g)) := {some i, none}

noncomputable def c (p : Option (Fin g)) : ℝ := p.elim ((g : ℝ) / 2 + δ) (fun _ => 1 / 2)

include hg hδ in
theorem c_pos (p : Option (Fin g)) : 0 < c g δ p := by
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  cases p <;> simp [c] <;> linarith

noncomputable def I0 : Instance g (Option (Fin g)) where
  budget := g
  approvals := A g
  cost := c g δ
  n_pos := hg
  budget_pos := by exact_mod_cast hg
  cost_pos := c_pos g hg δ hδ
  support_nonempty := by
    intro p
    cases p with
    | none => exact ⟨⟨0, hg⟩, by simp [A]⟩
    | some j => exact ⟨j, by simp [A]⟩

theorem I0_app : (I0 g hg δ hδ).approvals = A g := rfl
theorem I0_cost : (I0 g hg δ hδ).cost = c g δ := rfl
theorem I0_budget : (I0 g hg δ hδ).budget = g := rfl

theorem supp_some (j : Fin g) : supporters (I0 g hg δ hδ) (some j) = {j} := by
  ext i; simp [supporters, I0_app, A, eq_comm]

theorem supp_none : supporters (I0 g hg δ hδ) none = Finset.univ := by
  ext i; simp [supporters, I0_app, A]

def pre : Finset (Option (Fin g)) := Finset.univ.erase none

theorem mem_pre (p : Option (Fin g)) : p ∈ pre g ↔ p ≠ none := by simp [pre]

theorem card_pre : (pre g).card = g := by
  rw [pre, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option]
  simp

theorem costSet_sub (S : Finset (Option (Fin g))) (hS : S ⊆ pre g) :
    costSet (I0 g hg δ hδ) S = (S.card : ℝ) * (1 / 2) := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℝ)), Finset.sum_const, nsmul_eq_mul]
  intro p hp
  have := (mem_pre g p).1 (hS hp)
  cases p with
  | none => exact absurd rfl this
  | some j => simp [I0_cost, c]

theorem costSet_nonneg (S : Finset (Option (Fin g))) : 0 ≤ costSet (I0 g hg δ hδ) S :=
  Finset.sum_nonneg fun p _ => ((I0 g hg δ hδ).cost_pos p).le

theorem greedy_aux : ∀ m : ℕ, ∀ S : Finset (Option (Fin g)), S ⊆ pre g →
    (pre g \ S).card = m → GreedyRun (I0 g hg δ hδ) ((g : ℝ) / 2) .standard S (pre g) := by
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
    rw [costSet_sub g hg δ hδ _ le_rfl, card_pre]
    simp only [I0_cost, c, Option.elim_none]
    have : (0 : ℝ) < g := by exact_mod_cast hg
    linarith
  | succ m ih =>
    intro S hS hm
    obtain ⟨r, hr⟩ : (pre g \ S).Nonempty := by rw [← Finset.card_pos]; omega
    rw [Finset.mem_sdiff] at hr
    have hrn : r ≠ none := (mem_pre g r).1 hr.1
    have hcardS : S.card + (m + 1) = g := by
      have h1 := Finset.card_sdiff_add_card_eq_card hS
      rw [hm, card_pre] at h1; omega
    have hcostr : (I0 g hg δ hδ).cost r = 1 / 2 := by
      cases r with
      | none => exact absurd rfl hrn
      | some j => simp [I0_cost, c]
    have hsupp1 : ∀ p : Option (Fin g), p ≠ none → (supporters (I0 g hg δ hδ) p).card = 1 := by
      intro p hp
      cases p with
      | none => exact absurd rfl hp
      | some j => rw [supp_some]; rfl
    refine GreedyRun.step_standard _ _ r rfl ⟨⟨hr.2, ?_⟩, fun q hq => ?_⟩ ?_
    · rw [costSet_sub g hg δ hδ S hS, hcostr]
      have : (S.card : ℝ) + 1 ≤ g := by exact_mod_cast (by omega : S.card + 1 ≤ g)
      linarith
    · have hqn : q ≠ none := by
        intro h; subst h
        have h2 := hq.2
        simp only [I0_cost, c, Option.elim_none] at h2
        linarith [costSet_nonneg g hg δ hδ S]
      rw [hsupp1 q hqn, hsupp1 r hrn]
    · apply ih
      · intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact hr.1
        · exact hS hp
      · have : pre g \ insert r S = (pre g \ S).erase r := by
          ext p; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hr), hm]; rfl

theorem greedy : IsGreedyOutcome (I0 g hg δ hδ) .standard ((g : ℝ) / 2) ∅ (pre g) :=
  greedy_aux g hg δ hδ _ ∅ (Finset.empty_subset _) rfl

theorem pre_inter (i : Fin g) : pre g ∩ A g i = {some i} := by
  ext p; simp only [Finset.mem_inter, mem_pre, A, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact h2
    · exact absurd h2 h1
  · rintro rfl; exact ⟨by simp, Or.inl rfl⟩

theorem π_val : equalSplitPayment (I0 g hg δ hδ) (pre g) = fun _ => 1 / 2 := by
  funext i
  unfold equalSplitPayment
  rw [I0_app, pre_inter, Finset.sum_singleton, supp_some]
  simp [I0_cost, c]

noncomputable def b0 : Fin g → ℝ := fun _ => 1 / 2

theorem water : IsRebalanced (I0 g hg δ hδ) (1 / 2) (equalSplitPayment (I0 g hg δ hδ) (pre g))
      (b0 g) ∧ IsMinimumEndowment (equalSplitPayment (I0 g hg δ hδ) (pre g)) (b0 g) 1 := by
  apply rebalancing_water_filling_is_optimal (I0 g hg δ hδ) (1 / 2) _ (b0 g) 1
  · intro i; rw [π_val]; simp [b0]; norm_num
  · rw [I0_budget]; simp [b0]; ring
  · exact ⟨⟨0, hg⟩, by rw [π_val]; norm_num⟩

theorem profile : IsPreallocationProfile (I0 g hg δ hδ) (pre g) (1 / 2)
    (equalSplitPayment (I0 g hg δ hδ) (pre g)) (b0 g) := by
  refine ⟨by norm_num, ⟨fun i => ?_, ?_⟩, (water g hg δ hδ).1⟩
  · rw [π_val]; norm_num
  · rw [π_val, costSet_sub g hg δ hδ _ le_rfl, card_pre]; simp

theorem minshare : IsMinimumVoterBudgetShare (I0 g hg δ hδ)
    (equalSplitPayment (I0 g hg δ hδ) (pre g)) (b0 g) 1 :=
  ⟨1, (water g hg δ hδ).2, by
    rw [I0_budget]; have : (0 : ℝ) < g := by exact_mod_cast hg
    field_simp⟩

theorem mes : IsCostMESOutcome (I0 g hg δ hδ) (pre g) (b0 g) (pre g) := by
  refine ⟨⟨pre g, b0 g⟩, MESRun.refl _, ?_, rfl⟩
  intro p hp
  have hpn : p = none := by
    by_contra h; exact hp ((mem_pre g p).2 h)
  subst hpn
  unfold SupporterFunds
  rw [supp_none]
  simp [b0, I0_cost, c]
  linarith

theorem not_ejr (θ : ℝ) (hθ : 1 / 2 + (g : ℝ) / 2 + δ ≤ θ * g) :
    ¬ EJRPlusK (I0 g hg δ hδ) (1 * θ) 1 (pre g) := by
  intro h
  have hq : ({none} : Finset (Option (Fin g))) ⊆
      commonApproved (I0 g hg δ hδ) Finset.univ \ pre g := by
    intro p hp
    rw [Finset.mem_singleton] at hp; subst hp
    rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter, mem_pre]
    exact ⟨⟨Finset.mem_univ _, fun i _ => by rw [I0_app]; simp [A]⟩, fun h => h rfl⟩
  obtain ⟨i, _, hlt⟩ := h Finset.univ ⟨⟨0, hg⟩, Finset.mem_univ _⟩ {none} hq rfl
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  rw [Finset.card_univ, Fintype.card_fin, I0_budget] at hlt
  unfold costSatisfaction at hlt
  rw [I0_app, pre_inter] at hlt
  simp [costSet, I0_cost, c] at hlt
  have e : θ * g * g / g = θ * g := by field_simp
  rw [e] at hlt
  linarith

theorem violation (θ : ℝ) (hθ : 1 / 2 + (g : ℝ) / 2 + δ ≤ θ * g) (i : Fin g) :
    ¬ (1 * θ * ((Finset.univ : Finset (Fin g)).card : ℝ) * (I0 g hg δ hδ).budget / (g : ℝ) <
      costSatisfaction (I0 g hg δ hδ) i (pre g) + (I0 g hg δ hδ).cost none) := by
  intro hlt
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  rw [Finset.card_univ, Fintype.card_fin, I0_budget] at hlt
  unfold costSatisfaction at hlt
  rw [I0_app, pre_inter] at hlt
  simp [costSet, I0_cost, c] at hlt
  have e : θ * g * g / g = θ * g := by field_simp
  rw [e] at hlt
  linarith

theorem hq : (none : Option (Fin g)) ∈ commonApproved (I0 g hg δ hδ) Finset.univ \ pre g := by
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter, mem_pre]
  exact ⟨⟨Finset.mem_univ _, fun i _ => by rw [I0_app]; simp [A]⟩, fun h => h rfl⟩

end T3GFail

end MixedPB



open MixedPB in
theorem solution (g : ℕ) (hg : 1 ≤ g) (θ : ℝ) (hθ : ((g : ℝ) + 1) / (2 * g) < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ g)
      (q : P) (hq : q ∈ commonApproved I N' \ Pstar),
      ∃ i ∈ N', αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + I.cost q) := by
  intro h
  have hg0 : 0 < g := hg
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  set δ : ℝ := θ * g - ((g : ℝ) + 1) / 2 with hδdef
  have hδ : 0 < δ := by
    rw [div_lt_iff₀ (by positivity)] at hθ; rw [hδdef]; nlinarith
  obtain ⟨i, _, hlt⟩ := h (T3GFail.I0 g hg0 δ hδ) .standard ((g : ℝ) / 2) (by positivity)
    (T3GFail.pre g) (T3GFail.pre g) (1 / 2) 1
    (equalSplitPayment (T3GFail.I0 g hg0 δ hδ) (T3GFail.pre g)) (T3GFail.b0 g)
    (T3GFail.greedy g hg0 δ hδ) rfl (T3GFail.profile g hg0 δ hδ) (T3GFail.minshare g hg0 δ hδ)
    (T3GFail.mes g hg0 δ hδ) Finset.univ ⟨⟨0, hg0⟩, Finset.mem_univ _⟩
    (by rw [Finset.card_univ, Fintype.card_fin]) none (T3GFail.hq g hg0 δ hδ)
  exact T3GFail.violation g hg0 δ hδ θ (by rw [hδdef]; linarith) i hlt
