-- Prove2me | solution 1 for MixedPB.greedy_cc_unit_cost_coverage_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:33:12.853075+00:00
-- url     : https://prove2.me/submissions/99920257-f670-4680-ab0b-51a74ce53e17

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open MixedPB

namespace GreedyCCApproxAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Voters approving `o` that are unrepresented by `S`. -/
def newV (I : Instance n P) (S : Finset P) (o : P) : Finset (Fin n) :=
  (supporters I o).filter fun i => I.approvals i ∩ S = ∅

lemma mem_rep (I : Instance n P) (S : Finset P) (i : Fin n) :
    i ∈ representedVoters I S ↔ (I.approvals i ∩ S).Nonempty := by
  simp [representedVoters]

lemma mem_supp (I : Instance n P) (o : P) (i : Fin n) : i ∈ supporters I o ↔ o ∈ I.approvals i := by
  simp [supporters]

lemma rep_insert (I : Instance n P) (S : Finset P) (q : P) :
    ((representedVoters I (insert q S)).card : ℝ) = (representedVoters I S).card + (newV I S q).card := by
  have hU : representedVoters I (insert q S) = representedVoters I S ∪ newV I S q := by
    ext i
    simp only [Finset.mem_union, mem_rep, newV, Finset.mem_filter, mem_supp]
    constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hx
      by_cases hS : (I.approvals i ∩ S).Nonempty
      · exact Or.inl hS
      · right
        rw [Finset.not_nonempty_iff_eq_empty] at hS
        rcases hx with ⟨hxA, rfl | hxS⟩
        · exact ⟨hxA, hS⟩
        · exact absurd (Finset.mem_inter.mpr ⟨hxA, hxS⟩) (by rw [hS]; exact Finset.notMem_empty _)
    · rintro (⟨x, hx⟩ | ⟨hq, _⟩)
      · rw [Finset.mem_inter] at hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_insert_of_mem hx.2⟩⟩
      · exact ⟨q, Finset.mem_inter.mpr ⟨hq, Finset.mem_insert_self _ _⟩⟩
  have hD : Disjoint (representedVoters I S) (newV I S q) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [mem_rep] at h1
    have := (Finset.mem_filter.mp h2).2
    rw [this] at h1; exact Finset.not_nonempty_empty h1
  rw [hU, Finset.card_union_of_disjoint hD]; push_cast; ring

lemma rep_le_sum (I : Instance n P) (S O : Finset P) :
    ((representedVoters I O).card : ℝ) ≤ (representedVoters I S).card + ∑ o ∈ O \ S, ((newV I S o).card : ℝ) := by
  have hsub : representedVoters I O ⊆ representedVoters I S ∪ (O \ S).biUnion (newV I S) := by
    intro i hi
    rw [mem_rep] at hi
    obtain ⟨x, hx⟩ := hi
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_union]
    by_cases hS : (I.approvals i ∩ S).Nonempty
    · exact Or.inl ((mem_rep I S i).mpr hS)
    · right
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hxS : x ∉ S := fun h => by
        have : x ∈ I.approvals i ∩ S := Finset.mem_inter.mpr ⟨hx.1, h⟩
        rw [hS] at this; exact Finset.notMem_empty _ this
      rw [Finset.mem_biUnion]
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hx.2, hxS⟩,
        Finset.mem_filter.mpr ⟨(mem_supp I x i).mpr hx.1, hS⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (representedVoters I S) ((O \ S).biUnion (newV I S))
  have h3 := Finset.card_biUnion_le (s := O \ S) (t := newV I S)
  have : ((representedVoters I O).card : ℝ) ≤ (representedVoters I S).card + ∑ o ∈ O \ S, (newV I S o).card := by
    exact_mod_cast le_trans h1 (le_trans h2 (Nat.add_le_add_left h3 _))
  simpa using this

lemma costSet_eq (I : Instance n P) (hc : ∀ p, I.cost p = 1) (S : Finset P) :
    costSet I S = S.card := by
  unfold costSet; simp [hc]

lemma score_eq (I : Instance n P) (hc : ∀ p, I.cost p = 1) (S : Finset P) (o : P) :
    greedyCCScore I S o = (newV I S o).card := by
  unfold greedyCCScore newV; rw [hc, div_one]

lemma key (I : Instance n P) (k : ℕ) (hk : 0 < k) (hc : ∀ p, I.cost p = 1)
    (O : Finset P) (hO : O.card ≤ k) (S T : Finset P) (h : GreedyCCRun I k S T) :
    ((representedVoters I O).card : ℝ) - (representedVoters I S).card
        ≤ (1 - 1 / (k : ℝ)) ^ S.card * (representedVoters I O).card →
      ((representedVoters I O).card : ℝ) - (representedVoters I T).card
        ≤ (1 - 1 / (k : ℝ)) ^ k * (representedVoters I O).card ∨
      representedVoters I T = Finset.univ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hkpos]; exact_mod_cast hk
  have hr1 : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hOn : (0 : ℝ) ≤ (representedVoters I O).card := Nat.cast_nonneg _
  induction h with
  | stop S hstop =>
    intro hinv
    rcases hstop with hex | hall
    · left
      by_cases hfull : ∃ p, p ∉ S
      · obtain ⟨p, hp⟩ := hfull
        have := hex p hp
        rw [costSet_eq I hc, hc] at this
        have hSk : k ≤ S.card := by
          have : (k : ℝ) < S.card + 1 := this
          exact_mod_cast (by exact_mod_cast this : k < S.card + 1) |> Nat.lt_succ_iff.mp
        have hp := pow_le_pow_of_le_one hr0 hr1 hSk
        nlinarith
      · push_neg at hfull
        have hsub : representedVoters I O ⊆ representedVoters I S := by
          intro i hi
          rw [mem_rep] at hi ⊢
          obtain ⟨x, hx⟩ := hi
          exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hfull x⟩⟩
        have : ((representedVoters I O).card : ℝ) ≤ (representedVoters I S).card := by
          exact_mod_cast Finset.card_le_card hsub
        have : 0 ≤ (1 - 1 / (k : ℝ)) ^ k * (representedVoters I O).card := by positivity
        linarith
    · right
      ext i; simp only [Finset.mem_univ, iff_true]; exact (mem_rep I S i).mpr (hall i)
  | step S T q _ haff hmax hrest ih =>
    intro hinv
    apply ih
    obtain ⟨hqS, hfit⟩ := haff
    rw [costSet_eq I hc, hc] at hfit
    -- every unselected project is affordable, so `q` covers at least as many new voters
    have hdom : ∀ o ∈ O \ S, ((newV I S o).card : ℝ) ≤ (newV I S q).card := by
      intro o ho
      have hoS := (Finset.mem_sdiff.mp ho).2
      have := hmax o ⟨hoS, by rw [costSet_eq I hc, hc]; exact hfit⟩
      rwa [score_eq I hc, score_eq I hc] at this
    have hsum : ∑ o ∈ O \ S, ((newV I S o).card : ℝ) ≤ k * (newV I S q).card := by
      have := Finset.sum_le_sum hdom
      rw [Finset.sum_const, nsmul_eq_mul] at this
      have hcard : ((O \ S).card : ℝ) ≤ k := by
        exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hO
      have : 0 ≤ ((newV I S q).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hB := rep_le_sum I S O
    have hins := rep_insert I S q
    rw [Finset.card_insert_of_notMem hqS, pow_succ]
    set u := ((representedVoters I O).card : ℝ) - (representedVoters I S).card with hu
    set g := ((newV I S q).card : ℝ) with hg
    have hg0 : 0 ≤ g := Nat.cast_nonneg _
    have hgu : u ≤ k * g := by linarith
    have hpow0 : 0 ≤ (1 - 1 / (k : ℝ)) ^ S.card * (representedVoters I O).card := by positivity
    by_cases hu0 : u ≤ 0
    · have : 0 ≤ (1 - 1 / (k : ℝ)) ^ S.card * (1 - 1 / (k : ℝ)) * (representedVoters I O).card := by
        positivity
      linarith
    · push_neg at hu0
      have hgk : u / k ≤ g := by rw [div_le_iff₀ hkpos]; linarith
      have : u - g ≤ (1 - 1 / (k : ℝ)) * u := by
        have : (1 - 1 / (k : ℝ)) * u = u - u / k := by ring
        linarith
      have h2 : (1 - 1 / (k : ℝ)) * u ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ S.card * (representedVoters I O).card) :=
        mul_le_mul_of_nonneg_left hinv hr0
      nlinarith

end GreedyCCApproxAux

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (k : ℕ) (hk : 0 < k) (hc : ∀ p, I.cost p = 1) (hB : I.budget = k)
    (Q : Finset P) (hQ : IsGreedyCCOutcome I I.budget ∅ Q)
    (O : Finset P) (hO : O.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * (representedVoters I O).card ≤ (representedVoters I Q).card ∧
    (1 - Real.exp (-1)) * (representedVoters I O).card ≤ (representedVoters I Q).card := by
  rw [hB] at hQ
  have hOn : (0 : ℝ) ≤ (representedVoters I O).card := Nat.cast_nonneg _
  have h0 : ((representedVoters I O).card : ℝ) - (representedVoters I ∅).card
      ≤ (1 - 1 / (k : ℝ)) ^ (∅ : Finset P).card * (representedVoters I O).card := by
    simp [representedVoters]
  have hfirst : (1 - (1 - 1 / (k : ℝ)) ^ k) * (representedVoters I O).card ≤ (representedVoters I Q).card := by
    rcases GreedyCCApproxAux.key I k hk hc O hO ∅ Q hQ h0 with h | h
    · linarith
    · have hle : ((representedVoters I O).card : ℝ) ≤ (representedVoters I Q).card := by
        rw [h]; exact_mod_cast Finset.card_le_univ _
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      have hr0 : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hkpos]; exact_mod_cast hk
      have : 0 ≤ (1 - 1 / (k : ℝ)) ^ k := pow_nonneg hr0 _
      nlinarith
  refine ⟨hfirst, le_trans ?_ hfirst⟩
  have hexp : (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) :=
    Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hk)
  nlinarith
