-- Prove2me | solution 1 for MixedPB.greedy_multiwinner_leaves_near_half_unrepresented
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:42:44.92157+00:00
-- url     : https://prove2.me/submissions/0f5a15db-2a83-4156-b781-9bb6380f0920

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
set_option autoImplicit false
open MixedPB Finset

namespace GMWJR

variable {s k : ℕ}

/-- Voters `< s+1` (the majority) approve the `k` projects `< k`; voters `≥ s+1` (the
minority, `s` voters) approve only project `k`. -/
def appr (s k : ℕ) (i : Fin (2 * s + 1)) : Finset (Fin (k + 1)) :=
  if i.val < s + 1 then univ.filter fun p => p.val < k else univ.filter fun p => p.val = k

noncomputable def I0 (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) : Instance (2 * s + 1) (Fin (k + 1)) where
  budget := k
  approvals := appr s k
  cost := fun _ => 1
  n_pos := by omega
  budget_pos := by exact_mod_cast hk
  cost_pos := fun _ => one_pos
  support_nonempty := fun p => by
    by_cases hp : p.val < k
    · exact ⟨⟨0, by omega⟩, by simp [appr, hp]⟩
    · refine ⟨⟨2 * s, by omega⟩, ?_⟩
      have h2 : ¬ (2 * s ≤ s) := by omega
      have hpk : p.val = k := by omega
      simp [appr, h2, hpk]

def low (k : ℕ) : Finset (Fin (k + 1)) := univ.filter fun p => p.val < k

lemma card_low (k : ℕ) : #(low k) = k := by
  unfold low; rw [Fin.card_filter_val_lt]; omega

lemma supp_low (hs : 1 ≤ s) (hk : 1 ≤ k) (p : Fin (k + 1)) (hp : p.val < k) :
    #(supporters (I0 s k hs hk) p) = s + 1 := by
  have : supporters (I0 s k hs hk) p = univ.filter fun i : Fin (2 * s + 1) => i.val < s + 1 := by
    ext i
    simp only [supporters, mem_filter, mem_univ, true_and]
    show p ∈ appr s k i ↔ _
    unfold appr
    split_ifs with h <;> simp [h, hp] <;> omega
  rw [this, Fin.card_filter_val_lt]; omega

lemma supp_top (hs : 1 ≤ s) (hk : 1 ≤ k) (p : Fin (k + 1)) (hp : ¬ p.val < k) :
    #(supporters (I0 s k hs hk) p) = s := by
  have : supporters (I0 s k hs hk) p = univ.filter fun i : Fin (2 * s + 1) => ¬ i.val < s + 1 := by
    ext i
    simp only [supporters, mem_filter, mem_univ, true_and]
    show p ∈ appr s k i ↔ _
    unfold appr
    split_ifs with h <;> simp [h, hp] <;> omega
  rw [this]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * s + 1))))
    (fun i => i.val < s + 1)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  omega

lemma cost_set (hs : 1 ≤ s) (hk : 1 ≤ k) (S : Finset (Fin (k + 1))) : costSet (I0 s k hs hk) S = S.card := by
  unfold costSet; simp [I0]

lemma hB (hs : 1 ≤ s) (hk : 1 ≤ k) : (I0 s k hs hk).budget = k := rfl

/-- Every standard Greedy run from a subset of the popular projects ends at all of them. -/
lemma run_ends (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ d, ∀ S T : Finset (Fin (k + 1)), S ⊆ low k → k - #S = d →
      GreedyRun (I0 s k hs hk) (I0 s k hs hk).budget .standard S T → T = low k := by
  intro d
  induction d with
  | zero =>
    intro S T hS hd h
    have hSlow : S = low k := eq_of_subset_of_card_le hS (by rw [card_low]; omega)
    subst hSlow
    cases h with
    | stop _ _ => rfl
    | stop_early _ _ hv _ _ => cases hv
    | step_standard _ _ p _ hmax _ =>
      exfalso
      have := hmax.1.2
      rw [cost_set hs hk, card_low, hB hs hk] at this
      have : (1 : ℝ) ≤ 1 + 0 := by norm_num
      have h1 : (I0 s k hs hk).cost p = 1 := rfl
      linarith [hmax.1.2, h1]
    | step_early _ _ _ hv _ _ _ => cases hv
  | succ d ih =>
    intro S T hS hd h
    have hlt : #S < k := by omega
    obtain ⟨q, hq⟩ : (low k \ S).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      have := card_le_card (sdiff_eq_empty_iff_subset.mp he)
      rw [card_low] at this; omega
    rw [mem_sdiff] at hq
    have hqlow : q.val < k := by simpa [low] using hq.1
    have hqaff : AffordableAt (I0 s k hs hk) (I0 s k hs hk).budget S q := by
      refine ⟨hq.2, ?_⟩
      rw [cost_set hs hk, hB hs hk]
      have h1 : (I0 s k hs hk).cost q = 1 := rfl
      rw [h1]
      have : ((#S : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      exact this
    cases h with
    | stop _ hstop =>
      exfalso
      have := hstop q hq.2
      have h2 := hqaff.2
      linarith
    | stop_early _ _ hv _ _ => cases hv
    | step_standard _ _ p _ hmax hrest =>
      have hplow : p.val < k := by
        by_contra hp
        have h1 := hmax.2 q hqaff
        rw [supp_low hs hk q hqlow, supp_top hs hk p hp] at h1
        omega
      refine ih (insert p S) T ?_ ?_ hrest
      · intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · simp [low, hplow]
        · exact hS hx
      · rw [card_insert_of_notMem hmax.1.1]; omega
    | step_early _ _ _ hv _ _ _ => cases hv

lemma run_exists (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ d, ∀ S : Finset (Fin (k + 1)), S ⊆ low k → k - #S = d →
      GreedyRun (I0 s k hs hk) (I0 s k hs hk).budget .standard S (low k) := by
  intro d
  induction d with
  | zero =>
    intro S hS hd
    have hSlow : S = low k := eq_of_subset_of_card_le hS (by rw [card_low]; omega)
    subst hSlow
    refine GreedyRun.stop _ (fun p _ => ?_)
    rw [cost_set hs hk, card_low, hB hs hk]
    have h1 : (I0 s k hs hk).cost p = 1 := rfl
    rw [h1]; linarith
  | succ d ih =>
    intro S hS hd
    have hlt : #S < k := by omega
    obtain ⟨q, hq⟩ : (low k \ S).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      have := card_le_card (sdiff_eq_empty_iff_subset.mp he)
      rw [card_low] at this; omega
    rw [mem_sdiff] at hq
    have hqlow : q.val < k := by simpa [low] using hq.1
    refine GreedyRun.step_standard S _ q rfl ⟨⟨hq.2, ?_⟩, ?_⟩ ?_
    · rw [cost_set hs hk, hB hs hk]
      have h1 : (I0 s k hs hk).cost q = 1 := rfl
      rw [h1]
      have : ((#S : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      exact this
    · intro r _
      rw [supp_low hs hk q hqlow]
      by_cases hr : r.val < k
      · rw [supp_low hs hk r hr]
      · rw [supp_top hs hk r hr]; omega
    · refine ih (insert q S) ?_ ?_
      · intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact hq.1
        · exact hS hx
      · rw [card_insert_of_notMem hq.2]; omega

end GMWJR

open GMWJR in
theorem solution (s k : ℕ) (hs : 1 ≤ s) (hk : 3 ≤ k) :
    ∃ I : Instance (2 * s + 1) (Fin (k + 1)),
      (∀ p, I.cost p = 1) ∧ I.budget = k ∧
      (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q →
        ∃ N' : Finset (Fin (2 * s + 1)),
          N'.card = s ∧ ((2 * s + 1 : ℕ) : ℝ) ≤ N'.card * I.budget ∧
          (commonApproved I N' \ Q).Nonempty ∧ ∀ i ∈ N', I.approvals i ∩ Q = ∅ := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨I0 s k hs hk1, fun _ => rfl, rfl,
    ⟨_, run_exists hs hk1 k ∅ (empty_subset _) (by simp)⟩, ?_⟩
  intro Q hQ
  have hQ' : Q = low k := run_ends hs hk1 k ∅ Q (empty_subset _) (by simp) hQ
  subst hQ'
  set N' : Finset (Fin (2 * s + 1)) := univ.filter fun i => ¬ i.val < s + 1 with hN'
  have hcard : N'.card = s := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * s + 1))))
      (fun i => i.val < s + 1)
    rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
    rw [hN']; omega
  have happr : ∀ i ∈ N', (I0 s k hs hk1).approvals i = univ.filter fun p => p.val = k := by
    intro i hi
    rw [hN', mem_filter] at hi
    show appr s k i = _
    simp [appr, hi.2]
  refine ⟨N', hcard, ?_, ⟨⟨k, by omega⟩, ?_⟩, ?_⟩
  · rw [hcard, hB hs hk1]
    have : (2 * s + 1 : ℝ) ≤ s * k := by
      have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    push_cast; linarith
  · rw [mem_sdiff]
    refine ⟨?_, by simp [low]⟩
    simp only [commonApproved, mem_filter, mem_univ, true_and]
    intro i hi
    rw [happr i hi]; simp
  · intro i hi
    rw [happr i hi]
    ext p; simp [low]; omega
