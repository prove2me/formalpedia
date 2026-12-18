-- Prove2me | solution 1 for BeyondLowerQuota.theorem_8_uqer_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:41:26.540823+00:00
-- url     : https://prove2.me/submissions/66031835-2ada-4298-9409-49b04007526d

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules
import Theorems.hex_3f.hex_6f.Thm_BeyondLowerQuota_lemma_9_uqer_juq_invariant

namespace BLQ_T8C2
open BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

theorem sat_mono (E : Election V C) {W W' : Finset C} (h : W ⊆ W') (i : V) :
    E.sat W i ≤ E.sat W' i := by
  unfold Election.sat
  exact Finset.card_le_card (Finset.inter_subset_inter (subset_refl _) h)

theorem viol_mono (E : Election V C) {W W' : Finset C} {c : C} (h : E.IsUQViolator W' c)
    (hsub : W' ⊆ W) : E.IsUQViolator W c :=
  ⟨hsub h.1, fun i hi => lt_of_lt_of_le (h.2 i hi) (by exact_mod_cast sat_mono E hsub i)⟩

theorem run_exists (E : Election V C) :
    ∀ n : ℕ, ∀ W : Finset C, W.card = n → E.k ≤ W.card →
      ∃ (Ws : ℕ → Finset C) (j : ℕ), Ws 0 = W ∧
        (∀ t < j, ¬ E.UQERStop (Ws t) ∧ E.UQERStep (Ws t) (Ws (t + 1))) ∧
        E.UQERStop (Ws j) ∧ E.k ≤ (Ws j).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hWn hk
    by_cases hs : E.UQERStop W
    · exact ⟨fun _ => W, 0, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), hs, hk⟩
    · have hne : W.card ≠ E.k := fun h => hs (Or.inl h)
      have hnUQ : ¬ E.UQ W := fun h => hs (Or.inr h)
      classical
      unfold Election.UQ at hnUQ
      push Not at hnUQ
      obtain ⟨c0, hc0⟩ := hnUQ
      obtain ⟨c, hcmem, hcmin⟩ := Finset.exists_min_image
        (Finset.univ.filter (fun c => E.IsUQViolator W c)) (fun c => (E.supporters c).card)
        ⟨c0, by simp [hc0]⟩
      have hcv : E.IsUQViolator W c := by simpa using hcmem
      have hstep : E.UQERStep W (W.erase c) :=
        ⟨c, hcv, fun c' hc' => hcmin c' (by simp [hc']), rfl⟩
      have hcard : (W.erase c).card = n - 1 := by
        rw [Finset.card_erase_of_mem hcv.1, hWn]
      have hpos : 0 < W.card := Finset.card_pos.2 ⟨c, hcv.1⟩
      obtain ⟨Ws', j', h0, hsteps, hstop, hkj⟩ :=
        ih (n - 1) (by omega) (W.erase c) hcard (by omega)
      refine ⟨fun t => if t = 0 then W else Ws' (t - 1), j' + 1, by simp, ?_, ?_, ?_⟩
      · intro t ht
        rcases t with _ | t
        · simp only [if_pos rfl, Nat.zero_add, one_ne_zero, if_false, Nat.sub_self]
          rw [h0]
          exact ⟨hs, hstep⟩
        · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
          exact hsteps t (by omega)
      · simpa using hstop
      · simpa using hkj

theorem correct (V C : Type) [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] (E : Election V C) :
    (∃ W, E.UQEROutcome W) ∧ ∀ W, E.UQEROutcome W → W.card = E.k ∧ E.JUQ W := by
  constructor
  · obtain ⟨Ws, j, h0, hsteps, hstop, hk⟩ :=
      run_exists E _ Finset.univ rfl (by rw [Finset.card_univ]; exact E.k_le_card)
    obtain ⟨W, hsub, hcard⟩ := Finset.exists_subset_card_eq hk
    exact ⟨W, Ws, j, ⟨h0, hsteps, hstop⟩, hsub, hcard⟩
  · rintro W ⟨Ws, j, hrun, hsub, hcard⟩
    refine ⟨hcard, ?_⟩
    rcases hrun.2.2 with hk | hUQ
    · have hWe : W = Ws j := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hWe]
      exact lemma_9_uqer_juq_invariant E Ws j hrun j le_rfl
    · intro c d N' hw
      exact hUQ c (viol_mono E hw.1 hsub)

end BLQ_T8C2

open BeyondLowerQuota

theorem solution (V C : Type) [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] (E : Election V C) :
    (∃ W, E.UQEROutcome W) ∧ ∀ W, E.UQEROutcome W → W.card = E.k ∧ E.JUQ W :=
  BLQ_T8C2.correct V C E
