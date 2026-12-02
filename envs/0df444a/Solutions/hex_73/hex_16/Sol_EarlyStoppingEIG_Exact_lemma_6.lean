-- Prove2me | solution 1 for EarlyStoppingEIG.Exact.lemma_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:12:07.410528+00:00
-- url     : https://prove2.me/submissions/f884f1d1-c4d1-42f9-a10f-05a93503174c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_22.hex_8c.Thm_EarlyStoppingEIG_Exact_lemma_5

section
namespace EarlyStoppingEIG.Exact.Dev.L6
open EarlyStoppingEIG.Exact

theorem step_halt {P : Parameters} {b : Bool} {r : ℕ} {X Z : World P} {a : Action P}
    (h : ActionStep P b r X a Z) (i : Party P) : (Z.views i).halt = (X.views i).halt := by
  cases h with
  | corrupt => rfl
  | sign j nonce honest active once =>
      by_cases hij : i = j
      · subst hij; simp [recordOwn]
      · simp [Function.update_of_ne hij]
  | send => rfl
  | deliver a before after queued =>
      by_cases hij : i = a.recipient
      · subst hij
        simp only [Function.update_self, receive]
        split_ifs <;> rfl
      · simp [Function.update_of_ne hij]
  | delete => rfl

theorem actions_halt {P : Parameters} {b : Bool} {r : ℕ} {X Z : World P} {l : List (Action P)}
    (h : RoundActions P b r X l Z) (i : Party P) : (Z.views i).halt = (X.views i).halt := by
  induction h with
  | nil => rfl
  | cons s _ ih => rw [ih, step_halt s]


theorem round_view {P : Parameters} {b : Bool} {E : Execution P} (run : IsExecution P b E)
    (r : ℕ) : ∃ X : World P, ((X.views = fun i => (X.views i)) ∧
      (∀ i, ((X.views i)).halt = ((E.state r).views i).halt) ∧ X.corrupt = (E.state (r+1)).corrupt ∧
      (∀ i, (E.state (r+1)).views i = if i ∈ X.corrupt then X.views i
          else closeLocal P b i (r+1) (X.views i))) := by
  obtain ⟨_, _, hr⟩ := run
  obtain ⟨X, hX, _, hs⟩ := hr r
  refine ⟨X, rfl, fun i => ?_, ?_, fun i => ?_⟩
  · rw [actions_halt hX i]
  · rw [hs]; rfl
  · rw [hs]; rfl

end EarlyStoppingEIG.Exact.Dev.L6

namespace EarlyStoppingEIG.Exact
open Dev.L6

theorem chk_lemma_6 (P : Parameters) (input : Bool) (E : Execution P)
    (run : IsExecution P input E)
    : ∀ i, Honest P E i → HaltsBy P E i (min ((faulty P E).card + 2) (P.t + 1)) := by
  intro i hi
  have key : ∀ r, (∃ q ≤ r, ∃ b, HaltsAt P E i q b) ∨ ((E.state r).views i).halt = none := by
    intro r
    induction r with
    | zero =>
        right
        have := run.1
        rw [this]; rfl
    | succ r ih =>
        rcases ih with ⟨q, hq, b, h⟩ | ih
        · exact Or.inl ⟨q, by omega, b, h⟩
        · obtain ⟨X, -, hh, hc, hv⟩ := round_view run r
          have hnc : i ∉ X.corrupt := by rw [hc]; exact hi _
          have hvi := hv i
          rw [if_neg hnc] at hvi
          have hhi : (X.views i).halt = none := by rw [hh, ih]
          by_cases hc' : ((r + 1 = 1 ∧ P.t = 0) ∨
              (2 ≤ r + 1 ∧ r + 1 ≤ P.t + 1 ∧
                (r + 1 = P.t + 1 ∨ coverAccepts P i (X.views i) (r + 1))))
          · left
            refine ⟨r + 1, le_refl _, stoppingBit P input i (X.views i) (r + 1), ?_⟩
            unfold HaltsAt
            rw [hvi]
            unfold closeLocal
            rw [if_neg (by simp [hhi]), if_pos hc']
          · right
            rw [hvi]
            unfold closeLocal
            rw [if_neg (by simp [hhi]), if_neg hc', hhi]
  set R := min ((faulty P E).card + 2) (P.t + 1) with hR
  rcases key R with ⟨q, hq, b, h⟩ | hnone
  · exact ⟨q, b, hq, h⟩
  · obtain ⟨r, hr⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
    rw [hr] at hnone
    rcases key r with ⟨q, hq, b, h⟩ | hprev
    · exact ⟨q, b, by omega, h⟩
    · exfalso
      obtain ⟨X, -, hh, hc, hv⟩ := round_view run r
      have hnc : i ∉ X.corrupt := by rw [hc]; exact hi _
      have hvi := hv i
      rw [if_neg hnc] at hvi
      have hhi : (X.views i).halt = none := by rw [hh, hprev]
      have hcond : ¬ ((r + 1 = 1 ∧ P.t = 0) ∨
              (2 ≤ r + 1 ∧ r + 1 ≤ P.t + 1 ∧
                (r + 1 = P.t + 1 ∨ coverAccepts P i (X.views i) (r + 1)))) := by
        intro hc'
        rw [hvi] at hnone
        unfold closeLocal at hnone
        rw [if_neg (by simp [hhi]), if_pos hc'] at hnone
        simp at hnone
      have hview : (E.state (r + 1)).views i = X.views i := by
        rw [hvi]; unfold closeLocal
        rw [if_neg (by simp [hhi]), if_neg hcond]
      push Not at hcond
      have hR1 : r + 1 ≤ P.t + 1 := by omega
      by_cases ht0 : P.t = 0
      · exact (hcond.1 (by omega)) ht0
      · have h2 : 2 ≤ r + 1 := by
          have : 1 ≤ (faulty P E).card + 2 := by omega
          omega
        have h3 := (hcond.2 h2 hR1).1
        have h4 := (hcond.2 h2 hR1).2
        have hlt : r + 1 < P.t + 1 := by omega
        have hf : r + 1 = (faulty P E).card + 2 := by omega
        apply h4
        refine ⟨faulty P E, ?_, ?_, ?_⟩
        · intro hmem
          classical
          unfold faulty at hmem
          obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hmem).2
          exact hi q hq
        · omega
        · intro j k hjk
          rw [← hview] at hjk
          exact lemma_5 P input E run i hi (r + 1) j k hjk

end EarlyStoppingEIG.Exact
end

theorem solution : type_of% @EarlyStoppingEIG.Exact.chk_lemma_6 := @EarlyStoppingEIG.Exact.chk_lemma_6
