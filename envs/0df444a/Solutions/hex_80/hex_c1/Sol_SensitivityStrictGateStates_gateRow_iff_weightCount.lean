-- Prove2me | solution 1 for SensitivityStrictGateStates.gateRow_iff_weightCount
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:08:23.52833+00:00
-- url     : https://prove2.me/submissions/69d529f3-1b00-4267-85c0-13fd0052b3ba

import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Definitions.hex_48.hex_a6.Def_Sensitivity214439_Phase0_Solutions_StrictGateStates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityFiniteRanks
end SensitivityFiniteRanks
namespace SensitivityGuardEvents
end SensitivityGuardEvents
namespace SensitivityProfile456
end SensitivityProfile456
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction
namespace SensitivityStrictGateStates
end SensitivityStrictGateStates
namespace SensitivityTargetEvents
end SensitivityTargetEvents


/-!
Exact finite-state semantics for the strict rows in the P/J recurrences.
Ordinary strict rows have zero tolerance and a disabled hard cutoff; warm
strict rows have allowance one and a finite hard cutoff. Both are represented
by the source's sum of two indicator weights, with legal total at most one.
-/
open SensitivityStrictGateStates
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityProfile456 SensitivityGuardEvents
open SensitivityFiniteRanks SensitivityTargetEvents
set_option autoImplicit false
variable {I Color V S : Type} {L : ℕ}


theorem lt_rank_iff {I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    (t : ℕ) (x : I → Bool) : t < rankHeight row x ↔ passes row t x := by
  unfold rankHeight
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨r, _, h⟩
    split_ifs at h with ha
    · have htl : t < L := by have := r.isLt; omega
      obtain ⟨c, hc⟩ := ha
      exact ⟨⟨t, htl⟩, rfl, c, hnested c ⟨t, htl⟩ r x (Fin.le_def.2 (by simp; omega)) hc⟩
    · omega
  · rintro ⟨j, hj, ha⟩
    exact ⟨j, Finset.mem_univ _, by rw [if_pos ha]; omega⟩

theorem active_iff {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    (t : ℕ) (x : ((V × S) × I) → Bool) (chk : Finset (V × S)) :
    guardActive row t x chk ↔ t < guardHeight row x chk := by
  unfold guardActive guardHeight
  rw [Finset.lt_sup_iff]
  exact exists_congr (fun s => and_congr_right (fun _ => (lt_rank_iff hnested t _).symm))

theorem sgc {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    (guards : GuardFamily V S) (recipe : GateRecipe S L) (v : V) (j : Fin L)
    (hshape : StrictGuardShape recipe j) (x : ((V × S) × I) → Bool) :
    ((guardCount row guards v (recipe.soft j) x ≤ recipe.allowance j ∧
      ∀ check ∈ guards v, ¬ guardActive row (recipe.hard j) x check) ↔
    weightCount row guards recipe v j x ≤ 1) ∧
    (weightCount row guards recipe v j x ≤ 1 →
      recipe.targets j (guardCount row guards v (recipe.soft j) x) = recipe.targets j (weightCount row guards recipe v j x)) := by
  have hc : ∀ t, guardCount row guards v t x = ∑ c ∈ guards v, (if t < guardHeight row x c then 1 else 0) := by
    intro t
    unfold guardCount
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun c _ => by simp only [active_iff hnested])
  have hw : weightCount row guards recipe v j x =
      guardCount row guards v (recipe.soft j) x + guardCount row guards v (effectiveHard recipe j) x := by
    rw [hc, hc, ← Finset.sum_add_distrib]
    rfl
  rcases hshape with ⟨hh, ha⟩ | ⟨hh, ha, hle⟩
  · have he : effectiveHard recipe j = recipe.soft j := by
      unfold effectiveHard; rw [if_neg (by omega)]
    rw [he] at hw
    have hnone : ∀ check ∈ guards v, ¬ guardActive row (recipe.hard j) x check := by
      intro c _ h
      rw [active_iff hnested, hh] at h
      have := guardHeight_le row x c
      omega
    refine ⟨?_, fun h => ?_⟩
    · rw [hw, ha]
      constructor
      · intro h; omega
      · intro h; exact ⟨by omega, hnone⟩
    · congr 1; omega
  · have he : effectiveHard recipe j = recipe.hard j := by
      unfold effectiveHard; rw [if_pos hh]
    rw [he] at hw
    have hmono : guardCount row guards v (recipe.hard j) x ≤ guardCount row guards v (recipe.soft j) x := by
      rw [hc, hc]
      apply Finset.sum_le_sum
      intro c _
      split_ifs <;> omega
    have hz : guardCount row guards v (recipe.hard j) x = 0 ↔ ∀ check ∈ guards v, ¬ guardActive row (recipe.hard j) x check := by
      unfold guardCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine ⟨?_, fun h => ?_⟩
    · rw [hw, ha, ← hz]; omega
    · congr 1; omega

theorem _root_.solution {row : RowFamily I Color L} (hnested : Nested row)
    (guards : GuardFamily V S) (recipe : GateRecipe S L) (v : V) (j : Fin L)
    (hshape : StrictGuardShape recipe j) (x : ((V × S) × I) → Bool) :
    gateRow row guards recipe v j x ↔
      weightCount row guards recipe v j x ≤ 1 ∧
      ∃ c assignment, assignment ∈ recipe.targets j (weightCount row guards recipe v j x) ∧
        ∀ s, row c (assignment s) (socketInput x (v,s))  := by
  have h := sgc hnested guards recipe v j hshape x
  unfold gateRow
  rw [← and_assoc, h.1]
  exact and_congr_right (fun hw => by rw [h.2 hw])


