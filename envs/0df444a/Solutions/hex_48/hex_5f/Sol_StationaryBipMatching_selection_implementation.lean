-- Prove2me | solution 1 for StationaryBipMatching.selection_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:10:12.356041+00:00
-- url     : https://prove2.me/submissions/312c2e63-d7fd-4b8b-82a1-8893b05237d2

import Definitions.hex_6a.hex_e7.Def_StationaryBipMatching_RAM2U2
import Theorems.hex_20.hex_ec.Thm_StationaryBipMatching_rule_policy_admissible
import Theorems.hex_b4.hex_c1.Thm_StationaryBipMatching_proposal_rule_measurable
import Theorems.hex_be.hex_d3.Thm_StationaryBipMatching_bg_rule_measurable

namespace SBMRam2
open StationaryBipMatching SBMRam DynStochMatching.Reward
open scoped Classical

variable {m k : ℕ}

theorem ruleHistory_congr (M : Market m k) (R1 R2 : Rule m k)
    (h : ∀ j L u, L.Pairwise (fun a b => a.1 < b.1) → R1 j L u = R2 j L u) (ω : RandomSeeds) :
    ∀ q, ruleHistory M R1 ω q = ruleHistory M R2 ω q
  | 0 => rfl
  | q+1 => by
    simp only [ruleHistory]
    rw [ruleHistory_congr M R1 R2 h ω q]
    split
    · rfl
    · rename_i j _
      rw [h j _ _ ?_]
      apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
      intro a a' hlt b hb b' hb'
      have ka : b.1 = a := by
        revert hb; split
        · split <;> simp_all <;> (rintro rfl; rfl)
        · simp
      have ka' : b'.1 = a' := by
        revert hb'; split
        · split <;> simp_all <;> (rintro rfl; rfl)
        · simp
      rw [ka, ka']; exact hlt

theorem sel_main (q : ℚ) (hq : 0 < q) :
    ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
      ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k), ∃ x : LPSol m k,
        M.IsTLPonOptimal x ∧ admissible M.toInstance (programPolicy O P [] M) ∧
        (M.IsVWHC x q (2 * q) → M.gain (programPolicy O P [] M) =
          M.gain (rulePolicy M (M.bgRule x q (2 * q)))) ∧
        (¬ M.IsVWHC x q (2 * q) → M.gain (programPolicy O P [] M) = M.gain (M.alg1Policy x)) := by
  refine ⟨progS q, ⟨4000, 4, fun O m k M params hp j L u _ => ?_⟩,
    fun O m k M => ⟨xOn O M, xOn_opt O M, ?_⟩⟩
  · have : params = [] := List.eq_nil_of_length_eq_zero hp
    subst this
    obtain ⟨b1, b2⟩ := poly_boundS m k L.length
    obtain ⟨t, n, h, -⟩ := s_run q hq O M j L u _ b1 b2
    exact ⟨t, n, h⟩
  · have key : ∀ R : Rule m k, (∀ j L u, L.Pairwise (fun a b => a.1 < b.1) →
        programRule O (progS q) [] M j L u = R j L u) → programPolicy O (progS q) [] M = rulePolicy M R := by
      intro R hR
      unfold programPolicy rulePolicy
      funext e ω
      rw [ruleHistory_congr M _ _ hR ω]
    by_cases hV : M.IsVWHC (xOn O M) (q : ℝ) (2 * (q : ℝ))
    · have hp := key _ (fun j L u hL => by rw [prog_rule_eqS q hq O M j L u hL, if_pos hV])
      rw [hp]
      exact ⟨rule_policy_admissible M _ (bg_rule_measurable M _ _ _), fun _ => rfl, fun h => absurd hV h⟩
    · have hp := key _ (fun j L u hL => by rw [prog_rule_eqS q hq O M j L u hL, if_neg hV])
      rw [hp]
      exact ⟨rule_policy_admissible M _ (proposal_rule_measurable M _), fun h => absurd h hV, fun _ => rfl⟩

end SBMRam2

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open StationaryBipMatching
open DynStochMatching.Reward

theorem solution (q : ℚ) (hq : 0 < q) (hq' : q < 1 / 10) :
    ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
      ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k), ∃ x : LPSol m k,
        M.IsTLPonOptimal x ∧ admissible M.toInstance (programPolicy O P [] M) ∧
        (M.IsVWHC x q (2 * q) →
          M.gain (programPolicy O P [] M) = M.gain (rulePolicy M (M.bgRule x q (2 * q)))) ∧
        (¬ M.IsVWHC x q (2 * q) →
          M.gain (programPolicy O P [] M) = M.gain (M.alg1Policy x)) :=
  SBMRam2.sel_main q hq
