-- Prove2me | solution 1 for StationaryBipMatching.bg_rule_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:03.127039+00:00
-- url     : https://prove2.me/submissions/60b7198b-c7a0-4344-b766-dbd49c9a84df

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

open StationaryBipMatching DynStochMatching.Reward

namespace EASYmeas

lemma greedy_congr {m k : ℕ} (E : Fin m → Fin k → Prop) (j : Fin k) (L : List (ℕ × Fin m))
    (u u' : ℕ → ℝ) (h : ∀ r : Fin L.length, (u r < 1 / 2 ↔ u' r < 1 / 2)) :
    greedyTopBot E j L u = greedyTopBot E j L u' := by
  classical
  have h1 : (fun r : Fin L.length => decide (E (L.get r).2 j ∧ u r < 1 / 2)) =
      (fun r : Fin L.length => decide (E (L.get r).2 j ∧ u' r < 1 / 2)) := by
    funext r; simp only [h r]
  have h2 : (fun r : Fin L.length => decide (E (L.get r).2 j ∧ 1 / 2 ≤ u r)) =
      (fun r : Fin L.length => decide (E (L.get r).2 j ∧ 1 / 2 ≤ u' r)) := by
    funext r; simp only [← not_lt, h r]
  unfold greedyTopBot
  rw [h1, h2]

end EASYmeas

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (j : Fin k)
    (L : List (ℕ × Fin m)) (o : Option ℕ) :
    MeasurableSet {u : ℕ → ℝ | M.bgRule x ε ε' j L u = o} := by
  classical
  unfold Market.bgRule
  set E := M.bgKept x ε ε'
  let n := L.length
  let v : (ℕ → ℝ) → (Fin n → Bool) := fun u r => decide (u r < 1 / 2)
  let w : (Fin n → Bool) → (ℕ → ℝ) := fun b l => if h : l < n then (if b ⟨l, h⟩ then 0 else 1) else 0
  let G : (Fin n → Bool) → Option ℕ := fun b => greedyTopBot E j L (w b)
  have key : ∀ u, greedyTopBot E j L u = G (v u) := by
    intro u
    apply EASYmeas.greedy_congr
    intro r
    have hrn : (r : ℕ) < n := r.isLt
    simp only [w, v, dif_pos hrn]
    by_cases hr : u r < 1 / 2
    · simp only [hr, decide_true, if_true, true_iff]; norm_num
    · simp only [hr, decide_false, Bool.false_eq_true, if_false, false_iff]; norm_num
  have hv : Measurable v := by
    apply measurable_pi_lambda
    intro r
    apply measurable_to_countable'
    intro b
    have hs : MeasurableSet {u : ℕ → ℝ | u r < 1 / 2} :=
      measurableSet_lt (measurable_pi_apply _) measurable_const
    cases b
    · have : (fun u : ℕ → ℝ => decide (u r < 1 / 2)) ⁻¹' {false} = {u | u r < 1 / 2}ᶜ := by
        ext u; simp
      rw [this]; exact hs.compl
    · have : (fun u : ℕ → ℝ => decide (u r < 1 / 2)) ⁻¹' {true} = {u | u r < 1 / 2} := by
        ext u; simp
      rw [this]; exact hs
  have : {u : ℕ → ℝ | greedyTopBot E j L u = o} = v ⁻¹' {b | G b = o} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, key]
  rw [this]
  exact hv (Set.to_countable _).measurableSet
