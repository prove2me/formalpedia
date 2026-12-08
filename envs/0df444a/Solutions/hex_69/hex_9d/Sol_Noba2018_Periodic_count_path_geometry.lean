-- Prove2me | solution 1 for Noba2018.Periodic.count_path_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:03:45.65137+00:00
-- url     : https://prove2.me/submissions/f13a0672-de62-4b67-93e1-fb2f1fb3062f

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Each locally finite ordered observation path has precisely the initial
segment of indices through a time, and the count is constant just to its right.
This pathwise fact is independent of the probabilistic Poisson hypotheses. -/
theorem solution {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) :
    (∀ n t, T n ω ≤ t ↔ n < count T t ω) ∧
    (∀ t, (fun s => count T s ω) =ᶠ[𝓝[Ici t] t] (fun _ => count T t ω)) := by
  have hex (t : ℝ≥0) : ∃ k, t < T k ω := by
    obtain ⟨k,hk⟩ := ((tendsto_atTop.1 htop (t+1)).exists)
    exact ⟨k, (lt_add_of_pos_right _ zero_lt_one).trans_le hk⟩
  have hpre (t : ℝ≥0) (n : ℕ) : T n ω ≤ t ↔ n < Nat.find (hex t) := by
    refine ⟨fun h => lt_of_not_ge (fun hn => ?_), fun h => ?_⟩
    · exact (not_le_of_gt ((Nat.find_spec (hex t)).trans_le (hmono.monotone hn))) h
    · exact le_of_not_gt (Nat.find_min (hex t) h)
  have hc (t : ℝ≥0) : count T t ω = Nat.find (hex t) := by
    unfold count
    let e : {j : ℕ // T j ω ≤ t} ≃ Fin (Nat.find (hex t)) :=
      { toFun := fun j => ⟨j.1, (hpre t j.1).mp j.2⟩
        invFun := fun j => ⟨j.1, (hpre t j.1).mpr j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa using Nat.card_congr e
  refine ⟨fun n t => (hc t).symm ▸ hpre t n, ?_⟩
  intro t
  let k := Nat.find (hex t)
  have hk : t < T k ω := Nat.find_spec (hex t)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk)] with s hst hsk
  suffices he : {j : ℕ | T j ω ≤ s} = {j : ℕ | T j ω ≤ t} by
    unfold count
    exact Nat.card_congr (Equiv.setCongr he)
  ext j
  change T j ω ≤ s ↔ T j ω ≤ t
  constructor
  · intro hj
    apply (hpre t j).2
    exact lt_of_not_ge (fun hjk =>
      (not_le_of_gt ((show s < T k ω from hsk).trans_le (hmono.monotone hjk))) hj)
  · intro hj
    exact hj.trans hst


