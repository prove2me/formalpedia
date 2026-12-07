-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_finite_stopped_state_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:50:14.184623+00:00
-- url     : https://prove2.me/submissions/8d9f9b9d-d568-4c7e-89cf-a740fc3c8eea

import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω V : Type*} [m : MeasurableSpace Ω] [MeasurableSpace V]
    {F : Filtration ℝ≥0 m} (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ)
    (X : ℝ≥0 → Ω → V) (default : V)
    (hCap : ∀ r : ℝ≥0, Measurable[F r] (fun w => X (min (θ w) (r : ℝ≥0∞)).toNNReal w)) :
    Measurable[hθ.measurableSpace] (fun w =>
      (θ w, if θ w = ⊤ then default else X (θ w).toNNReal w)) := by
  let z := fun w => if θ w = ⊤ then default else X (θ w).toNNReal w
  let cap (r : ℝ≥0) := fun w => X (min (θ w) (r : ℝ≥0∞)).toNNReal w
  have hc (r : ℝ≥0) (w : Ω) (hw : θ w ≤ (r : ℝ≥0∞)) : z w = cap r w := by
    have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hw
    simp [z,cap,hfin,min_eq_left hw]
  have hM : Measurable[hθ.measurableSpace] z := by
    intro B hB
    have hSect (r : ℝ≥0) :
        z ⁻¹' B ∩ {w | θ w ≤ (r : ℝ≥0∞)} =
        cap r ⁻¹' B ∩ {w | θ w ≤ (r : ℝ≥0∞)} := by
      ext w
      exact and_congr_left (fun hw => by change z w ∈ B ↔ cap r w ∈ B; rw [hc r w hw])
    refine (hθ.measurableSet _).mpr ⟨?_,fun r => ?_⟩
    · have htop : MeasurableSet[⨆ t, F t] {w | θ w = ⊤} :=
        measurableSet_singleton (⊤ : ℝ≥0∞) |> hθ.measurable_iSup
      have hAll :
          z ⁻¹' B =
            ({w | θ w = ⊤} ∩ (fun _ : Ω => default) ⁻¹' B) ∪
              ⋃ n : ℕ, (cap (n : ℝ≥0) ⁻¹' B ∩ {w | θ w ≤ ((n : ℝ≥0) : ℝ≥0∞)}) := by
        ext w
        by_cases hfin : θ w = ⊤
        · simp [z,hfin]
        · constructor
          · intro hw
            obtain ⟨n,hn⟩ := exists_nat_gt (θ w).toNNReal
            have hle : θ w ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
              rw [← ENNReal.coe_toNNReal hfin]
              exact_mod_cast hn.le
            apply Or.inr
            apply mem_iUnion.mpr
            refine ⟨n,?_⟩
            refine ⟨?_,hle⟩
            change cap (n : ℝ≥0) w ∈ B
            rw [← hc (n : ℝ≥0) w hle]
            exact hw
          · intro hw
            rcases hw with hl|hr
            · exact (hfin hl.1).elim
            · obtain ⟨n,hn⟩ := mem_iUnion.mp hr
              have hh : θ w ≤ ((n : ℝ≥0) : ℝ≥0∞) := by simpa using hn.2
              change z w ∈ B
              rw [hc (n : ℝ≥0) w hh]
              exact hn.1
      rw [hAll]
      refine (htop.inter (measurable_const hB)).union (MeasurableSet.iUnion fun n => ?_)
      exact (le_iSup F (n : ℝ≥0)) _
        ((hCap (n : ℝ≥0) hB).inter (show MeasurableSet[F (n : ℝ≥0)]
          {w | θ w ≤ ((n : ℝ≥0) : ℝ≥0∞)} from hθ.measurableSet_le (n : ℝ≥0)))
    · change MeasurableSet[F r] (z ⁻¹' B ∩ {w | θ w ≤ (r : ℝ≥0∞)})
      rw [hSect]
      exact (hCap r hB).inter (hθ.measurableSet_le r)
  exact hθ.measurable.prodMk hM
