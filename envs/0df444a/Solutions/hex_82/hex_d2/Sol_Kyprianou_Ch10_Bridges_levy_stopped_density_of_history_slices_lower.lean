-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.levy_stopped_density_of_history_slices_lower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:48:38.364132+00:00
-- url     : https://prove2.me/submissions/36760ed5-4c50-41e9-a018-865770f7397b

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_c9.hex_5f.Thm_Kyprianou_Ch10_Bridges_levy_density_right_limit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Function
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : Time) (Q : Measure Ω) (A : Set Ω)
    (σ : Ω → Time) (s : ℕ → ℕ → Time) (k : ℕ → Ω → ℕ)
    (hs : ∀ n j, 0 < s n j)
    (hHist : ∀ n j, MeasurableSet[levyNaturalPast X (s n j)]
      (A ∩ {w | k n w = j}))
    (hD : ∀ (t : Time) (E : Set Ω), 0 < t → MeasurableSet[levyNaturalPast X t] E →
      Q E = ∫⁻ w in E, levyDensity X x t w ∂X.law (x : ℝ))
    (hm : ∀ j : Time, Measurable (levyDensity X x j))
    (hk : ∀ᵐ w ∂(X.law (x : ℝ)).restrict A,
      (∀ n, σ w ≤ s n (k n w)) ∧ Tendsto (fun n => s n (k n w)) atTop (nhds (σ w))) :
    (∫⁻ w in A, levyDensity X x (σ w) w ∂X.law (x : ℝ)) ≤ Q A := by
  let P := X.law (x : ℝ)
  let E (n j : ℕ) := A ∩ {w | k n w = j}
  let D (n : ℕ) (w : Ω) := levyDensity X x (s n (k n w)) w
  have hE (n j : ℕ) : MeasurableSet (E n j) :=
    (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.1 (s n j) _ (hHist n j)
  have hi (n : ℕ) : Pairwise (Disjoint on E n) := by
    intro i j hij
    exact Set.disjoint_left.2 (fun w (hw : w ∈ E n i) (hw' : w ∈ E n j) =>
      hij (hw.2.symm.trans hw'.2))
  have hU (n : ℕ) : (⋃ j : ℕ, E n j) = A := by
    ext w
    exact ⟨fun hw => ((mem_iUnion.mp hw).choose_spec).1,
      fun hw => mem_iUnion.mpr ⟨k n w,hw,rfl⟩⟩
  have hmeas (n : ℕ) : AEMeasurable (D n) (P.restrict A) := by
    have heqn : (D n) =ᵐ[P.restrict A]
        (fun w => ⨆ j, (E n j).indicator (levyDensity X x (s n j)) w) := by
      have hA : MeasurableSet A := hU n ▸ MeasurableSet.iUnion (hE n)
      filter_upwards [ae_restrict_mem (μ := P) hA] with w hw
      apply le_antisymm
      · exact le_iSup_of_le (k n w) (by rw [indicator_of_mem (show w ∈ E n (k n w) from ⟨hw,rfl⟩)])
      · refine iSup_le fun j => ?_
        by_cases hj : k n w = j
        · rw [indicator_of_mem (show w ∈ E n j from ⟨hw,hj⟩)]
          simp [D,hj]
        · rw [indicator_of_notMem (show w ∉ E n j from fun h => hj h.2)]
          exact zero_le
    exact ((Measurable.iSup fun j => (hm _).indicator (hE n j)).aemeasurable).congr heqn.symm
  have hIntegral (n : ℕ) : (∫⁻ w in A, D n w ∂P) = Q A := by
    rw [← hU n, lintegral_iUnion (hE n) (hi n), measure_iUnion (hi n) (hE n)]
    congr 1
    funext j
    rw [hD _ _ (hs n j) (hHist n j)]
    exact setLIntegral_congr_fun (hE n j) (fun w hw => by
      have h : k n w = j := hw.2
      simp only [D, h])
  have hLim : (fun w => liminf (fun n => D n w) atTop) =ᵐ[P.restrict A]
      (fun w => levyDensity X x (σ w) w) := by
    filter_upwards [hk] with w hw
    exact (levy_density_right_limit X hX x (σ w) w (fun n => s n (k n w)) hw.2 hw.1).liminf_eq
  rw [← lintegral_congr_ae hLim]
  exact (lintegral_liminf_le' hmeas).trans (liminf_le_of_frequently_le
    (Frequently.of_forall (fun n => (hIntegral n).le)))
