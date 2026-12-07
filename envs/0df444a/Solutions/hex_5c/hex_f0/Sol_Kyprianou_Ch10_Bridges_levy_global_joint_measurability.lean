-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.levy_global_joint_measurability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:23:30.868877+00:00
-- url     : https://prove2.me/submissions/b17d2108-fc13-4486-a78e-300dffb4dffd

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_ff.hex_6d.Thm_Kyprianou_Ch10_Bridges_levy_clamped_path_jointly_measurable_in_history
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) : Measurable (fun p : Time × Ω => X.path p.1 p.2) := by
  let F (n : ℕ) (p : Time × Ω) := X.path (min p.1 (n : Time)) p.2
  have hF (n : ℕ) : Measurable (F n) := by
    apply (levy_clamped_path_jointly_measurable_in_history X hX n).mono
    · change MeasurableSpace.prod _ _ ≤ MeasurableSpace.prod _ _
      unfold MeasurableSpace.prod
      exact sup_le_sup le_rfl (MeasurableSpace.comap_mono
        ((Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.1 n))
    · exact le_rfl
  apply measurable_of_tendsto_metrizable hF
  apply tendsto_pi_nhds.mpr
  intro p
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨n, hn⟩ := exists_nat_ge p.1
  filter_upwards [eventually_ge_atTop n] with j hj
  have hj' : p.1 ≤ (j : Time) := hn.trans (by exact_mod_cast hj)
  simp only [F, min_eq_left hj']
