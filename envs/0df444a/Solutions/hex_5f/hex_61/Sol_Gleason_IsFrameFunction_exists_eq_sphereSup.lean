-- Prove2me | solution 1 for Gleason.IsFrameFunction.exists_eq_sphereSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:52:52.437168+00:00
-- url     : https://prove2.me/submissions/ced4f4f1-5161-4e53-a109-af749f466887

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_8a.hex_f5.Thm_Gleason_IsFrameFunction_exists_forall_le
public import Theorems.hex_2f.hex_b2.Thm_Gleason_le_sphereSup
public import Theorems.hex_ca.hex_82.Thm_Gleason_sphereSup_le


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) {M m : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    ∃ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 ∧ f p = sphereSup f := by
  obtain ⟨p, hp, h⟩ := hf.exists_forall_le hM hm
  exact ⟨p, hp, le_antisymm (le_sphereSup hM hp) (sphereSup_le h)⟩
end Gleason.IsFrameFunction
