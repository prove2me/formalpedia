-- Prove2me | solution 1 for Besicovitch.exists_norm_sub_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:55:22.109355+00:00
-- url     : https://prove2.me/submissions/bb9b6d2e-b20b-4295-84ff-aee6eb9075d9

module
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution {p q : E} {c : ℝ} (hp : ‖p‖ < c)
    (hpq : c ≤ ‖p - q‖) :
    ∃ a ∈ Icc (0 : ℝ) 1, ‖p - a • q‖ = c := by
  let f : ℝ → ℝ := fun a ↦ ‖p - a • q‖
  have hf : Continuous f := continuous_norm.comp
    (continuous_const.sub (continuous_id.smul continuous_const))
  have hc_mem : c ∈ Icc (f 0) (f 1) := by
    simpa [f] using ⟨hp.le, hpq⟩
  obtain ⟨a, ha, hfa⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hf.continuousOn hc_mem
  exact ⟨a, ha, hfa⟩
end Besicovitch
