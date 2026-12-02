-- Prove2me | solution 1 for UnitaryProducts.Paper.regulated_comp_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:26:30.269298+00:00
-- url     : https://prove2.me/submissions/ec73fac9-3f3a-48a8-bd5f-cc1f79b94234

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {H : ℝ → 𝕄} {a b c : ℝ} (hc : 0 < c) (h : IsRegulated H a b) :
    IsRegulated (fun x ↦ H (c * x)) (a / c) (b / c) := by
  have hcont : Continuous fun x : ℝ ↦ c * x := continuous_const.mul continuous_id
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨L, hL⟩ := h.1 (c * t) ⟨(div_le_iff₀' hc).mp ht.1, (lt_div_iff₀' hc).mp ht.2⟩
    exact ⟨L, hL.comp (hcont.continuousWithinAt.tendsto_nhdsWithin
      fun x hx ↦ mul_lt_mul_of_pos_left hx hc)⟩
  · obtain ⟨L, hL⟩ := h.2 (c * t) ⟨(div_lt_iff₀' hc).mp ht.1, (le_div_iff₀' hc).mp ht.2⟩
    exact ⟨L, hL.comp (hcont.continuousWithinAt.tendsto_nhdsWithin
      fun x hx ↦ mul_lt_mul_of_pos_left hx hc)⟩
end UnitaryProducts.Paper
