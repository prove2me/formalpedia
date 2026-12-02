-- Prove2me | solution 1 for UnitaryProducts.Prose.constant_truncation_error_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:05.738826+00:00
-- url     : https://prove2.me/submissions/4f1e96cf-fe16-4ee3-81b0-976cdec3a4a0

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution :
    ∃ x : ℝ, ∀ _t : ℝ, 0 < x - truncBits 0 x := by
  refine ⟨1 / 2, fun _t ↦ ?_⟩
  have htrunc : truncBits 0 (1 / 2) = 0 := by
    norm_num [truncBits, level]
  rw [htrunc]
  norm_num
end UnitaryProducts.Prose
