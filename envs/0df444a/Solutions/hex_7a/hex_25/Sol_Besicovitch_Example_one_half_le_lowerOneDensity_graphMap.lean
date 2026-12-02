-- Prove2me | solution 1 for Besicovitch.Example.one_half_le_lowerOneDensity_graphMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:04.441559+00:00
-- url     : https://prove2.me/submissions/27a3095b-1202-4a32-9e55-58bd68552716

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
public import Theorems.hex_72.hex_77.Thm_Besicovitch_Example_ofReal_half_le_lowerOneDensity_graphMap

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 / 2) ≤ lowerOneDensity besicovitchSet (graphMap x) := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hct : c ≠ ⊤ := ne_top_of_lt hc
  have hcr : c.toReal < 1 / 2 := (ENNReal.lt_ofReal_iff_toReal_lt hct).mp hc
  have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  -- a `θ < 1` with `c ≤ θ / 2`
  have hθ : (2 * c.toReal + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hct).symm
    _ ≤ ENNReal.ofReal ((2 * c.toReal + 1) / 2 / 2) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ lowerOneDensity besicovitchSet (graphMap x) :=
        ofReal_half_le_lowerOneDensity_graphMap hx hθ
end Besicovitch.Example
