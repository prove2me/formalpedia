-- Prove2me | solution 1 for UnitaryProducts.Regulated.translate_to_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:31.801136+00:00
-- url     : https://prove2.me/submissions/0ce83d96-af07-42a8-9dd5-26c8de205085

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_42.hex_15.Def_UnitaryProducts_Evolution_RegulatedDuhamel

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Regulated
namespace UnitaryProducts.Regulated
theorem _root_.solution {H : ℝ → 𝕄} {a b : ℝ}
    (hH : Regulated H a b) : Regulated (fun t ↦ H (t + a)) 0 (b - a) := by
  refine ⟨fun t ht ↦ (hH.1 (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩).imp fun L hL ↦ ?_,
    fun t ht ↦ (hH.2 (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩).imp fun L hL ↦ ?_⟩ <;>
  exact hL.comp ((continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin
    (fun _ hx ↦ add_lt_add_left hx a))
end UnitaryProducts.Regulated
