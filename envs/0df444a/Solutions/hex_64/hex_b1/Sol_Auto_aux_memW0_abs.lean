-- Prove2me | solution 1 for Auto.aux_memW0_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:43:57.770796+00:00
-- url     : https://prove2.me/submissions/97f27006-4e6b-431d-af1e-f22f057d84b9

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] {f : E → ℝ} (hf : MemW0 f) :
    MemW0 (fun x => |f x|) := by
  refine ⟨hf.1.abs, ?_⟩
  have hEnvelope : wienerEnvelope (fun x => |f x|) 1 = wienerEnvelope f 1 := by
    funext x
    simp [wienerEnvelope, Real.norm_eq_abs]
  rw [hEnvelope]
  exact hf.2
end Auto
