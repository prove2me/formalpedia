-- Prove2me | solution 1 for Auto.aux_memW0_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:14:15.86896+00:00
-- url     : https://prove2.me/submissions/9b632508-988e-4491-8c55-dce8e2d21c6b

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_81.hex_aa.Thm_Auto_aux_memW0_add
public import Theorems.hex_0a.hex_33.Thm_Auto_aux_memW0_neg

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
    [MeasureSpace E] [BorelSpace E] {f g : E → ℝ} (hf : MemW0 f) (hg : MemW0 g) :
    MemW0 (fun x => f x - g x) := by
  have hneg : MemW0 (fun x => -g x) := aux_memW0_neg hg
  simpa [sub_eq_add_neg] using aux_memW0_add hf hneg
end Auto
