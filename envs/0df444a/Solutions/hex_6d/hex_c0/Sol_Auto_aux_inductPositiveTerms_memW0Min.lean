-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.memW0Min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:55.85968+00:00
-- url     : https://prove2.me/submissions/ea8c8aea-a8f4-462a-ac13-e542c16ef88f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_9e.hex_a6.Thm_Auto_aux_inductPositiveTerms_memW0ConstMulNonneg
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_81.hex_aa.Thm_Auto_aux_memW0_add
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    {f g : E → ℝ} (hf : MemW0 f) (hg : MemW0 g) :
    MemW0 (fun x => min (f x) (g x)) := by
  have hsum : MemW0 (fun x => f x + g x - |f x - g x|) :=
    aux_memW0_sub (aux_memW0_add hf hg) (aux_memW0_abs (aux_memW0_sub hf hg))
  have hhalf := memW0ConstMulNonneg hsum (1 / 2 : ℝ) (by norm_num)
  convert hhalf using 1
  funext x
  rcases le_total (f x) (g x) with hfg | hgf
  · rw [min_eq_left hfg, abs_of_nonpos (sub_nonpos.mpr hfg)]
    ring
  · rw [min_eq_right hgf, abs_of_nonneg (sub_nonneg.mpr hgf)]
    ring
end Auto.aux_inductPositiveTerms
