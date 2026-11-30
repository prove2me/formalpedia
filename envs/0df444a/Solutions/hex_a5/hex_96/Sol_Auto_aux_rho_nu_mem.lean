-- Prove2me | solution 1 for Auto.aux_rho_nu_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:37:04.901462+00:00
-- url     : https://prove2.me/submissions/a097e4b5-9d74-40d9-add4-d32a31a33dc5

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (_hn : 2 ≤ n) :
    aux_reductionNu n ∈ Set.Ico (-1 : ℝ) 0 := by
  unfold aux_reductionNu
  split <;> norm_num
end Auto
