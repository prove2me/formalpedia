-- Prove2me | solution 1 for Auto.aux_enorm_fintype_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:49.773951+00:00
-- url     : https://prove2.me/submissions/94e29cb4-85a7-44d1-8fe1-9bf3031e882f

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
theorem _root_.solution {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ‖∏ i, f i‖ₑ = ∏ i, ‖f i‖ₑ := by
  classical
  change ‖(Finset.univ : Finset ι).prod f‖ₑ =
    (Finset.univ : Finset ι).prod (fun i => ‖f i‖ₑ)
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, enorm_mul]
end Auto
