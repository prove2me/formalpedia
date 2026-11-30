-- Prove2me | solution 1 for Real.integrableOn_Icc_rpow_mul_one_sub_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:19.874558+00:00
-- url     : https://prove2.me/submissions/82b6b2a1-f217-4eda-9506-5371a77722d5

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Theorems.hex_9a.hex_ff.Thm_Real_integrableOn_Icc_rpow_mul_sub_rpow

set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Real
namespace Real
theorem _root_.solution
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (c - 1)) (Set.Icc 0 1) :=
  integrableOn_Icc_rpow_mul_sub_rpow ha hc zero_le_one
end Real
