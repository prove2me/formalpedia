-- Prove2me | solution 1 for SYK.CLT.standardSetting_Z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:39:47.648858+00:00
-- url     : https://prove2.me/submissions/a6946da8-a348-43d5-b19a-e81c09a23eff

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Definitions.hex_d7.hex_2f.Def_SYK_CLT_Normalization
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_0b.hex_54.Def_SYK_CLT_StandardModel
public import Theorems.hex_e1.hex_93.Thm_SYK_CLT_partitionFunction_standard


set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (q + 2 * n) q) :
    (standardSetting q hq hq4).Z β n g =
      (((2 : ℂ) ^ ((q + 2 * n) / 2))⁻¹ *
        SYK.partitionFunction (β : ℂ)
          (normalizedHamiltonian ((standardSetting q hq hq4).params n)
            ((standardSetting q hq hq4).majorana n) g)).re := by
  exact congrArg Complex.re
    (partitionFunction_standard ((standardSetting q hq hq4).params n)
      ((standardSetting q hq hq4).N_even n) (β : ℂ) g)
end SYK.CLT
