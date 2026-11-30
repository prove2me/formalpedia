-- Prove2me | solution 1 for SYK.CLT.standard_partition_and_log_partition_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:43.849596+00:00
-- url     : https://prove2.me/submissions/68526fb4-4685-404b-9bc8-782d2229da02

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Definitions.hex_d7.hex_2f.Def_SYK_CLT_Normalization
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_0b.hex_54.Def_SYK_CLT_StandardModel
public import Theorems.hex_eb.hex_23.Thm_SYK_CLT_partition_and_log_partition_clt


set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution {q : ℕ}
    (hq : Even q) (hq4 : 4 ≤ q)
    (hFE : AnnealedInput q (standardSetting q hq hq4)) :
    let S := standardSetting q hq hq4
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 →
        Tendsto (S.annealedFreeEnergy β) atTop (𝓝 (hFE.ℓ β)) ∧
        TendstoInDistribution (S.relativeFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q)
          (gaussianReal 0 (limitVariance q hFE.ℓ β)) ∧
        TendstoInDistribution (S.logFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q)
          (gaussianReal 0 (limitVariance q hFE.ℓ β)) ∧
        0 < limitVariance q hFE.ℓ β ∧ (∀ n, 0 < S.varianceZ β n) ∧
        TendstoInDistribution (S.standardizedFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q) (gaussianReal 0 1) :=
  partition_and_log_partition_clt (standardSetting q hq hq4) hFE
end SYK.CLT
