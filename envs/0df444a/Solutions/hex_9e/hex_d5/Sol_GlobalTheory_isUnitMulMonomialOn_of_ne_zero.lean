-- Prove2me | solution 1 for GlobalTheory.isUnitMulMonomialOn_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:32.547894+00:00
-- url     : https://prove2.me/submissions/ab9170e4-b966-4284-8380-3535b05b4a8e

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Theorems.hex_24.hex_f3.Thm_GlobalTheory_exists_eq_unit_mul_monomial
import Theorems.hex_85.hex_39.Thm_GlobalTheory_notMem_coordDivisor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι κ : Type*} [Fintype ι] {S' : Finset ι} {r : ι → ℝ}
    {S : Finset κ} {v : (ι → ℂ) → κ → ℂ}
    (hv : ∀ j ∈ S, DifferentiableOn ℂ (fun z => v z j) (univ.pi fun i => Metric.ball 0 (r i)))
    (h0 : ∀ z ∈ univ.pi fun i => Metric.ball (0 : ℂ) (r i),
      z ∉ coordDivisor S' id → z ∉ coordDivisor S v) :
    IsUnitMulMonomialOn S v S' id (univ.pi fun i => Metric.ball 0 (r i)) := by
  classical
  intro j hj
  obtain ⟨u, m, hu, hu'⟩ := exists_eq_unit_mul_monomial S' (hv j hj) fun z hz hz' =>
    notMem_coordDivisor.1 (h0 z hz (notMem_coordDivisor.2 hz')) j hj
  exact ⟨u, m, hu.continuousOn, hu'⟩
end GlobalTheory
