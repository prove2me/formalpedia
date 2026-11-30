-- Prove2me | solution 1 for GlobalTheory.MomOne.TaylorRead.iteratedDeriv_comp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:40:15.492593+00:00
-- url     : https://prove2.me/submissions/a9c62ae1-addd-46bf-b33c-72bd24f3e521

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TaylorRead
namespace GlobalTheory.MomOne.TaylorRead
theorem _root_.solution (F : ℂ → ℂ) (α : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => F (α * z)) = fun x => α ^ n * iteratedDeriv n F (α * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field, deriv_comp_mul_left, iteratedDeriv_succ,
      smul_eq_mul]
    ring
end GlobalTheory.MomOne.TaylorRead
