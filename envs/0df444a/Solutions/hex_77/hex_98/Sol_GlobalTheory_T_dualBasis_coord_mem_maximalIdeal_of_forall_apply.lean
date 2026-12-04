-- Prove2me | solution 1 for GlobalTheory.T.dualBasis_coord_mem_maximalIdeal_of_forall_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:34.893478+00:00
-- url     : https://prove2.me/submissions/e7855d0f-21b4-40f4-b627-1f02e87f70ac

import Mathlib
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApply
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApplyStatement
import Theorems.hex_01.hex_27.Thm_GlobalTheory_dualBasis_coord_mem_maximalIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsLocalRing O] (M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.Projective O M] (k : ℕ) (lb : Module.Basis (Fin k) O (Module.Dual O M)) (l : Module.Dual O M), (∀ w, l w ∈ IsLocalRing.maximalIdeal O) → ∀ j, lb.repr l j ∈ IsLocalRing.maximalIdeal O := by
  first | exact @GlobalTheory.dualBasis_coord_mem_maximalIdeal | exact GlobalTheory.dualBasis_coord_mem_maximalIdeal | (intros; apply GlobalTheory.dualBasis_coord_mem_maximalIdeal <;> assumption)
end _root_.GlobalTheory.T
