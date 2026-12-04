-- Prove2me | solution 1 for P2M_period_ring_base_base__D_mul_03accdf52239
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:22.492658+00:00
-- url     : https://prove2.me/submissions/c13b3ec1-625c-407e-8209-8e18d192c542

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
import Theorems.hex_22.hex_78.Thm_period_ring_base_BaseB_toBot_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open Topology Filter
open BaseB
variable (l : ℕ) [Fact l.Prime]
namespace period_ring_base
theorem _root_.solution : ∀ (g h : GQ l) x, σD (g * h) x = σD g (σD h x) := by
  intro g h x
  show galBdRField (toBot (g * h)) x = galBdRField (toBot g) (galBdRField (toBot h) x)
  rw [toBot_mul, galBdRField_mul]
  rfl
end period_ring_base
