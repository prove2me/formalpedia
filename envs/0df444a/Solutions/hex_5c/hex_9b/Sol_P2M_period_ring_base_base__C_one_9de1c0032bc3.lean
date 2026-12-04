-- Prove2me | solution 1 for P2M_period_ring_base_base__C_one_9de1c0032bc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:31:02.70658+00:00
-- url     : https://prove2.me/submissions/e7fc156a-8276-4990-a1aa-4243d6c887a5

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
import Theorems.hex_44.hex_9a.Thm_period_ring_base_BaseB_toBot_one
import Theorems.hex_04.hex_50.Thm_GroundTheory_PAdicHodge_galCp_one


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
theorem _root_.solution : ∀ x, σC (1 : GQ l) x = x := by
  intro x
  show galCp (toBot 1) x = x
  rw [toBot_one, galCp_one]
  rfl
end period_ring_base
