-- Prove2me | solution 1 for P2M_period_ring_base_base__C_mul_1004e426c6b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:20.260595+00:00
-- url     : https://prove2.me/submissions/39cd187c-8af8-48ab-a01a-70d811c8b08f

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
import Theorems.hex_22.hex_78.Thm_period_ring_base_BaseB_toBot_mul
import Theorems.hex_53.hex_b6.Thm_GroundTheory_PAdicHodge_galCp_mul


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
theorem _root_.solution : ∀ (g h : GQ l) x, σC (g * h) x = σC g (σC h x) := by
  intro g h x
  show galCp (toBot (g * h)) x = galCp (toBot g) (galCp (toBot h) x)
  rw [toBot_mul, galCp_mul]
  rfl
end period_ring_base
