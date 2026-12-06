-- Prove2me | solution 1 for P2M_period_ring_base_BaseC___u_c4a9b67a40fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:37.28838+00:00
-- url     : https://prove2.me/submissions/8d91249d-3e58-400f-996d-3fc9b9857a19

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
import Theorems.hex_1e.hex_41.Thm_period_ring_base_BaseC_inv_uniq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseC
theorem _root_.solution : ι l (u l) = qQ l ((l : ℚ_[l])⁻¹) := by
  refine inv_uniq (c := (l : BdR l)) ?_ ?_
  · rw [← map_natCast (ι l) l, ← map_mul, u_mul, map_one]
  · rw [← map_natCast (qQ l) l, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero), map_one]
end period_ring_base.BaseC
