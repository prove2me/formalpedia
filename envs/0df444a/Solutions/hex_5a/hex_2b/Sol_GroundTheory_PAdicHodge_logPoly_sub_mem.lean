-- Prove2me | solution 1 for GroundTheory.PAdicHodge.logPoly_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:11.306155+00:00
-- url     : https://prove2.me/submissions/a90d2035-94a0-41f0-bd84-0acff6e84f29

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {R : Type*} [CommRing R]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (k : ℕ) {z w : R} {J : Ideal R} (h : z - w ∈ J) :
    logPoly k z - logPoly k w ∈ J := by
  rw [logPoly, logPoly, ← Finset.sum_sub_distrib]
  refine J.sum_mem fun i _ => ?_
  rw [← mul_sub]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow z w i
  rw [hc]
  exact J.mul_mem_left _ (J.mul_mem_right _ h)
end GroundTheory.PAdicHodge
