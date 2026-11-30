-- Prove2me | solution 1 for GlobalTheory.CompletedInvariants.eq_zero_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:29:10.088833+00:00
-- url     : https://prove2.me/submissions/495f8cb8-0c8b-4bb7-b74f-d564efad3c56

import Mathlib
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants
import Theorems.hex_53.hex_e7.Thm_GlobalTheory_CompletedInvariants_smodEq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory
open GlobalTheory.CompletedInvariants
namespace GlobalTheory.CompletedInvariants
theorem _root_.solution {R : Type} [CommRing R] (q : R) (h : IsAdicComplete (Ideal.span {q}) R)
    (z : R) (hz : ∀ k : ℕ, q ^ k ∣ z) : z = 0 := by
  refine IsHausdorff.haus h.toIsHausdorff z fun n => ?_
  rw [smodEq_iff, sub_zero]; exact hz n
end GlobalTheory.CompletedInvariants
