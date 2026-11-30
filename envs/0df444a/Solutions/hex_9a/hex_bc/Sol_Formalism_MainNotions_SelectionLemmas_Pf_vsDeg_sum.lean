-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.vsDeg_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:49:31.449342+00:00
-- url     : https://prove2.me/submissions/6b58301d-f539-416d-a2c7-b08c5bd4d00e

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_d7.hex_61.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_wtVS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r} {p : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (m : Fin n' × Fin (r + K) →₀ ℕ) :
    vsDeg m = ∑ t : Fin n', ∑ c : Fin (r + K), m (t, c) * wtVS (t, c) := by
  unfold vsDeg
  refine Finset.sum_congr rfl fun t _ => ?_
  have := sum_wtVS (fun c => m (t, c)) t
  beta_reduce at this
  exact this.symm
end Formalism.MainNotions.SelectionLemmas.Pf
