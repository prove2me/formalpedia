-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.NmH_wedge_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:09:11.727322+00:00
-- url     : https://prove2.me/submissions/beb0a37c-0a6f-416e-b7bc-649b12e2bebf

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {c : ℤ} (hc : ¬ 1 ≤ c) {hP hN : ℕ} {J : Finset (Fin (r + K))} {m : Fin (r + K)}
    (hmr : r ≤ m.val) (H : NmH c hP (J.erase m)) : NmH c hN J := by
  classical
  refine ⟨fun hc' => absurd hc' hc, fun _ a ha => ?_⟩
  by_cases ham : a = m
  · subst ham; exact hmr
  · exact H.2 hc a (Finset.mem_erase.mpr ⟨ham, ha⟩)
end Formalism.MainNotions.LemmaBAlt
