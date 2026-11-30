-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.NmH_contr_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:09:05.698806+00:00
-- url     : https://prove2.me/submissions/70c10004-f6a5-46cf-bf16-ae2de202a4c0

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
    (H : NmH c hP (insert m J)) : NmH c hN J :=
  ⟨fun hc' => absurd hc' hc, fun _ a ha => H.2 hc a (Finset.mem_insert_of_mem ha)⟩
end Formalism.MainNotions.LemmaBAlt
