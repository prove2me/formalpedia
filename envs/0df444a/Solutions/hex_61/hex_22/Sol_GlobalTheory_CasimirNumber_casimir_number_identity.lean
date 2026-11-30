-- Prove2me | solution 1 for GlobalTheory.CasimirNumber.casimir_number_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:43:53.429038+00:00
-- url     : https://prove2.me/submissions/640e6081-1ae1-4d17-b3d0-c3c46cd42f3e

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPair
import Theorems.hex_55.hex_f5.Thm_GlobalTheory_CasimirNumber_rhoSq_eq
import Theorems.hex_fd.hex_23.Thm_GlobalTheory_CasimirNumber_normSq_lamA
import Theorems.hex_b4.hex_7d.Thm_P2M_GlobalTheory_CasimirNumber_normSq_lamA__64f58afbaf5f
import Theorems.hex_41.hex_c0.Thm_P2M_GlobalTheory_CasimirNumber_normSq_lamM__fa4b4cfe4173

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.CasimirNumber
namespace GlobalTheory.CasimirNumber
theorem _root_.solution : ∀ (t : ℕ) (al be ga de : List ℚ), HypA t al be ga de → normSq (lamA' t al be ga de) - rhoSq (al.length + be.length + ga.length + de.length + t) = normSq (lamA al be ga de) - rhoSq (al.length + be.length + ga.length + de.length) - ((al.length + be.length + ga.length + de.length : ℕ) : ℚ) * ((al.length + be.length + ga.length + de.length + t : ℕ) : ℚ) * (t : ℚ) / 4 ∧ normSq (lamM' t al be ga de) = normSq (lamA' t al be ga de) := by
  intro t al be ga de _
  refine ⟨?_, by rw [normSq_lamM', normSq_lamA']⟩
  rw [normSq_lamA', normSq_lamA, rhoSq_eq, rhoSq_eq, rhoSq_eq]
  push_cast
  ring
end GlobalTheory.CasimirNumber
