-- Prove2me | solution 1 for UpperTheory.V.WeylC.extGL_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:54:05.54459+00:00
-- url     : https://prove2.me/submissions/f022476c-b304-438f-bac9-097dc623592b

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
import Theorems.hex_ac.hex_ff.Thm_GlobalTheory_GKCoh_extGL_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
omit [NumberField E]
namespace UpperTheory.V.WeylC
theorem _root_.solution (f : GL (Fin a) (Cinf E) → ℂ) : extGL f (oneL E a) = f 1 := extGL_val f 1
end UpperTheory.V.WeylC
