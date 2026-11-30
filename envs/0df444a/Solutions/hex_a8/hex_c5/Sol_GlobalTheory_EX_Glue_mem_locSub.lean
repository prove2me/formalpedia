-- Prove2me | solution 1 for GlobalTheory.EX.Glue.mem_locSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:09:39.091749+00:00
-- url     : https://prove2.me/submissions/f7fb1bc1-722b-4d2e-97b0-4500e3dc68c7

import Mathlib
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_c7.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.Glue
open Formalism.BasicNotions NumberField IsDedekindDomain
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module (𝓞 K) V]
namespace GlobalTheory.EX.Glue
theorem _root_.solution {w : HeightOneSpectrum (𝓞 K)} {M : Submodule (𝓞 K) V} {x : V} :
    x ∈ locSub w M ↔ InLoc w M x := Iff.rfl
end GlobalTheory.EX.Glue
