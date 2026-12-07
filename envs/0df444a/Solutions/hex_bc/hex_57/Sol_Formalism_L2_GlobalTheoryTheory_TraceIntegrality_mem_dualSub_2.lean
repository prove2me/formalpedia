-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_dualSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:12.655121+00:00
-- url     : https://prove2.me/submissions/3ec0c3c4-8df0-4938-9cd6-130d0f595f73

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution (S : HSpace E) (L : Submodule (𝓞 E) S.V) (x : S.V) :
    x ∈ dualSub S L ↔ ∀ y ∈ L, S.hT y x ∈ (algebraMap (𝓞 E) E).range := by 
  exact Iff.rfl
