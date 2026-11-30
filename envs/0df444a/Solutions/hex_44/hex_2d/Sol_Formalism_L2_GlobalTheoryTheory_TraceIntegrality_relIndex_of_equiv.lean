-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.relIndex_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:04.09705+00:00
-- url     : https://prove2.me/submissions/ec7ff192-e562-4d19-a2c4-957ccd1f683f

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Theorems.hex_b3.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_card_quot_nat
import Theorems.hex_38.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dualSub_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
    (L : Submodule (𝓞 E) S.V) (T : ℕ)
    (e : Nonempty ((Formalism.HermitianLatticesTheory.dual S.hT L ⧸ L.comap (Formalism.HermitianLatticesTheory.dual S.hT L).subtype) ≃ₗ[𝓞 E]
      (𝓞 E ⧸ Ideal.span {((T : ℕ) : 𝓞 E)}))) :
    L.toAddSubgroup.relIndex (Formalism.MainNotions.flipTwoThree.dualSub S L) = T ^ Module.finrank ℚ E := by
  obtain ⟨e⟩ := e
  rw [dualSub_eq, ← card_quot_nat E T, ← Nat.card_congr e.toEquiv]
  rfl
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
