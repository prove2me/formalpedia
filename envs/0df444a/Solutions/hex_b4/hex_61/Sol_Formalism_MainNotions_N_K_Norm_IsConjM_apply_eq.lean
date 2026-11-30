-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.IsConjM.apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:31:23.356521+00:00
-- url     : https://prove2.me/submissions/d5b29f18-dcd1-468b-904f-9d7f05e92544

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {Γ : Type} {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.N.K.Norm
namespace IsConjM
theorem _root_.solution {M M' : Γ → Matrix n n K} (h : IsConjM M M') (g : Γ) :
    ∃ P Q : Matrix n n K, P * Q = 1 ∧ Q * P = 1 ∧ M' g = P * M g * Q := by
  obtain ⟨P, Q, h1, h2, h3⟩ := h
  exact ⟨P, Q, h1, h2, by rw [h3, Matrix.mul_assoc, h1, Matrix.mul_one]⟩
end IsConjM
end Formalism.MainNotions.N.K.Norm
