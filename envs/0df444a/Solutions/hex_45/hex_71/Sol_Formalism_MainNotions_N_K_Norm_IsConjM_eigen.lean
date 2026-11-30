-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.IsConjM.eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:24.619485+00:00
-- url     : https://prove2.me/submissions/6c203342-9460-4b20-86cc-9d7305f51735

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
theorem _root_.solution {M M' : Γ → Matrix n n K} (h : IsConjM M M') (c : Γ → K)
    (hu : ∃ u : n → K, u ≠ 0 ∧ ∀ g, (M' g).mulVec u = c g • u) :
    ∃ u : n → K, u ≠ 0 ∧ ∀ g, (M g).mulVec u = c g • u := by
  obtain ⟨P, Q, h1, h2, h3⟩ := h.symm
  obtain ⟨u, hu0, hu⟩ := hu
  refine ⟨P.mulVec u, fun h0 => hu0 ?_, fun g => ?_⟩
  · have := congrArg (Matrix.mulVec Q) h0
    rwa [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · rw [Matrix.mulVec_mulVec, ← h3, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
end IsConjM
end Formalism.MainNotions.N.K.Norm
