-- Prove2me | solution 1 for GlobalTheory.HenQ.Basic.isClopen_Ov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:44.322666+00:00
-- url     : https://prove2.me/submissions/3443e941-1682-41cd-bbaf-d33bd08f8cf0

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GroundTheory.Automorphic UpperTheory.V.Af
open GlobalTheory.CuspRep (GA Af Ad pFin pLoc)
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Basic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.HenQ.Basic
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) : IsClopen (Formalism.UG.Ov K w : Set (w.adicCompletion K)) :=
  ⟨GroundTheory.Global.isClosed_adicCompletionIntegers w, GroundTheory.Global.isOpen_adicCompletionIntegers w⟩
end GlobalTheory.HenQ.Basic
