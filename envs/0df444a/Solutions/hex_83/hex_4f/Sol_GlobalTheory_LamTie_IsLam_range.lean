-- Prove2me | solution 1 for GlobalTheory.LamTie.IsLam.range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:57:08.886971+00:00
-- url     : https://prove2.me/submissions/98690e3d-f23b-4b49-bbbb-e090320857e4

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.LamTie
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} {Z : LamDat D}
namespace GlobalTheory.LamTie
namespace IsLam
theorem _root_.solution {i : X.Tw} {ι : ℂ →+* Kbar X i} {lam : X.abelian₂ i} {j a : Fin D.R.m} {s : ℕ} (h : IsLam X Z i ι lam j a s) :
    1 ≤ s ∧ s ≤ BlochKatoReduction.Gen.NFun D.R + 1 :=
  ⟨by exact_mod_cast h.2.1.2.1, by exact_mod_cast h.2.1.2.2⟩
end IsLam
end GlobalTheory.LamTie
