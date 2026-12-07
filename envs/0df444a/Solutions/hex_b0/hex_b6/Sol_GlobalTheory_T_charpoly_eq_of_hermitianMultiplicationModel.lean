-- Prove2me | solution 1 for GlobalTheory.T.charpoly_eq_of_hermitianMultiplicationModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:39:11.189479+00:00
-- url     : https://prove2.me/submissions/b2a0a69d-9ea1-4069-917d-0e05c3308ce7

import Mathlib
import Definitions.hex_91.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfHermitianMultiplicationModel
import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_c6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfHermitianMultiplicationModelStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_45.hex_0f.Thm_GlobalTheory_KapLat_charpoly_of_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E) (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E) (n : ℕ) (Q : (w.adicCompletion E)[X]) (B : GlobalTheory.UnitLemma.InvAlg K) (u x : B.A) (γ : GLw n w), Q.Monic → Fits w e B Q u → IsModel w e B u x γ → γ.val.charpoly = Q := by
  first | exact @GlobalTheory.KapLat.charpoly_of_model | exact GlobalTheory.KapLat.charpoly_of_model | (intros; apply GlobalTheory.KapLat.charpoly_of_model <;> assumption)
end _root_.GlobalTheory.T
