-- Prove2me | solution 1 for GlobalTheory.GenFibMap.genFibMap_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:57.955717+00:00
-- url     : https://prove2.me/submissions/91e44684-4b24-4ed4-a6ae-a5139cdb3479

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_74.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapCompAlgebraMap
import Theorems.hex_ef.hex_e2.Thm_GlobalTheory_GenFibMap_genFibMap_apply
import Theorems.hex_c7.hex_ef.Thm_GlobalTheory_GenFibMap_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GenFibMap
variable {A A' A'' X X' X'' : Type} [CommRing A] [CommRing A'] [CommRing A''] [CommRing X]
  [CommRing X'] [CommRing X''] [Algebra A X] [Algebra A' X'] [Algebra A'' X'']
namespace GlobalTheory.GenFibMap
theorem _root_.solution (φ : A →+* A) (χ : X →+* X)
    (hc : ∀ a, χ (algebraMap A X a) = algebraMap A X (φ a))
    (hφ : ∀ a ∈ nonZeroDivisors A, φ a ∈ nonZeroDivisors A)
    (P : Ideal X) [P.IsPrime] (hP : P = P.comap χ) (hχ : ∀ y, χ y = y) :
    genFibMap φ χ hc hφ P P hP = RingHom.id _ := by
  refine ext P (fun y => ?_)
  simp only [RingHom.id_apply, genFibMap_apply, hχ]
end GlobalTheory.GenFibMap
