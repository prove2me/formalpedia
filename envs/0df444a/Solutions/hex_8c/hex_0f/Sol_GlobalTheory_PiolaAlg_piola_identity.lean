-- Prove2me | solution 1 for GlobalTheory.PiolaAlg.piola_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:05:04.880841+00:00
-- url     : https://prove2.me/submissions/5e910190-1c07-4d52-8018-299b9c865671

import Mathlib
import Definitions.hex_ce.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFree
import Theorems.hex_85.hex_be.Thm_GlobalTheory_PiolaAlg_piola

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PiolaAlg
open Finset Matrix
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
namespace GlobalTheory.PiolaAlg
theorem _root_.solution : ∀ {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (δ : ι → Derivation K R R) (M : Matrix ι ι R),
    (∀ h i j, δ h (M i j) = δ i (M h j)) → ∀ j, ∑ i, δ i (M.adjugate j i) = 0 :=
  fun δ M hM j => piola δ M hM j
end GlobalTheory.PiolaAlg
