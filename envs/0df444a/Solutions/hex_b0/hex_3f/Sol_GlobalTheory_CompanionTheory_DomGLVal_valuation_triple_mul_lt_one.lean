-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.valuation_triple_mul_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:44.582463+00:00
-- url     : https://prove2.me/submissions/b3c5934e-7096-4e28-bbcb-fbfcc8556ad3

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DomGLVal
theorem _root_.solution {x y z : L} (h1 : Valued.v x * Valued.v z ≤ 1) (h2 : Valued.v y < 1) :
    Valued.v (x * y * z) < 1 := by
  rw [map_mul, map_mul, mul_right_comm]
  exact (mul_le_of_le_one_left' h1).trans_lt h2
end GlobalTheory.CompanionTheory.DomGLVal
