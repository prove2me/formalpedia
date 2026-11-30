-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:57.913058+00:00
-- url     : https://prove2.me/submissions/842ac588-b755-4780-b698-b1dc5edeccd4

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
theorem _root_.solution {a b : L} (ha : a ≠ 0) (h : Valued.v b ≤ Valued.v a) :
    Valued.v b * Valued.v a⁻¹ ≤ 1 := by
  have ha' : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_inv₀]
  calc Valued.v b * (Valued.v a)⁻¹ ≤ Valued.v a * (Valued.v a)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ ha'
end GlobalTheory.CompanionTheory.DomGLVal
