-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DomGLVal.ratio_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:29.013489+00:00
-- url     : https://prove2.me/submissions/04ab9157-fe60-40fc-8453-d492dd0789b7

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
theorem _root_.solution {a b : L} (ha : a ≠ 0) (h : Valued.v b ≤ cc * Valued.v a) (m : ℕ) :
    Valued.v (b ^ m) * Valued.v (a ^ m)⁻¹ ≤ cc ^ m := by
  have ha' : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_inv₀, map_pow, map_pow]
  have h1 : Valued.v b ^ m ≤ (cc * Valued.v a) ^ m := by gcongr
  calc Valued.v b ^ m * (Valued.v a ^ m)⁻¹ ≤ (cc * Valued.v a) ^ m * (Valued.v a ^ m)⁻¹ := by gcongr
    _ = cc ^ m := by rw [mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha'), mul_one]
end GlobalTheory.CompanionTheory.DomGLVal
