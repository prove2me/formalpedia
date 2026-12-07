-- Prove2me | solution 2 for Formalism.CountingSumsFrames.Har2.polAB_eq_restrict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:00.777909+00:00
-- url     : https://prove2.me/submissions/ebc6cf5f-5201-4891-bf13-48caf7d4b16d

import Definitions.hex_41.hex_30.Def_Formalism_PolynomialDimension_StatementHar
import Definitions.hex_56.hex_78.Def_Formalism_PolynomialDimension_MultinomialDepth_HarmonicDecompositionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.CountingSumsFrames
open Har2
open Formalism.CountingSumsFrames.Har2
variable {K : Type} [Field K] {k : ℕ}
theorem solution (A B : ℕ) :
    PolAB K k A B = restrictSupport K {m : XY k →₀ ℕ | xDeg m = A ∧ yDeg m = B} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
