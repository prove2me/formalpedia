-- Prove2me | solution 1 for Formalism.CountingSumsFrames.Har4.xDeg_single_inl
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:42:46.486807+00:00
-- url     : https://prove2.me/submissions/8a0a74f5-b02a-470e-9b25-4e8831dc76c8

import Definitions.hex_41.hex_30.Def_Formalism_PolynomialDimension_StatementHar
import Definitions.hex_56.hex_78.Def_Formalism_PolynomialDimension_MultinomialDepth_HarmonicDecompositionHolds
import Definitions.hex_d5.hex_17.Def_Formalism_PolynomialDimension_MultinomialDepth_DiagLaplacianDivPowMemSqrtFockLattice
import Definitions.hex_36.hex_75.Def_Formalism_PolynomialDimension_MultinomialDepth_SqrtFockGaussLatticeComparisonHolds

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
open Formalism.CountingSumsFrames.Har4
namespace Formalism.CountingSumsFrames.Har4
theorem _root_.solution {k : ℕ} (i : Fin k) (n : ℕ) : xDeg (Finsupp.single (Sum.inl i : XY k) n) = n := by
  simp [xDeg, Finsupp.single_apply]
end Formalism.CountingSumsFrames.Har4
