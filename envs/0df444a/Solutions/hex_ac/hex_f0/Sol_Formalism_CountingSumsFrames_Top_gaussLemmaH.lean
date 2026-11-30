-- Prove2me | solution 1 for Formalism.CountingSumsFrames.Top.gaussLemmaH
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T13:53:08.038273+00:00
-- url     : https://prove2.me/submissions/73e66441-7b62-4c9b-bbeb-8342ae95726f

import Definitions.hex_a7.hex_e7.Def_Formalism_PolynomialDimension_MultinomialDepth_PairingAdjointLaplacianHolds
import Definitions.hex_56.hex_78.Def_Formalism_PolynomialDimension_MultinomialDepth_HarmonicDecompositionHolds
import Definitions.hex_d5.hex_17.Def_Formalism_PolynomialDimension_MultinomialDepth_DiagLaplacianDivPowMemSqrtFockLattice
import Definitions.hex_36.hex_75.Def_Formalism_PolynomialDimension_MultinomialDepth_SqrtFockGaussLatticeComparisonHolds
import Definitions.hex_cb.hex_06.Def_Formalism_PolynomialDimension_FinalHar
import Theorems.hex_2c.hex_ad.Thm_Formalism_CountingSumsFrames_Har4_gaussLemmaPairing_holds
import Theorems.hex_27.hex_3a.Thm_Formalism_CountingSumsFrames_gaussLemmaPairing_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Top
namespace Formalism.CountingSumsFrames.Top
theorem _root_.solution : Formalism.CountingSumsFrames.GaussLemmaH := Formalism.CountingSumsFrames.gaussLemmaPairing_holds
end Formalism.CountingSumsFrames.Top
