-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WordNormLpLemmas.first_polynomial_corollary_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:46:50.917423+00:00
-- url     : https://prove2.me/submissions/f20c0d62-8378-40fd-857b-34cc4cbfa26e

import Definitions.hex_14.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialDegreeExpansion
import Definitions.hex_3d.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialTheoremCorollary
import Theorems.hex_5c.hex_83.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_first_polynomial_corollary_identity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WordNormLpLemmas
open Finset Polynomial Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.GramProductIdentities Formalism.FourierDecayAlt.P.DualKernelLemmas Formalism.FourierDecayAlt.P.RealWeightedForms
  Formalism.FourierDecayAlt.P.PolynomialDegreeExpansion
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.WordNormLpLemmas
theorem _root_.solution : SmallParameterBoundOfParts := fun _ _ => first_polynomial_corollary_identity
end Formalism.FourierDecayAlt.P.WordNormLpLemmas
