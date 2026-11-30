-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.sigmaMatrix_inv_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:36:05.263206+00:00
-- url     : https://prove2.me/submissions/0c45a3d7-2c36-47f7-9fbe-cccfaada1b51

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_30.hex_8d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigMat_eq_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {f : ℕ} [Algebra (WF p f) O] {k : ℕ} {g : Matrix (Fin k) (Fin k) (WF p f)}
    (hg : IsGLW g) (s : ℤ) : (sigMat p f O g s)⁻¹ = sigMat p f O g⁻¹ s := by
  apply Matrix.inv_eq_left_inv
  rw [sigMat_eq_map, sigMat_eq_map, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hg,
    Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
