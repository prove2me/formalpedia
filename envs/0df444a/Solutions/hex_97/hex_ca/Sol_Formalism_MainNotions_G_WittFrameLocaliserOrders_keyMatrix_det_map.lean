-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.keyMatrix_det_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:46.439538+00:00
-- url     : https://prove2.me/submissions/8e4abf1d-d56a-4835-8cda-191404f4ea87

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_ff.hex_73.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_minor_matrix_ring_hom_map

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (r : ℕ) (ts : Fin r → R) (u : R)
    (T : Matrix (Fin r) (Fin r) R) (b : Fin r → R) :
    f (Formalism.CountingSumsFrames.borderedMatrix r ts u T b).det =
      (Formalism.CountingSumsFrames.borderedMatrix r (fun i => f (ts i)) (f u) (T.map f) (fun l => f (b l))).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, minor_matrix_ring_hom_map]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
