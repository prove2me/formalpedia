-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.rational_plane_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:29.008057+00:00
-- url     : https://prove2.me/submissions/02f2eee7-627c-4c52-ac3b-c02fa7fd6a77

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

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
variable {p f r k : ℕ} [Fact p.Prime]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (hrk : r ≤ k) (g : Matrix (Fin k) (Fin k) (WF p f)) :
    ratPlane p f r g = Submodule.span (GaloisField p f)
      (Set.range fun i : Fin r => fun c => WittVector.constantCoeff (g⁻¹ (Fin.castLE hrk i) c)) := by
  unfold ratPlane
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i.val, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castLE hrk i, i.2, rfl⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
