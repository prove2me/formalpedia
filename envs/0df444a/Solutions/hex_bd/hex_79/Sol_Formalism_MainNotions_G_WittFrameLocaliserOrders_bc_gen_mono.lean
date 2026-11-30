-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gen_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:58.425278+00:00
-- url     : https://prove2.me/submissions/b06f7dde-90eb-4eed-90e4-b167c69117dc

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
variable {w Fr Q g}
variable (Fr)
variable {Fr}
variable (w Fr Q g)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (Dl : ℕ → MvPolynomial (TV n' k) (KK O)) (i : ℕ × (ℕ → ℕ)) :
    bc_gen w Fr Q g Dl i 1 ⊆ bc_gen w Fr Q g Dl i 0 := by
  rintro _ ⟨x, s, e, A0, ν, y, H, h1, h2, h3, h4, h5, h6⟩
  exact ⟨x, s, e, A0, ν, y, H, h1, h2, h3, h4, Nat.zero_le _, h6⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
