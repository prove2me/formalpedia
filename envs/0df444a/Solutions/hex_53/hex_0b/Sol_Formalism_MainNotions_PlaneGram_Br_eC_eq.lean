-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.eC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:14.398296+00:00
-- url     : https://prove2.me/submissions/a3a0909f-d9f8-41c9-9e08-04c66ea67286

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_44.hex_42.Thm_Formalism_MainNotions_PlaneGram_Br_totDeg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (C0 : ℝ) : (toData Dt).eC p C0 = Dt.eP := by
  unfold TwistData.eC PlaneGramData.SignedChainData.eP
  rw [totDeg_eq]
  rfl
end Formalism.MainNotions.PlaneGram.Br
