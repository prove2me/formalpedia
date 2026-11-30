-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.dLL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:54:38.090515+00:00
-- url     : https://prove2.me/submissions/8ef038a3-b844-420b-a994-abd70a4bc71e

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData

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
theorem _root_.solution (j : Fin J) : (toData Dt).dLL j = Dt.dLL (zE J j) := by
  unfold TwistData.dLL TwistData.LLj PlaneGramData.SignedChainData.dLL
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single (zE J j)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [if_pos]
    show (zE J).symm (zE J j) = j
    exact RingEquiv.symm_apply_apply _ _
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg]
    intro h
    apply hk
    have h' : (zE J).symm k = j := h
    rw [← h', RingEquiv.apply_symm_apply]
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.MainNotions.PlaneGram.Br
