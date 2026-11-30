-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.hc_toData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:53:24.897+00:00
-- url     : https://prove2.me/submissions/bae90b6c-45aa-4746-bf8c-ab7683568fd0

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_e1.hex_c9.Thm_Formalism_MainNotions_PlaneGram_Br_Dm_eq
import Theorems.hex_3a.hex_98.Thm_Formalism_MainNotions_PlaneGram_Br_Dl_eq
import Theorems.hex_d2.hex_e0.Thm_Formalism_MainNotions_PlaneGram_Br_kapD_eq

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
theorem _root_.solution (h : 4 * (Dt.Dm + Dt.Dl + 3 * Dt.kp) < Dt.c) : (toData Dt).Hc p 1 := by
  unfold TwistData.Hc
  rw [Dm_eq, Dl_eq, kapD_eq]
  exact lt_of_lt_of_le h (Nat.le_ceil _)
end Formalism.MainNotions.PlaneGram.Br
