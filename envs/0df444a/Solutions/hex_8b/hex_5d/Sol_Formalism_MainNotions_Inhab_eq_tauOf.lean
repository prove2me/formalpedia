-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.eq_tauOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:09:09.05832+00:00
-- url     : https://prove2.me/submissions/05011ccc-4b8c-4e76-9894-45f9cb273db3

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (τ : D.what₂.Tau) (z : Bool × G.HH D) (h : (D.eTau τ : D.R.GG) = G.plGG D z) :
    τ = tauOf D z := by
  unfold tauOf
  rw [Equiv.eq_symm_apply]
  exact Subtype.ext h
end Formalism.MainNotions.Inhab
