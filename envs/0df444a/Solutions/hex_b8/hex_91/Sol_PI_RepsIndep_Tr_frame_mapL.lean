-- Prove2me | solution 1 for PI.RepsIndep.Tr.frame_mapL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:43:28.280199+00:00
-- url     : https://prove2.me/submissions/4f4609be-1cb7-4191-8dcc-64cb9d0183e0

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Theorems.hex_fe.hex_18.Thm_PI_RepsIndep_Tr_fvec_mapF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ}
namespace PI.RepsIndep.Tr
theorem _root_.solution {T : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : LFlag S r T) (i : Fin (r + 1)) :
    frame (mapL γ hγ F) i = γ (frame F i) :=
  fvec_mapF hγ F.fl i
end PI.RepsIndep.Tr
