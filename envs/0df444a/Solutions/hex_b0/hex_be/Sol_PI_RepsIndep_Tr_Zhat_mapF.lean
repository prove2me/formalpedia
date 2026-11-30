-- Prove2me | solution 1 for PI.RepsIndep.Tr.Zhat_mapF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:25.065937+00:00
-- url     : https://prove2.me/submissions/42f26ba1-c1ac-4a59-9fc9-8d6e49309fd3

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
theorem _root_.solution {T T' : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : FlagG S r T)
    (F' : FlagG S r T') : Zhat (mapF γ hγ F) (mapF γ hγ F') = Zhat F F' := by
  ext a b
  show brS S ((mapF γ hγ F').fvec b) ((mapF γ hγ F).fvec a) = brS S (F'.fvec b) (F.fvec a)
  rw [fvec_mapF, fvec_mapF]
  exact iso_ap hγ _ _
end PI.RepsIndep.Tr
