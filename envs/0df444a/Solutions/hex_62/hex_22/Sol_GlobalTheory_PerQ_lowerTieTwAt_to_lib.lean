-- Prove2me | solution 1 for GlobalTheory.PerQ.lowerTieTwAt_to_lib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:00:30.949943+00:00
-- url     : https://prove2.me/submissions/88aa6ad1-6949-4aef-a22c-3f6fb1470def

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Definitions.hex_a7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LowerTwistedCompatibleOfEvaluationBranching
import Theorems.hex_bb.hex_4a.Thm_Formalism_MainNotions_G_Joints_KP_br


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
open GlobalTheory GlobalTheory.PerQ
namespace GlobalTheory.PerQ
theorem _root_.solution : ∀ (D : D7) (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup),
    GlobalTheory.PerQ.LowerTieTwAt D T u μ → Formalism.MainNotions.DIV.HookProducts.AdmPtTw.LowerTieTwAt D T u μ := by
  rintro D T u μ ⟨a, b, P, hP⟩
  exact ⟨a, b, ⟨P.br, P.coM, P.coP, P.Pt_eq, P.lat_co, P.pt_co⟩, hP⟩
end GlobalTheory.PerQ
