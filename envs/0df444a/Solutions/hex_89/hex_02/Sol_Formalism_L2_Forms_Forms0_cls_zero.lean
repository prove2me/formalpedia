-- Prove2me | solution 1 for Formalism.L2.Forms.Forms0.cls_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:24:57.326074+00:00
-- url     : https://prove2.me/submissions/e4ccb54c-5a3a-4d37-910a-0f35deb5268a

import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Forms.Forms0
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u)
namespace Formalism.L2.Forms.Forms0
theorem _root_.solution : T.cls 0 (Nat.zero_le _) rfl = T.cls0 := rfl
end Formalism.L2.Forms.Forms0
