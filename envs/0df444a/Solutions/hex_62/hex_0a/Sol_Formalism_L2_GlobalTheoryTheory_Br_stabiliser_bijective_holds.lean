-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.stabiliser_bijective_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T04:58:31.758844+00:00
-- url     : https://prove2.me/submissions/1ecece63-724d-4c8d-ad65-86266669b69a

import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_ae.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfSelfDual
import Definitions.hex_4c.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SymmetricClausesOfFormsNorm
import Theorems.hex_8a.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_Br_fvStab_holds
import Theorems.hex_d6.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_Br_selfDualP_of_formsTiedSym
import Theorems.hex_c7.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_Br_stabiliser_bijective_self_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution : StabiliserMapBijective :=
  stabiliser_bijective_self_dual (fun _ _ _ _ Tf => selfDualP_of_formsTiedSym Tf) (fun _ _ _ _ Tf => fvStab_holds Tf)
end Formalism.L2.GlobalTheoryTheory.Br
