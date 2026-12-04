-- Prove2me | solution 1 for Formalism.L2.DIV.Cons.numRecTie_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:07:26.8691+00:00
-- url     : https://prove2.me/submissions/49758c0a-694b-413e-b02e-0212d9730c78

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_43.hex_96.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBNum
import Theorems.hex_a5.hex_2d.Thm_Formalism_L2_DIV_Cons_rdTie
import Theorems.hex_95.hex_5b.Thm_Formalism_L2_DIV_Cons_mainTie
import Theorems.hex_17.hex_47.Thm_Formalism_L2_DIV_numRecTie_ofRecord
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
namespace Formalism.L2.DIV.Cons
theorem _root_.solution (L : SizeData₂ D) (Del h0 : ℕ) (u : D.what₂.Word) :
    NumRecTie (ofRecord D L Del h0) L u ((D.mem u).A.T) L.Nc :=
  numRecTie_ofRecord L Del h0 u (rdTie L Del h0) (mainTie L Del h0 u)
end Formalism.L2.DIV.Cons
