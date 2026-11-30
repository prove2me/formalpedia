-- Prove2me | solution 1 for Formalism.L2.Forms.FormsTied.up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:16:00.482928+00:00
-- url     : https://prove2.me/submissions/c7bb65a2-51e4-40b8-b370-5be6b50ce7f7

import Definitions.hex_d1.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_LastCoordinateUniformizerVectorSpansOrthogonalLi
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Theorems.hex_5a.hex_47.Thm_Formalism_L2_Forms_UpNatTie_upTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}
namespace Formalism.L2.Forms
namespace FormsTied
theorem _root_.solution {u : D.what₂.Word} (T : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) :
    UpTie (T.lv i hi) (T.cls i hi) (T.val i hi) := (T.upN i hi).upTie
end FormsTied
end Formalism.L2.Forms
