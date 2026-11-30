-- Prove2me | solution 1 for Formalism.L2.Forms.FormsTied.dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:57:24.249415+00:00
-- url     : https://prove2.me/submissions/bbc8f273-155c-4c27-8fb5-d82298b2bd03

import Definitions.hex_d1.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_LastCoordinateUniformizerVectorSpansOrthogonalLi
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Theorems.hex_47.hex_dc.Thm_Formalism_L2_Forms_DnNatTie_dnTie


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
    DnTie (T.lv i hi) (T.cls i hi) (T.val i hi) := (T.dnN i hi).dnTie
end FormsTied
end Formalism.L2.Forms
