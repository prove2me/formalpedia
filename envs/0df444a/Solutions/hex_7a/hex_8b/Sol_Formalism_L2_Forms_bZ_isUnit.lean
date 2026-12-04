-- Prove2me | solution 1 for Formalism.L2.Forms.bZ_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:04:19.939728+00:00
-- url     : https://prove2.me/submissions/6835cbe8-4a90-403d-b5ba-33c8c6d3e5f1

import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Theorems.hex_34.hex_80.Thm_Formalism_L2_Forms_isUnit_det_cols
import Theorems.hex_8a.hex_75.Thm_Formalism_L2_Forms_iXm_mulVec_injective
import Theorems.hex_be.hex_a9.Thm_Formalism_L2_Forms_vector_quotient_not_in_range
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Matrix
variable (D : D7)
variable {D}
namespace Formalism.L2.Forms
theorem _root_.solution {u : D.what₂.Word} (Tf : FormsTied D u) : IsUnit (bZ u Tf.til.z0).det :=
  isUnit_det_cols (Formalism.MainNotions.product_first_zeroth_parts.Nm_succ D.R) (iXm D) (fun i => Tf.til.z0 i / ((D.mem u).A.T : D.host.E))
    (iXm_mulVec_injective D) (vector_quotient_not_in_range Tf)
end Formalism.L2.Forms
