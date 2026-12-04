-- Prove2me | solution 1 for Formalism.L2.Forms.pendClauses_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:05:00.852589+00:00
-- url     : https://prove2.me/submissions/413685fb-872a-4af7-b27c-b702f508a7b7

import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
import Theorems.hex_57.hex_14.Thm_Formalism_L2_Forms_exP_of
import Theorems.hex_bb.hex_03.Thm_Formalism_L2_Forms_coM_inj_of
import Theorems.hex_0b.hex_d9.Thm_Formalism_L2_Forms_coM_mem_of
import Theorems.hex_c9.hex_22.Thm_Formalism_L2_Forms_coP_inj_of_isUnit_det
import Theorems.hex_37.hex_09.Thm_Formalism_L2_Forms_coP_mem_of_isUnit_det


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix MvPolynomial
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.Forms
theorem _root_.solution (Tf : FormsTied D u)
    (B : D.what₂.places.Pl → (D.fm u).clsP → Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
    (hB : ∀ w c, IsUnit (B w c).det)
    (gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ) (h : RestrictionLatticeIntegralCoordinates Tf B gP) :
    PendClauses Tf B gP :=
  { coM_mem := coM_mem_of Tf B hB, coM_inj := coM_inj_of Tf B hB, coP_mem := coP_mem_of_isUnit_det Tf B hB,
    coP_inj := coP_inj_of_isUnit_det Tf B hB, exP := exP_of Tf B hB, lat_co := h.lat_co, pt_co := h.pt_co, ipV_co := h.ipV_co,
    re_petersson_self_eq_sum_coord := h.re_petersson_self_eq_sum_coord }
end Formalism.L2.Forms
