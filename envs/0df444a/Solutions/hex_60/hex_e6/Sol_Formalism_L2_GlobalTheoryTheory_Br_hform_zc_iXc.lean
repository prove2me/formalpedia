-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.hform_zc_iXc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:39:45.564356+00:00
-- url     : https://prove2.me/submissions/5743cdd4-2a80-453f-bd5c-5ce86ca0880e

import Definitions.hex_5d.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_RestrictionSymmetric
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_8d.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_HformSmulRightB
import Theorems.hex_3b.hex_62.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_crdM
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_Br_iXc_eq
import Theorems.hex_eb.hex_67.Thm_Formalism_L2_GlobalTheoryTheory_Br_zc_eq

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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (x : Fin (D.R.N D.R.m - 1) → D.host.E) :
    hform (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) (zc D) (iXc D x) = 0 := by
  letI := D.host.cmStar
  rw [iXc_eq, zc_eq, hform_crdM, ← (D.sp.X D.R.m).herm.eq (D.sp.iX' _) D.sp.z, D.sp.z_orth, map_zero]
end Formalism.L2.GlobalTheoryTheory.Br
