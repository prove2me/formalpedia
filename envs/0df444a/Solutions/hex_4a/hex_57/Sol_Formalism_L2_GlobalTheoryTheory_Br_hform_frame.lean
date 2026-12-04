-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.hform_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:27:10.382489+00:00
-- url     : https://prove2.me/submissions/c8485f2a-d5d9-4fc7-81ab-82c64501a510

import Definitions.hex_5d.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_RestrictionSymmetric
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_8d.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_HformSmulRightB
import Theorems.hex_cc.hex_65.Thm_Formalism_BasicNotions_hT_expand
import Theorems.hex_96.hex_f2.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_hT_expand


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
theorem _root_.solution (S : @HSpace D.host.E _ _ D.host.cmStar) (v w : S.V) :
    hform (sigD D : D.host.E →+* D.host.E) S.gram (S.frame.equivFun v) (S.frame.equivFun w) = S.hT v w := by
  letI := D.host.cmStar
  rw [Formalism.L2.GlobalTheoryTheory.TraceIntegrality.hT_expand]
  unfold hform
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, mul_assoc]
  rfl
end Formalism.L2.GlobalTheoryTheory.Br
