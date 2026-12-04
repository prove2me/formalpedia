-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.cutUpOfOTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:03:57.441623+00:00
-- url     : https://prove2.me/submissions/21e6ea81-72de-421a-aed8-40e78eb448be

import Definitions.hex_d6.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices
import Definitions.hex_5a.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VAddEqVw
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Theorems.hex_05.hex_f8.Thm_Formalism_L2_DIV_cut_tensorUp_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
namespace Formalism.L2.G.ServJoint
theorem _root_.solution : CutUpOfOTie := by
  intro D hO μ hU x hx hV
  obtain ⟨ι, hι, hιO⟩ := hO.int
  exact (cut_tensorUp_row (RowSide.sharp D) hO.ded ι hι hιO hO.aint μ (hO.form μ hU) x).2 ⟨hx, hV⟩
end Formalism.L2.G.ServJoint
