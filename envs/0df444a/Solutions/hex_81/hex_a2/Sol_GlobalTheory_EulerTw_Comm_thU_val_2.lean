-- Prove2me | solution 2 for GlobalTheory.EulerTw.Comm.thU_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:27:10.406802+00:00
-- url     : https://prove2.me/submissions/158740e7-1b5d-4bc7-bab7-8156b60e2ce5

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_fd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfCommuteSeparableCharpoly
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_47.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSrcMemOrb
import Theorems.hex_24.hex_cf.Thm_GlobalTheory_EulerTw_Comm_thF_prjG
import Theorems.hex_da.hex_80.Thm_GlobalTheory_EulerTw_Comm_prjG_prjG
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw GlobalTheory.EulerTw.Comm
open GlobalTheory.EulerTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTw.Comm
theorem _root_.solution (u : Pl E) (a : Gam E n u) : (thU E n u a).1 = thF E n a.1 := by
  obtain ⟨g, hg⟩ := a.2
  show prjG E n (orb E u) (thF E n a.1) = thF E n a.1
  rw [← hg, thF_prjG, prjG_prjG]
end GlobalTheory.EulerTw.Comm
