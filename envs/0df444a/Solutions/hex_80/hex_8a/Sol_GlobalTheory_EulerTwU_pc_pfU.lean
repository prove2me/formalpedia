-- Prove2me | solution 1 for GlobalTheory.EulerTwU.pc_pfU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:09:25.473005+00:00
-- url     : https://prove2.me/submissions/b570b8da-2ea2-487a-9d18-ac0f92bb8d8b

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Theorems.hex_bd.hex_53.Thm_GlobalTheory_EulerTwU_pc_prjG
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open GlobalTheory GlobalTheory.EulerTwU
open GlobalTheory.EulerTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTwU
theorem _root_.solution {u v : Pl E} (hv : v ∈ orb E u) (g : GL (Fin n) (Af E)) :
    GeneralLinearGroup.map (pLoc E v) ((pfU E n u g : Gam E n u) : GL (Fin n) (Af E)) =
      GeneralLinearGroup.map (pLoc E v) g := by
  change GeneralLinearGroup.map (pLoc E v) (prjG E n (orb E u) g) = _
  rw [pc_prjG, if_pos hv]
end GlobalTheory.EulerTwU
