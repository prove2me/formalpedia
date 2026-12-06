-- Prove2me | solution 1 for GlobalTheory.EulerTw.GamInert.pLoc_prjG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:27:28.371619+00:00
-- url     : https://prove2.me/submissions/c3fad3a5-5006-42db-b5a7-dbe026a425df

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_3a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnitaryGroupIsoGl
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_EulerTw_GamInert_pLoc_idem
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.EulerTw
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw GlobalTheory.EulerTw.GamInert
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
namespace GlobalTheory.EulerTw.GamInert
theorem _root_.solution (T : Finset (Pl E)) (w : Pl E) (x : GL (Fin n) (FiniteAdeleRing (𝓞 E) E)) :
    GeneralLinearGroup.map (pLoc E w) (prjG E n T x) =
      if w ∈ T then GeneralLinearGroup.map (pLoc E w) x else 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change pLoc E w (idem E T * x i j + (1 - idem E T) * (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)) i j) = _
  rw [map_add, map_mul, map_mul, map_sub, map_one, pLoc_idem]
  split_ifs with hw
  · rw [one_mul, sub_self, zero_mul, add_zero]; rfl
  · rw [zero_mul, sub_zero, zero_add, one_mul, Units.val_one, Matrix.one_apply, Matrix.one_apply, apply_ite (pLoc E w),
      map_one, map_zero]
end GlobalTheory.EulerTw.GamInert
