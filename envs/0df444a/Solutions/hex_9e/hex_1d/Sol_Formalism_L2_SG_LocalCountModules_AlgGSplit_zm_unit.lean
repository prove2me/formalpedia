-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.AlgGSplit.zm_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:40.651331+00:00
-- url     : https://prove2.me/submissions/17849bc5-b38b-46f1-becd-3babc9fe9ac2

import Definitions.hex_22.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondIsoComponentLinearOf
import Definitions.hex_2a.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_AdeleInfiniteComponentApply
import Theorems.hex_cb.hex_fc.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_adeleInfiniteComponent_apply
import Theorems.hex_c4.hex_bd.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_adele_ext_components
import Theorems.hex_7f.hex_d0.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_zzMinus_firstProj
import Theorems.hex_22.hex_78.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_zzMinus_secondProj
import Theorems.hex_aa.hex_ec.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_det_map_unit
import Theorems.hex_09.hex_56.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_q_ne
import Theorems.hex_7d.hex_f1.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_isUnit_of_comp
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.AlgGSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
variable (hs : M.split = some g)
include hs
namespace Formalism.L2.SG.LocalCountModules.AlgGSplit
theorem _root_.solution {Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (hZh : IsUnit Zh.det) (T T' : F) :
    IsUnit (ZZm g Zh T T').det := by
  have hq := q_ne g
  apply Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.isUnit_of_comp g
  · rw [← adeleInfiniteComponent_apply, RingHom.map_det]
    change (((ZZm g Zh T T').map (p1 g))).det ≠ 0
    rw [zzMinus_firstProj hs, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hq)) (det_map_unit hs (p1 g) Zh hZh).ne_zero
  · rw [← adele_ext_components, RingHom.map_det]
    change (((ZZm g Zh T T').map (p2 g))).det ≠ 0
    rw [zzMinus_secondProj hs, Matrix.det_smul, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero hq))) (det_map_unit hs (p2 g) Zh hZh).ne_zero
end Formalism.L2.SG.LocalCountModules.AlgGSplit
