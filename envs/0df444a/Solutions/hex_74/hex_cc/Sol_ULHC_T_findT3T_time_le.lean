-- Prove2me | solution 1 for ULHC.T.findT3T_time_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:40:17.887366+00:00
-- url     : https://prove2.me/submissions/9dbb5bfa-1048-4c53-bf44-4d35968856d0

import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
import Definitions.hex_90.hex_19.Def_ULHC_Timed_MinPath
import Definitions.hex_17.hex_8a.Def_ULHC_Timed_TwoFactor
import Definitions.hex_95.hex_40.Def_ULHC_CostAlg
import Definitions.hex_fe.hex_26.Def_ULHC_Timed_Alg
import Theorems.hex_36.hex_47.Thm_ULHC_T_cellListT_ret
import Theorems.hex_98.hex_c5.Thm_ULHC_T_t3BT_ret
import Theorems.hex_d8.hex_13.Thm_ULHC_T_findT3T_ret
import Theorems.hex_fe.hex_1f.Thm_ULHC_T_decodeT_ret
import Theorems.hex_e4.hex_ee.Thm_ULHC_T_findPathT_ret
import Theorems.hex_a6.hex_7b.Thm_ULHC_T_flipColT_ret
import Theorems.hex_cd.hex_46.Thm_ULHC_T_roundT_ret
import Theorems.hex_a3.hex_ce.Thm_ULHC_T_runT_ret
import Theorems.hex_b3.hex_ce.Thm_ULHC_T_ulhcT_ret
import Theorems.hex_dd.hex_c2.Thm_ULHC_T_cellListT_time_le
import Theorems.hex_a4.hex_52.Thm_ULHC_T_t3BT_time_le
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_32.hex_4e.Thm_ULHC_T_allStripsT_ret
import Theorems.hex_b2.hex_5a.Thm_ULHC_T_aminT_ret
import Theorems.hex_ea.hex_86.Thm_ULHC_T_augLoopT_ret
import Theorems.hex_9e.hex_d4.Thm_ULHC_T_augStepT_ret
import Theorems.hex_f8.hex_08.Thm_ULHC_T_bwdT_ret
import Theorems.hex_bf.hex_36.Thm_ULHC_T_candNT_ret
import Theorems.hex_02.hex_b5.Thm_ULHC_T_candT_ret
import Theorems.hex_f6.hex_7c.Thm_ULHC_T_cclsT_ret
import Theorems.hex_e3.hex_5c.Thm_ULHC_T_chainOKBT_ret
import Theorems.hex_75.hex_8a.Thm_ULHC_T_cncompT_ret
import Theorems.hex_ad.hex_49.Thm_ULHC_T_connBT_ret
import Theorems.hex_a4.hex_6a.Thm_ULHC_T_cr2BT_ret
import Theorems.hex_21.hex_46.Thm_ULHC_T_creachT_ret
import Theorems.hex_3d.hex_a5.Thm_ULHC_T_degT_ret
import Theorems.hex_5e.hex_0a.Thm_ULHC_T_endOffBT_ret
import Theorems.hex_f3.hex_8a.Thm_ULHC_T_flipT_ret
import Theorems.hex_68.hex_83.Thm_ULHC_T_fnbrT_ret
import Theorems.hex_41.hex_f7.Thm_ULHC_T_fwdT_ret
import Theorems.hex_24.hex_af.Thm_ULHC_T_gedgeT_ret
import Theorems.hex_a0.hex_1f.Thm_ULHC_T_gsrcT_ret
import Theorems.hex_ee.hex_58.Thm_ULHC_T_isCellT_ret
import Theorems.hex_33.hex_19.Thm_ULHC_T_latOKT_ret
import Theorems.hex_4f.hex_4f.Thm_ULHC_T_layerAccT_ret
import Theorems.hex_82.hex_b4.Thm_ULHC_T_layerT_ret
import Theorems.hex_3e.hex_b4.Thm_ULHC_T_lookT_ret
import Theorems.hex_06.hex_a3.Thm_ULHC_T_lsum_le
import Theorems.hex_3d.hex_ee.Thm_ULHC_T_lsum_mono
import Theorems.hex_3c.hex_44.Thm_ULHC_T_midBT_ret
import Theorems.hex_eb.hex_e9.Thm_ULHC_T_minPathLT_ret
import Theorems.hex_8a.hex_4f.Thm_ULHC_T_minPathT_ret
import Theorems.hex_09.hex_3a.Thm_ULHC_T_nbrT_ret
import Theorems.hex_16.hex_59.Thm_ULHC_T_nextT_ret
import Theorems.hex_36.hex_14.Thm_ULHC_T_notEndBT_ret
import Theorems.hex_26.hex_9c.Thm_ULHC_T_pickSrcT_ret
import Theorems.hex_87.hex_f0.Thm_ULHC_T_predT_ret
import Theorems.hex_6e.hex_14.Thm_ULHC_T_ret_bind
import Theorems.hex_0e.hex_27.Thm_ULHC_T_ret_pure
import Theorems.hex_02.hex_a9.Thm_ULHC_T_ret_tick
import Theorems.hex_da.hex_3e.Thm_ULHC_T_sideOffBT_ret
import Theorems.hex_09.hex_28.Thm_ULHC_T_stepT_ret
import Theorems.hex_62.hex_64.Thm_ULHC_T_stripLenT_ret
import Theorems.hex_15.hex_d7.Thm_ULHC_T_stripScanT_ret
import Theorems.hex_e5.hex_b4.Thm_ULHC_T_time_bind
import Theorems.hex_b9.hex_2c.Thm_ULHC_T_time_pure
import Theorems.hex_6c.hex_8d.Thm_ULHC_T_time_tick
import Theorems.hex_42.hex_67.Thm_ULHC_T_twoFactorT_ret
import Theorems.hex_3a.hex_4b.Thm_ULHC_T_validBT_ret
import Theorems.hex_d6.hex_8c.Thm_ULHC_T_walkT_ret
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v
attribute [local simp] ULHC.T.allStripsT_ret
attribute [local simp] ULHC.T.aminT_ret
attribute [local simp] ULHC.T.augLoopT_ret
attribute [local simp] ULHC.T.augStepT_ret
attribute [local simp] ULHC.T.bwdT_ret
attribute [local simp] ULHC.T.candNT_ret
attribute [local simp] ULHC.T.candT_ret
attribute [local simp] ULHC.T.cclsT_ret
attribute [local simp] ULHC.T.chainOKBT_ret
attribute [local simp] ULHC.T.cncompT_ret
attribute [local simp] ULHC.T.connBT_ret
attribute [local simp] ULHC.T.cr2BT_ret
attribute [local simp] ULHC.T.creachT_ret
attribute [local simp] ULHC.T.degT_ret
attribute [local simp] ULHC.T.endOffBT_ret
attribute [local simp] ULHC.T.flipT_ret
attribute [local simp] ULHC.T.fnbrT_ret
attribute [local simp] ULHC.T.fwdT_ret
attribute [local simp] ULHC.T.gedgeT_ret
attribute [local simp] ULHC.T.gsrcT_ret
attribute [local simp] ULHC.T.isCellT_ret
attribute [local simp] ULHC.T.latOKT_ret
attribute [local simp] ULHC.T.layerAccT_ret
attribute [local simp] ULHC.T.layerT_ret
attribute [local simp] ULHC.T.lookT_ret
attribute [local simp] ULHC.T.midBT_ret
attribute [local simp] ULHC.T.minPathLT_ret
attribute [local simp] ULHC.T.minPathT_ret
attribute [local simp] ULHC.T.nbrT_ret
attribute [local simp] ULHC.T.nextT_ret
attribute [local simp] ULHC.T.notEndBT_ret
attribute [local simp] ULHC.T.pickSrcT_ret
attribute [local simp] ULHC.T.predT_ret
attribute [local simp] ULHC.T.ret_bind
attribute [local simp] ULHC.T.ret_pure
attribute [local simp] ULHC.T.ret_tick
attribute [local simp] ULHC.T.sideOffBT_ret
attribute [local simp] ULHC.T.stepT_ret
attribute [local simp] ULHC.T.stripLenT_ret
attribute [local simp] ULHC.T.stripScanT_ret
attribute [local simp] ULHC.T.time_bind
attribute [local simp] ULHC.T.time_pure
attribute [local simp] ULHC.T.time_tick
attribute [local simp] ULHC.T.twoFactorT_ret
attribute [local simp] ULHC.T.validBT_ret
attribute [local simp] ULHC.T.walkT_ret


attribute [local simp] ULHC.T.cellListT_ret
attribute [local simp] ULHC.T.t3BT_ret
attribute [local simp] ULHC.T.findT3T_ret
attribute [local simp] ULHC.T.decodeT_ret
attribute [local simp] ULHC.T.findPathT_ret
attribute [local simp] ULHC.T.flipColT_ret
attribute [local simp] ULHC.T.roundT_ret
attribute [local simp] ULHC.T.runT_ret
attribute [local simp] ULHC.T.ulhcT_ret

set_option autoImplicit true
open ULHC ULHC.T
open Finset
namespace ULHC.T
theorem _root_.solution (V : Finset Pt) (G : Finset Edge) : (findT3T V G).time ≤ findT3Cost V G := by
  have h1 := cellListT_time_le V
  have h2 : (lflatMapT (fun d => lmapT (fun tf => (pure (d, tf) : TimeM (Pt × Side))) sidesL)
      (cellList V)).time ≤ 9 * (cellList V).length := by
    have := lsum_le (cellList V) (fun d => (lmapT (fun tf => (pure (d, tf) : TimeM (Pt × Side))) sidesL).time +
      (lmapT (fun tf => (pure (d, tf) : TimeM (Pt × Side))) sidesL).ret.length + 1) 9
      (fun d _ => by simp [lmapT, sidesL])
    simp only [lflatMapT]; omega
  have hps : (lflatMapT (fun d => lmapT (fun tf => (pure (d, tf) : TimeM (Pt × Side))) sidesL)
      (cellList V)).ret = (cellList V).flatMap fun d => sidesL.map fun tf => (d, tf) := by
    simp [lflatMapT, lmapT]
  have h3 : (lfindT (fun p => t3BT V G p.1 p.2)
      ((cellList V).flatMap fun d => sidesL.map fun tf => (d, tf))).time ≤
      (((cellList V).flatMap fun d => sidesL.map fun tf => (d, tf)).map
        fun p => t3BCost V G p.1 p.2 + 1).sum := by
    simp only [lfindT]
    exact lsum_mono _ _ _ (fun p _ => by have := t3BT_time_le V G p.1 p.2; omega)
  simp only [findT3T, time_bind, cellListT_ret, findT3Cost]
  rw [hps]
  omega
end ULHC.T
