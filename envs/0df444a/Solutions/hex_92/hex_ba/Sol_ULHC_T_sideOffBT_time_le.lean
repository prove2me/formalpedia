-- Prove2me | solution 1 for ULHC.T.sideOffBT_time_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:27:59.264011+00:00
-- url     : https://prove2.me/submissions/958591ab-e5fb-4b82-9f2d-b89d279f6e30

import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
import Theorems.hex_33.hex_19.Thm_ULHC_T_latOKT_ret
import Theorems.hex_15.hex_d7.Thm_ULHC_T_stripScanT_ret
import Theorems.hex_62.hex_64.Thm_ULHC_T_stripLenT_ret
import Theorems.hex_32.hex_4e.Thm_ULHC_T_allStripsT_ret
import Theorems.hex_f3.hex_8a.Thm_ULHC_T_flipT_ret
import Theorems.hex_3a.hex_4b.Thm_ULHC_T_validBT_ret
import Theorems.hex_da.hex_3e.Thm_ULHC_T_sideOffBT_ret
import Theorems.hex_3c.hex_44.Thm_ULHC_T_midBT_ret
import Theorems.hex_5e.hex_0a.Thm_ULHC_T_endOffBT_ret
import Theorems.hex_36.hex_14.Thm_ULHC_T_notEndBT_ret
import Theorems.hex_a4.hex_6a.Thm_ULHC_T_cr2BT_ret
import Theorems.hex_e3.hex_5c.Thm_ULHC_T_chainOKBT_ret
import Theorems.hex_a0.hex_1f.Thm_ULHC_T_gsrcT_ret
import Theorems.hex_24.hex_af.Thm_ULHC_T_gedgeT_ret
import Theorems.hex_02.hex_b5.Thm_ULHC_T_candT_ret
import Theorems.hex_bf.hex_36.Thm_ULHC_T_candNT_ret
import Theorems.hex_c6.hex_3a.Thm_ULHC_T_memNot_time_le
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_e9.hex_d1.Thm_ULHC_T_allT_time_le
import Theorems.hex_31.hex_70.Thm_ULHC_T_card_cellE_le
import Theorems.hex_f6.hex_7c.Thm_ULHC_T_cclsT_ret
import Theorems.hex_75.hex_8a.Thm_ULHC_T_cncompT_ret
import Theorems.hex_ad.hex_49.Thm_ULHC_T_connBT_ret
import Theorems.hex_21.hex_46.Thm_ULHC_T_creachT_ret
import Theorems.hex_3d.hex_a5.Thm_ULHC_T_degT_ret
import Theorems.hex_68.hex_83.Thm_ULHC_T_fnbrT_ret
import Theorems.hex_ee.hex_58.Thm_ULHC_T_isCellT_ret
import Theorems.hex_2e.hex_2e.Thm_ULHC_T_lallT_time_le
import Theorems.hex_6e.hex_14.Thm_ULHC_T_ret_bind
import Theorems.hex_0e.hex_27.Thm_ULHC_T_ret_pure
import Theorems.hex_02.hex_a9.Thm_ULHC_T_ret_tick
import Theorems.hex_e5.hex_b4.Thm_ULHC_T_time_bind
import Theorems.hex_b9.hex_2c.Thm_ULHC_T_time_pure
import Theorems.hex_6c.hex_8d.Thm_ULHC_T_time_tick
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v
attribute [local simp] ULHC.T.cclsT_ret
attribute [local simp] ULHC.T.cncompT_ret
attribute [local simp] ULHC.T.connBT_ret
attribute [local simp] ULHC.T.creachT_ret
attribute [local simp] ULHC.T.degT_ret
attribute [local simp] ULHC.T.fnbrT_ret
attribute [local simp] ULHC.T.isCellT_ret
attribute [local simp] ULHC.T.ret_bind
attribute [local simp] ULHC.T.ret_pure
attribute [local simp] ULHC.T.ret_tick
attribute [local simp] ULHC.T.time_bind
attribute [local simp] ULHC.T.time_pure
attribute [local simp] ULHC.T.time_tick


attribute [local simp] ULHC.T.latOKT_ret
attribute [local simp] ULHC.T.stripScanT_ret
attribute [local simp] ULHC.T.stripLenT_ret
attribute [local simp] ULHC.T.allStripsT_ret
attribute [local simp] ULHC.T.flipT_ret
attribute [local simp] ULHC.T.validBT_ret
attribute [local simp] ULHC.T.sideOffBT_ret
attribute [local simp] ULHC.T.midBT_ret
attribute [local simp] ULHC.T.endOffBT_ret
attribute [local simp] ULHC.T.notEndBT_ret
attribute [local simp] ULHC.T.cr2BT_ret
attribute [local simp] ULHC.T.chainOKBT_ret
attribute [local simp] ULHC.T.gsrcT_ret
attribute [local simp] ULHC.T.gedgeT_ret
attribute [local simp] ULHC.T.candT_ret
attribute [local simp] ULHC.T.candNT_ret

set_option autoImplicit true
open ULHC ULHC.T
open Finset
namespace ULHC.T
theorem _root_.solution (b c : StripSpec) : (sideOffBT b c).time ≤ sideOffBCost b c := by
  have hall : ∀ i j, (allT (fun e => do
      let m ← memT e (cellE (cellJ b.c b.s i))
      pure (!m)) (cellE (cellJ c.c c.s j))).time ≤ 8 := by
    intro i j
    have := allT_time_le (fun e => do
      let m ← memT e (cellE (cellJ b.c b.s i))
      pure (!m)) (cellE (cellJ c.c c.s j)) 1 (fun e _ => memNot_time_le e _)
    have := card_cellE_le (cellJ c.c c.s j)
    nlinarith
  have hrow : ∀ j, (lallT (fun i => allT (fun e => do
      let m ← memT e (cellE (cellJ b.c b.s i))
      pure (!m)) (cellE (cellJ c.c c.s j))) (List.range (b.n - 1))).time ≤ (b.n - 1) * 9 := by
    intro j
    have := lallT_time_le _ (List.range (b.n - 1)) 8 (fun i _ => hall i j)
    simpa using this
  have hout := lallT_time_le (fun j => lallT (fun i => allT (fun e => do
      let m ← memT e (cellE (cellJ b.c b.s i))
      pure (!m)) (cellE (cellJ c.c c.s j))) (List.range (b.n - 1))) (List.range c.n)
    ((b.n - 1) * 9) (fun j _ => hrow j)
  simp only [List.length_range] at hout
  simp only [sideOffBT, time_bind, rangeT, sideOffBCost]
  have h9 : (b.n - 1) * 9 + 1 + 1 ≤ 20 * b.n + 2 := by omega
  have hm : c.n * ((b.n - 1) * 9 + 1) + c.n ≤ c.n * (20 * b.n + 2) := by
    have := Nat.mul_le_mul_left c.n h9
    rw [Nat.mul_add c.n _ 1, Nat.mul_one] at this
    exact this
  omega
end ULHC.T
