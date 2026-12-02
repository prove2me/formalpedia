-- Prove2me | solution 1 for AesGcmPlain.E192.tail_start_pg
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:54:15.653619+00:00
-- url     : https://prove2.me/submissions/cd682cb9-9f02-4ee0-a5c0-b0e7a166468c

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_16.hex_24.Def_PlnG000
import Theorems.hex_57.hex_b3.Thm_AesGcmAllFw_Reach_done_pg
import Theorems.hex_8d.hex_cf.Thm_AesGcmAllFw_add_add_ofNat_pg
import Theorems.hex_52.hex_e2.Thm_AesGcmAllFw_canRead_slice_pg
import Theorems.hex_f5.hex_fa.Thm_AesGcmPlain_E192_br_8ac_pg
import Theorems.hex_ac.hex_4b.Thm_AesGcmPlain_E192_br_8cc_pg
import Theorems.hex_cc.hex_88.Thm_AesGcmPlain_E192_br_8dc_pg
import Theorems.hex_8a.hex_94.Thm_AesGcmPlain_E192_br_8e4_pg
import Theorems.hex_72.hex_d5.Thm_AesGcmPlain_E192_or_self128_pg
import Theorems.hex_5a.hex_61.Thm_AesGcmPlain_E192_spAligned_of_sp_pg
import Theorems.hex_b2.hex_79.Thm_AesGcmPlain_E192_t0_v5_pg
import Theorems.hex_69.hex_ee.Thm_AesGcmPlain_E192_tail_x5_pg
import Theorems.hex_bd.hex_34.Thm_AesGcmPlain_E192_tc_start_pg
import Theorems.hex_88.hex_e9.Thm_AesGcmPlain_E192T0Seg_out_flags_pg
import Theorems.hex_09.hex_41.Thm_AesGcmPlain_E192T0Seg_out_mem_pg
import Theorems.hex_ab.hex_cc.Thm_AesGcmPlain_E192T0Seg_out_v8_pg
import Theorems.hex_a6.hex_b6.Thm_AesGcmPlain_E192T0Seg_out_x0_pg
import Theorems.hex_57.hex_fc.Thm_AesGcmPlain_E192T0Seg_out_x2_pg
import Theorems.hex_4a.hex_26.Thm_AesGcmPlain_E192T0Seg_out_x5_pg
import Theorems.hex_38.hex_aa.Thm_AesGcmPlain_E192T0Seg_v_keep_pg
import Theorems.hex_76.hex_44.Thm_AesGcmPlain_E192T0Seg_x_keep_pg
import Theorems.hex_da.hex_a4.Thm_AesGcmPlain_E192T1Seg_out_flags_pg
import Theorems.hex_b5.hex_f3.Thm_AesGcmPlain_E192T1Seg_out_mem_pg
import Theorems.hex_6f.hex_b7.Thm_AesGcmPlain_E192T1Seg_out_v10_pg
import Theorems.hex_5b.hex_74.Thm_AesGcmPlain_E192T1Seg_out_v11_pg
import Theorems.hex_39.hex_43.Thm_AesGcmPlain_E192T1Seg_out_v1_pg
import Theorems.hex_bb.hex_dd.Thm_AesGcmPlain_E192T1Seg_out_v2_pg
import Theorems.hex_f9.hex_a2.Thm_AesGcmPlain_E192T1Seg_out_v3_pg
import Theorems.hex_f3.hex_90.Thm_AesGcmPlain_E192T1Seg_out_v5_pg
import Theorems.hex_e0.hex_fb.Thm_AesGcmPlain_E192T1Seg_out_v8_pg
import Theorems.hex_ce.hex_33.Thm_AesGcmPlain_E192T1Seg_out_v9_pg
import Theorems.hex_b0.hex_23.Thm_AesGcmPlain_E192T1Seg_out_x0_pg
import Theorems.hex_bf.hex_63.Thm_AesGcmPlain_E192T1Seg_out_x12_pg
import Theorems.hex_c2.hex_45.Thm_AesGcmPlain_E192T1Seg_out_x2_pg
import Theorems.hex_12.hex_de.Thm_AesGcmPlain_E192T1Seg_out_x5_pg
import Theorems.hex_ee.hex_08.Thm_AesGcmPlain_E192T1Seg_v_keep_pg
import Theorems.hex_7f.hex_65.Thm_AesGcmPlain_E192T1Seg_x_keep_pg
import Theorems.hex_90.hex_ea.Thm_AesGcmPlain_E192T2Seg_out_flags_pg
import Theorems.hex_da.hex_87.Thm_AesGcmPlain_E192T2Seg_out_mem_pg
import Theorems.hex_6b.hex_4f.Thm_AesGcmPlain_E192T2Seg_out_v10_pg
import Theorems.hex_3a.hex_84.Thm_AesGcmPlain_E192T2Seg_out_v11_pg
import Theorems.hex_e9.hex_4f.Thm_AesGcmPlain_E192T2Seg_out_v3_pg
import Theorems.hex_17.hex_24.Thm_AesGcmPlain_E192T2Seg_out_v5_pg
import Theorems.hex_8c.hex_eb.Thm_AesGcmPlain_E192T2Seg_out_v8_pg
import Theorems.hex_ca.hex_f6.Thm_AesGcmPlain_E192T2Seg_out_v9_pg
import Theorems.hex_bc.hex_ea.Thm_AesGcmPlain_E192T2Seg_out_x0_pg
import Theorems.hex_fc.hex_47.Thm_AesGcmPlain_E192T2Seg_out_x12_pg
import Theorems.hex_54.hex_c0.Thm_AesGcmPlain_E192T2Seg_out_x2_pg
import Theorems.hex_15.hex_f9.Thm_AesGcmPlain_E192T2Seg_v_keep_pg
import Theorems.hex_a8.hex_13.Thm_AesGcmPlain_E192T2Seg_x_keep_pg
import Theorems.hex_b1.hex_5b.Thm_AesGcmPlain_E192T3Seg_out_mem_pg
import Theorems.hex_b5.hex_6a.Thm_AesGcmPlain_E192T3Seg_out_v10_pg
import Theorems.hex_8b.hex_f0.Thm_AesGcmPlain_E192T3Seg_out_v11_pg
import Theorems.hex_61.hex_f8.Thm_AesGcmPlain_E192T3Seg_out_v5_pg
import Theorems.hex_97.hex_2b.Thm_AesGcmPlain_E192T3Seg_out_v8_pg
import Theorems.hex_e4.hex_4c.Thm_AesGcmPlain_E192T3Seg_out_v9_pg
import Theorems.hex_88.hex_1f.Thm_AesGcmPlain_E192T3Seg_out_x0_pg
import Theorems.hex_61.hex_e5.Thm_AesGcmPlain_E192T3Seg_out_x12_pg
import Theorems.hex_43.hex_a9.Thm_AesGcmPlain_E192T3Seg_out_x2_pg
import Theorems.hex_ac.hex_ce.Thm_AesGcmPlain_E192T3Seg_v_keep_pg
import Theorems.hex_3c.hex_50.Thm_AesGcmPlain_E192T3Seg_x_keep_pg
import Theorems.hex_59.hex_a6.Thm_AesGcmPlain_cnt_pred_pg
import Theorems.hex_ca.hex_2d.Thm_AesGcmPlain_ext8_self_pg
import Theorems.hex_19.hex_9c.Thm_AesGcmPlain_reachE192T0_pg
import Theorems.hex_24.hex_4a.Thm_AesGcmPlain_reachE192T1_pg
import Theorems.hex_8c.hex_26.Thm_AesGcmPlain_reachE192T2_pg
import Theorems.hex_f4.hex_da.Thm_AesGcmPlain_reachE192T3_pg

section
-- module Solutions.AesGcmDebianAllPlainF.E192.TailRun
/-! # The segments of the enc-128 tail -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

/-- **The tail's entry**, `TailIn k` to `TC k (N - k)`. -/
theorem tail_start_pg_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (E : REnv g m0 R) {s : State} {k : Nat} (I : TailIn pl ex g m0 k s)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (TC pl ex g m0 k (g.N - k)) := by
  have hb := L.bound
  have kN := I.kN
  have Nk := I.Nk
  have hx5 := tail_x5_pg E I (by omega)
  have e12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 4) := I.x12
  refine reachE192T0_pg hP s _ I.run I.code I.pc I.al ?_ fun hrun0 hpc0 hCL0 hsp0 _ => ?_
  · rw [baseVal.eq_1]; intro a len hl; rw [I.x0, add_add_ofNat_pg]
    exact (I.mem.mono _ _).1 (canRead_slice_pg L.inR _ _ (by rw [L.xLen]; omega))
  generalize ht0 : runI iE192T0 s = t0 at hrun0 hpc0 hCL0 hsp0
  have f0 : t0.pstate = (AddWithCarry64 (s.regs.regs 4#5 - s.regs.regs 0#5)
      (~~~((0x030#12).zeroExtend 64)) true).2 := by rw [← ht0]; exact E192T0Seg.out_flags_pg s
  have t5 : t0.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
    rw [← ht0, E192T0Seg.out_x5_pg, hx5]
  have tx0 : t0.regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := by rw [← ht0]; exact E192T0Seg.out_x0_pg s
  have tx2 : t0.regs.regs 2#5 = s.regs.regs 2#5 := by rw [← ht0]; exact E192T0Seg.out_x2_pg s
  have txk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5] → t0.regs.regs q = s.regs.regs q := fun q hq => by
    rw [← ht0]; exact E192T0Seg.x_keep_pg s q hq
  have tvk : ∀ q : BitVec 5, q ∉ [4#5, 5#5, 8#5] → t0.vregs.regs q = s.vregs.regs q :=
    fun q hq => by rw [← ht0]; exact E192T0Seg.v_keep_pg s q hq
  have tv5 : t0.vregs.regs 5#5 = s.mem.read128 (s.regs.regs 0#5) ^^^ kx s ^^^ s.vregs.regs 0#5 := by
    rw [← ht0]; exact t0_v5_pg s
  have tv8 : t0.vregs.regs 8#5 = swap64 (s.vregs.regs 11#5) := by
    rw [← ht0, E192T0Seg.out_v8_pg, ext8_self_pg]
  have tm : t0.mem = s.mem := by rw [← ht0]; exact E192T0Seg.out_mem_pg s
  have tal : t0.spAligned = true := by rw [spAligned_of_sp_pg hsp0]; exact I.al
  have hH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t0.vregs.regs q = s.vregs.regs q :=
    fun q h1 h2 => tvk q (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp at h1)
  refine br_8ac_pg hP t0 _ hrun0 hCL0 hpc0 _ _ f0 ?_
  obtain h4 | h3 | h2 | h1 : g.N - k = 4 ∨ g.N - k = 3 ∨ g.N - k = 2 ∨ g.N - k = 1 := by omega
  · -- four blocks: `C3`
    rw [hx5, h4, if_pos (by decide)]
    refine Reach.done_pg (tc_start_pg L E I h4 rfl hrun0 hCL0 tal hsp0 tx0 tx2 (by rw [txk 12#5 (by decide),
      e12, show k + 4 = g.N by omega]) (fun q hq => txk q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))) tv5
      (fun i h1 h2 => by
        obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals exact tvk _ (by decide)) tv8 hH (fun h => absurd rfl h) tm)
  all_goals rw [hx5, if_neg (by subst_vars; simp only [*]; decide)]
  all_goals refine reachE192T1_pg hP _ _ hrun0 hCL0 rfl tal fun hrun1 hpc1 hCL1 hsp1 _ => ?_
  all_goals generalize ht1 : runI iE192T1 { t0 with pc := pl.base + BitVec.ofNat 64 22848 } = t1
    at hrun1 hpc1 hCL1 hsp1
  all_goals
    have f1 : t1.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k)))
        (~~~((0x020#12).zeroExtend 64)) true).2 := by
      rw [← ht1, E192T1Seg.out_flags_pg]; simp only [t5]
    have ux0 : t1.regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := by
      rw [← ht1, E192T1Seg.out_x0_pg]; exact tx0
    have ux2 : t1.regs.regs 2#5 = s.regs.regs 2#5 := by rw [← ht1, E192T1Seg.out_x2_pg]; exact tx2
    have ux12 : t1.regs.regs 12#5 = cnt (hi g.c0) (k + 3) := by
      rw [← ht1, E192T1Seg.out_x12_pg]; simp only [txk 12#5 (by decide), e12, cnt_pred_pg]
    have uxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t1.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht1, E192T1Seg.x_keep_pg _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact txk q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))
    have uv5 : t1.vregs.regs 5#5 = t0.vregs.regs 5#5 := by rw [← ht1, E192T1Seg.out_v5_pg]
    have uv8 : t1.vregs.regs 8#5 = t0.vregs.regs 8#5 := by rw [← ht1, E192T1Seg.out_v8_pg]
    have uv1 : t1.vregs.regs 1#5 = s.vregs.regs 1#5 := by
      rw [← ht1, E192T1Seg.out_v1_pg]; exact tvk _ (by decide)
    have uv2 : t1.vregs.regs 2#5 = s.vregs.regs 1#5 := by
      rw [← ht1, E192T1Seg.out_v2_pg, or_self128_pg]; exact tvk _ (by decide)
    have uv3 : t1.vregs.regs 3#5 = s.vregs.regs 2#5 := by
      rw [← ht1, E192T1Seg.out_v3_pg, or_self128_pg]; exact tvk _ (by decide)
    have uacc : t1.vregs.regs 9#5 = 0 ∧ t1.vregs.regs 10#5 = 0 ∧ t1.vregs.regs 11#5 = 0 := by
      rw [← ht1, E192T1Seg.out_v9_pg, E192T1Seg.out_v10_pg, E192T1Seg.out_v11_pg]; exact ⟨rfl, rfl, rfl⟩
    have uH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t1.vregs.regs q = s.vregs.regs q := by
      intro q h1 h2
      rw [← ht1, E192T1Seg.v_keep_pg _ q (fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp at h1 h2)]
      exact hH q h1 h2
    have um : t1.mem = s.mem := by rw [← ht1, E192T1Seg.out_mem_pg]; exact tm
    have ual : t1.spAligned = true := by rw [spAligned_of_sp_pg hsp1]; exact tal
    refine br_8cc_pg hP t1 _ hrun1 hCL1 hpc1 _ _ f1 ?_
  · -- three blocks: `C2`
    rw [h3, if_pos (by decide)]
    refine Reach.done_pg (tc_start_pg L E I h3 rfl hrun1 hCL1 ual (hsp1.trans hsp0) ux0 ux2
      (by rw [ux12, show k + 3 = g.N by omega]) uxk (uv5.trans tv5) (fun i h1 h2 => by
        obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · exact uv2
        · exact uv3) (uv8.trans tv8) uH (fun _ => uacc) um)
  all_goals rw [if_neg (by subst_vars; simp only [*]; decide)]
  all_goals refine reachE192T2_pg hP _ _ hrun1 hCL1 rfl ual fun hrun2 hpc2 hCL2 hsp2 _ => ?_
  all_goals generalize ht2 : runI iE192T2 { t1 with pc := pl.base + BitVec.ofNat 64 22880 } = t2
    at hrun2 hpc2 hCL2 hsp2
  all_goals
    have t15 : t1.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
      rw [← ht1, E192T1Seg.out_x5_pg]; exact t5
    have f2 : t2.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k)))
        (~~~((0x010#12).zeroExtend 64)) true).2 := by
      rw [← ht2, E192T2Seg.out_flags_pg]; simp only [t15]
    have wx0 : t2.regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := by
      rw [← ht2, E192T2Seg.out_x0_pg]; exact ux0
    have wx2 : t2.regs.regs 2#5 = s.regs.regs 2#5 := by rw [← ht2, E192T2Seg.out_x2_pg]; exact ux2
    have wx12 : t2.regs.regs 12#5 = cnt (hi g.c0) (k + 2) := by
      rw [← ht2, E192T2Seg.out_x12_pg]; simp only [ux12, cnt_pred_pg]
    have wxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t2.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht2, E192T2Seg.x_keep_pg _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact uxk q hq
    have wv5 : t2.vregs.regs 5#5 = t0.vregs.regs 5#5 := by rw [← ht2, E192T2Seg.out_v5_pg]; exact uv5
    have wv8 : t2.vregs.regs 8#5 = t0.vregs.regs 8#5 := by rw [← ht2, E192T2Seg.out_v8_pg]; exact uv8
    have wv3 : t2.vregs.regs 3#5 = s.vregs.regs 1#5 := by
      rw [← ht2, E192T2Seg.out_v3_pg, or_self128_pg]; exact uv1
    have wacc : t2.vregs.regs 9#5 = 0 ∧ t2.vregs.regs 10#5 = 0 ∧ t2.vregs.regs 11#5 = 0 := by
      rw [← ht2, E192T2Seg.out_v9_pg, E192T2Seg.out_v10_pg, E192T2Seg.out_v11_pg]; exact uacc
    have wH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t2.vregs.regs q = s.vregs.regs q := by
      intro q h1 h2
      rw [← ht2, E192T2Seg.v_keep_pg _ q (fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm; simp at h1)]
      exact uH q h1 h2
    have wm : t2.mem = s.mem := by rw [← ht2, E192T2Seg.out_mem_pg]; exact um
    have wal : t2.spAligned = true := by rw [spAligned_of_sp_pg hsp2]; exact ual
    refine br_8dc_pg hP t2 _ hrun2 hCL2 hpc2 _ _ f2 ?_
  · -- two blocks: `C1`
    rw [h2, if_pos (by decide)]
    refine Reach.done_pg (tc_start_pg L E I h2 rfl hrun2 hCL2 wal ((hsp2.trans hsp1).trans hsp0) wx0 wx2
      (by rw [wx12, show k + 2 = g.N by omega]) wxk (wv5.trans tv5) (fun i h1 h2 => by
        obtain rfl : i = 1 := by omega
        exact wv3) (wv8.trans tv8) wH (fun _ => wacc) wm)
  · -- one block: `T3`, then `F1`
    rw [h1, if_neg (by decide)]
    refine reachE192T3_pg hP _ _ hrun2 hCL2 rfl wal fun hrun3 hpc3 hCL3 hsp3 _ => ?_
    generalize ht3 : runI iE192T3 { t2 with pc := pl.base + BitVec.ofNat 64 22896 } = t3
      at hrun3 hpc3 hCL3 hsp3
    refine br_8e4_pg hP t3 _ hrun3 hCL3 hpc3 ?_
    have hx : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t3.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht3, E192T3Seg.x_keep_pg _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact wxk q hq
    refine Reach.done_pg (tc_start_pg L E I h1 rfl hrun3 hCL3
      (by show t3.spAligned = true; rw [spAligned_of_sp_pg hsp3]; exact wal)
      (((hsp3.trans hsp2).trans hsp1).trans hsp0)
      (by show t3.regs.regs 0#5 = _; rw [← ht3, E192T3Seg.out_x0_pg]; exact wx0)
      (by show t3.regs.regs 2#5 = _; rw [← ht3, E192T3Seg.out_x2_pg]; exact wx2)
      (by show t3.regs.regs 12#5 = _
          rw [← ht3, E192T3Seg.out_x12_pg]; simp only [wx12, cnt_pred_pg, show k + 1 = g.N by omega])
      hx (by show t3.vregs.regs 5#5 = _; rw [← ht3, E192T3Seg.out_v5_pg]; exact wv5.trans tv5)
      (fun i h1 h2 => absurd h2 (by omega))
      (by show t3.vregs.regs 8#5 = _; rw [← ht3, E192T3Seg.out_v8_pg]; exact wv8.trans tv8)
      (fun q h1 h2 => by
        show t3.vregs.regs q = _
        rw [← ht3, E192T3Seg.v_keep_pg _ q (by simp)]; exact wH q h1 h2)
      (fun _ => by
        show t3.vregs.regs 9#5 = 0 ∧ t3.vregs.regs 10#5 = 0 ∧ t3.vregs.regs 11#5 = 0
        rw [← ht3, E192T3Seg.out_v9_pg, E192T3Seg.out_v10_pg, E192T3Seg.out_v11_pg]; exact wacc)
      (by show t3.mem = _; rw [← ht3, E192T3Seg.out_mem_pg]; exact wm))

end

end AesGcmPlain.E192
end

theorem solution : type_of% @AesGcmPlain.E192.tail_start_pg_oai := @AesGcmPlain.E192.tail_start_pg_oai
