-- Prove2me | solution 1 for AesGcmPlain.D192.tail_start_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:03:00.011405+00:00
-- url     : https://prove2.me/submissions/cc277b19-b0fa-486c-942d-97d7970a05ab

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
import Definitions.hex_cb.hex_7b.Def_PlnD000
import Theorems.hex_f5.hex_18.Thm_AesGcmAllFw_Reach_done_pd
import Theorems.hex_f4.hex_4a.Thm_AesGcmAllFw_add_add_ofNat_pd
import Theorems.hex_1d.hex_e8.Thm_AesGcmAllFw_canRead_slice_pd
import Theorems.hex_58.hex_79.Thm_AesGcmPlain_D192_br_89c_pd
import Theorems.hex_43.hex_2d.Thm_AesGcmPlain_D192_br_8bc_pd
import Theorems.hex_17.hex_78.Thm_AesGcmPlain_D192_br_8cc_pd
import Theorems.hex_2f.hex_4f.Thm_AesGcmPlain_D192_br_8d4_pd
import Theorems.hex_2b.hex_79.Thm_AesGcmPlain_D192_lane0_x_pd
import Theorems.hex_14.hex_96.Thm_AesGcmPlain_D192_lane1_x_pd
import Theorems.hex_40.hex_1d.Thm_AesGcmPlain_D192_or_self128_pd
import Theorems.hex_ea.hex_e7.Thm_AesGcmPlain_D192_tail_x5_pd
import Theorems.hex_44.hex_9a.Thm_AesGcmPlain_D192_tc_start_pd
import Theorems.hex_b3.hex_8e.Thm_AesGcmPlain_D192T0Seg_out_flags_pd
import Theorems.hex_cb.hex_fb.Thm_AesGcmPlain_D192T0Seg_out_mem_pd
import Theorems.hex_b3.hex_e4.Thm_AesGcmPlain_D192T0Seg_out_v5_pd
import Theorems.hex_21.hex_68.Thm_AesGcmPlain_D192T0Seg_out_v8_pd
import Theorems.hex_05.hex_fb.Thm_AesGcmPlain_D192T0Seg_out_x0_pd
import Theorems.hex_ae.hex_ae.Thm_AesGcmPlain_D192T0Seg_out_x2_pd
import Theorems.hex_b9.hex_a7.Thm_AesGcmPlain_D192T0Seg_out_x5_pd
import Theorems.hex_98.hex_4d.Thm_AesGcmPlain_D192T0Seg_out_x6_pd
import Theorems.hex_b1.hex_54.Thm_AesGcmPlain_D192T0Seg_out_x7_pd
import Theorems.hex_bf.hex_0e.Thm_AesGcmPlain_D192T0Seg_v_keep_pd
import Theorems.hex_38.hex_05.Thm_AesGcmPlain_D192T0Seg_x_keep_pd
import Theorems.hex_c6.hex_22.Thm_AesGcmPlain_D192T1Seg_out_flags_pd
import Theorems.hex_78.hex_15.Thm_AesGcmPlain_D192T1Seg_out_mem_pd
import Theorems.hex_41.hex_fc.Thm_AesGcmPlain_D192T1Seg_out_v10_pd
import Theorems.hex_73.hex_34.Thm_AesGcmPlain_D192T1Seg_out_v11_pd
import Theorems.hex_81.hex_3c.Thm_AesGcmPlain_D192T1Seg_out_v1_pd
import Theorems.hex_d8.hex_96.Thm_AesGcmPlain_D192T1Seg_out_v2_pd
import Theorems.hex_c7.hex_39.Thm_AesGcmPlain_D192T1Seg_out_v3_pd
import Theorems.hex_b2.hex_52.Thm_AesGcmPlain_D192T1Seg_out_v5_pd
import Theorems.hex_34.hex_b8.Thm_AesGcmPlain_D192T1Seg_out_v8_pd
import Theorems.hex_7f.hex_cf.Thm_AesGcmPlain_D192T1Seg_out_v9_pd
import Theorems.hex_28.hex_2b.Thm_AesGcmPlain_D192T1Seg_out_x0_pd
import Theorems.hex_a6.hex_2e.Thm_AesGcmPlain_D192T1Seg_out_x12_pd
import Theorems.hex_cf.hex_8c.Thm_AesGcmPlain_D192T1Seg_out_x2_pd
import Theorems.hex_ed.hex_14.Thm_AesGcmPlain_D192T1Seg_out_x5_pd
import Theorems.hex_f9.hex_18.Thm_AesGcmPlain_D192T1Seg_out_x6_pd
import Theorems.hex_6e.hex_62.Thm_AesGcmPlain_D192T1Seg_out_x7_pd
import Theorems.hex_89.hex_55.Thm_AesGcmPlain_D192T1Seg_v_keep_pd
import Theorems.hex_9e.hex_7f.Thm_AesGcmPlain_D192T1Seg_x_keep_pd
import Theorems.hex_18.hex_8b.Thm_AesGcmPlain_D192T2Seg_out_flags_pd
import Theorems.hex_2b.hex_f1.Thm_AesGcmPlain_D192T2Seg_out_mem_pd
import Theorems.hex_b1.hex_f0.Thm_AesGcmPlain_D192T2Seg_out_v10_pd
import Theorems.hex_a8.hex_82.Thm_AesGcmPlain_D192T2Seg_out_v11_pd
import Theorems.hex_0b.hex_a4.Thm_AesGcmPlain_D192T2Seg_out_v3_pd
import Theorems.hex_89.hex_9a.Thm_AesGcmPlain_D192T2Seg_out_v5_pd
import Theorems.hex_41.hex_c5.Thm_AesGcmPlain_D192T2Seg_out_v8_pd
import Theorems.hex_16.hex_75.Thm_AesGcmPlain_D192T2Seg_out_v9_pd
import Theorems.hex_ff.hex_1f.Thm_AesGcmPlain_D192T2Seg_out_x0_pd
import Theorems.hex_c8.hex_77.Thm_AesGcmPlain_D192T2Seg_out_x12_pd
import Theorems.hex_54.hex_1a.Thm_AesGcmPlain_D192T2Seg_out_x2_pd
import Theorems.hex_9f.hex_0f.Thm_AesGcmPlain_D192T2Seg_out_x6_pd
import Theorems.hex_4b.hex_4a.Thm_AesGcmPlain_D192T2Seg_out_x7_pd
import Theorems.hex_72.hex_2d.Thm_AesGcmPlain_D192T2Seg_v_keep_pd
import Theorems.hex_14.hex_5d.Thm_AesGcmPlain_D192T2Seg_x_keep_pd
import Theorems.hex_9a.hex_6b.Thm_AesGcmPlain_D192T3Seg_out_mem_pd
import Theorems.hex_56.hex_ec.Thm_AesGcmPlain_D192T3Seg_out_v10_pd
import Theorems.hex_50.hex_7d.Thm_AesGcmPlain_D192T3Seg_out_v11_pd
import Theorems.hex_32.hex_4b.Thm_AesGcmPlain_D192T3Seg_out_v5_pd
import Theorems.hex_65.hex_88.Thm_AesGcmPlain_D192T3Seg_out_v8_pd
import Theorems.hex_3d.hex_47.Thm_AesGcmPlain_D192T3Seg_out_v9_pd
import Theorems.hex_3c.hex_12.Thm_AesGcmPlain_D192T3Seg_out_x0_pd
import Theorems.hex_96.hex_b3.Thm_AesGcmPlain_D192T3Seg_out_x12_pd
import Theorems.hex_86.hex_95.Thm_AesGcmPlain_D192T3Seg_out_x2_pd
import Theorems.hex_89.hex_29.Thm_AesGcmPlain_D192T3Seg_out_x6_pd
import Theorems.hex_52.hex_46.Thm_AesGcmPlain_D192T3Seg_out_x7_pd
import Theorems.hex_c7.hex_04.Thm_AesGcmPlain_D192T3Seg_v_keep_pd
import Theorems.hex_39.hex_33.Thm_AesGcmPlain_D192T3Seg_x_keep_pd
import Theorems.hex_f2.hex_95.Thm_AesGcmPlain_cnt_pred_pd
import Theorems.hex_c0.hex_cb.Thm_AesGcmPlain_ext8_self_pd
import Theorems.hex_ef.hex_12.Thm_AesGcmPlain_reachD192T0_pd
import Theorems.hex_54.hex_24.Thm_AesGcmPlain_reachD192T1_pd
import Theorems.hex_aa.hex_ab.Thm_AesGcmPlain_reachD192T2_pd
import Theorems.hex_fb.hex_bc.Thm_AesGcmPlain_reachD192T3_pd

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Loop
/-! # The main loop of the dec-192 kernel (`+0x2c4 … +0x57c`, back branch `b.lt` at `+0x57c`)

`At pl ex g m0 off k s`: at text offset `off` (24120 = `+0x2c4`, or 24884 = `+0x580` after the loop), with `k`
input blocks loaded, `k - 2` output blocks written, the ciphertext blocks `k-4 … k-1` held for
hashing (`v4`, `v5` byte-reversed, `v6`, `v7` raw), blocks `k-2`, `k-1` decrypted up to the last
round key (`v2`, `v3`), the counter blocks of `k`, `k+1` in `v0`, `v1` and of `k+2`, `k+3` in
`x9`/`x12`, and `v11` the GHASH of the first `k - 4` blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem spAligned_of_sp' {s t : State} (h : t.sp = s.sp) : t.spAligned = s.spAligned := by
  unfold State.spAligned; rw [h]

end

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.TailRun
/-! # The tail of the dec-192 kernel (`+0x7b4 … +0x9ac`): from `TailIn k` to the epilogue

`T0` loads ciphertext block `k` and decrypts it into `x7:x6`; the `T` cascade (`b.gt` after
`cmp x5, #48/#32/#16`, `x5 = 16 (N - k)`) enters `C3`, `C2`, `C1` or `F1` with `N - k` blocks to go
(`TC k (N - k)`); each `C` stores the pending plaintext, hashes the ciphertext block in `v5` and
loads and decrypts the next; `F1`, `shl`, `F2` hash the last block, store its plaintext, the
counter word and `Xi`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **The tail's entry**, `TailIn k` to `TC k (N - k)`. -/
theorem tail_start_pd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h10 : g.nr = 12) (E : REnvD g) {s : State} {k : Nat} (I : TailIn pl ex g m0 k s)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (TC pl ex g m0 k (g.N - k)) := by
  have hb := L.bound
  have kN := I.kN
  have Nk := I.Nk
  have hx5 := tail_x5_pd E I (by omega)
  have e12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 4) := I.x12
  refine reachD192T0_pd hP s _ I.run I.code I.pc I.al ?_ fun hrun0 hpc0 hCL0 hsp0 _ => ?_
  · simp only [baseVal]; intro a len hl; rw [I.x0, add_add_ofNat_pd]
    exact (I.mem.mono _ _).1 (canRead_slice_pd L.inR _ _ (by rw [L.xLen]; omega))
  have f0 : (runI iD192T0 s).pstate = (AddWithCarry64 (s.regs.regs 4#5 - s.regs.regs 0#5)
      (~~~((0x030#12).zeroExtend 64)) true).2 := D192T0Seg.out_flags_pd s
  have t5 : (runI iD192T0 s).regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
    rw [D192T0Seg.out_x5_pd, hx5]
  have tx0 : (runI iD192T0 s).regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := D192T0Seg.out_x0_pd s
  have tx2 : (runI iD192T0 s).regs.regs 2#5 = s.regs.regs 2#5 := D192T0Seg.out_x2_pd s
  have tx6 : (runI iD192T0 s).regs.regs 6#5 =
      lo (s.mem.read128 (s.regs.regs 0#5) ^^^ s.vregs.regs 0#5) ^^^ s.regs.regs 13#5 := by
    rw [D192T0Seg.out_x6_pd, lane0_x_pd]
  have tx7 : (runI iD192T0 s).regs.regs 7#5 =
      hi (s.mem.read128 (s.regs.regs 0#5) ^^^ s.vregs.regs 0#5) ^^^ s.regs.regs 14#5 := by
    rw [D192T0Seg.out_x7_pd, lane1_x_pd]
  have txk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5] → (runI iD192T0 s).regs.regs q = s.regs.regs q :=
    D192T0Seg.x_keep_pd s
  have tvk : ∀ q : BitVec 5, q ∉ [0#5, 5#5, 8#5] → (runI iD192T0 s).vregs.regs q = s.vregs.regs q :=
    D192T0Seg.v_keep_pd s
  have tv5 : (runI iD192T0 s).vregs.regs 5#5 = s.mem.read128 (s.regs.regs 0#5) := D192T0Seg.out_v5_pd s
  have tv8 : (runI iD192T0 s).vregs.regs 8#5 = swap64 (s.vregs.regs 11#5) := by
    rw [D192T0Seg.out_v8_pd, ext8_self_pd]
  have tm : (runI iD192T0 s).mem = s.mem := D192T0Seg.out_mem_pd s
  generalize ht0 : runI iD192T0 s = t0 at hrun0 hpc0 hCL0 hsp0 f0 t5 tx0 tx2 tx6 tx7 txk tvk tv5 tv8 tm
  have tal : t0.spAligned = true := by rw [spAligned_of_sp' hsp0]; exact I.al
  have hH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t0.vregs.regs q = s.vregs.regs q :=
    fun q h1 h2 => tvk q (fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp at h1)
  refine br_89c_pd hP t0 _ hrun0 hCL0 hpc0 _ _ f0 ?_
  obtain h4 | h3 | h2 | h1 : g.N - k = 4 ∨ g.N - k = 3 ∨ g.N - k = 2 ∨ g.N - k = 1 := by omega
  · -- four blocks: `C3`
    rw [hx5, h4, if_pos (by decide)]
    refine Reach.done_pd (tc_start_pd L h10 I h4 rfl hrun0 hCL0 tal hsp0 tx0 tx2
      (by rw [txk 12#5 (by decide), e12, show k + 4 = g.N by omega]) (fun q hq => txk q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))) tv5 tx6 tx7
      (fun i h1 h2 => by
        obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals exact tvk _ (by decide)) tv8 hH (fun h => absurd rfl h) tm)
  all_goals rw [hx5, if_neg (by subst_vars; simp only [*]; decide)]
  all_goals refine reachD192T1_pd hP _ _ hrun0 hCL0 rfl tal fun hrun1 hpc1 hCL1 hsp1 _ => ?_
  all_goals generalize ht1 : runI iD192T1 { t0 with pc := pl.base + BitVec.ofNat 64 25552 } = t1 at hrun1 hpc1 hCL1 hsp1
  all_goals
    have f1 : t1.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k)))
        (~~~((0x020#12).zeroExtend 64)) true).2 := by
      rw [← ht1, D192T1Seg.out_flags_pd]; simp only [t5]
    have ux0 : t1.regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := by
      rw [← ht1, D192T1Seg.out_x0_pd]; exact tx0
    have ux2 : t1.regs.regs 2#5 = s.regs.regs 2#5 := by rw [← ht1, D192T1Seg.out_x2_pd]; exact tx2
    have ux6 : t1.regs.regs 6#5 = t0.regs.regs 6#5 := by rw [← ht1, D192T1Seg.out_x6_pd]
    have ux7 : t1.regs.regs 7#5 = t0.regs.regs 7#5 := by rw [← ht1, D192T1Seg.out_x7_pd]
    have ux12 : t1.regs.regs 12#5 = cnt (hi g.c0) (k + 3) := by
      rw [← ht1, D192T1Seg.out_x12_pd]; simp only [txk 12#5 (by decide), e12, cnt_pred_pd]
    have uxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t1.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht1, D192T1Seg.x_keep_pd _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact txk q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))
    have uv5 : t1.vregs.regs 5#5 = t0.vregs.regs 5#5 := by rw [← ht1, D192T1Seg.out_v5_pd]
    have uv8 : t1.vregs.regs 8#5 = t0.vregs.regs 8#5 := by rw [← ht1, D192T1Seg.out_v8_pd]
    have uv1 : t1.vregs.regs 1#5 = s.vregs.regs 1#5 := by
      rw [← ht1, D192T1Seg.out_v1_pd]; exact tvk _ (by decide)
    have uv2 : t1.vregs.regs 2#5 = s.vregs.regs 1#5 := by
      rw [← ht1, D192T1Seg.out_v2_pd, or_self128_pd]; exact tvk _ (by decide)
    have uv3 : t1.vregs.regs 3#5 = s.vregs.regs 2#5 := by
      rw [← ht1, D192T1Seg.out_v3_pd, or_self128_pd]; exact tvk _ (by decide)
    have uacc : t1.vregs.regs 9#5 = 0 ∧ t1.vregs.regs 10#5 = 0 ∧ t1.vregs.regs 11#5 = 0 := by
      rw [← ht1, D192T1Seg.out_v9_pd, D192T1Seg.out_v10_pd, D192T1Seg.out_v11_pd]; exact ⟨rfl, rfl, rfl⟩
    have uH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t1.vregs.regs q = s.vregs.regs q := by
      intro q h1 h2
      rw [← ht1, D192T1Seg.v_keep_pd _ q (fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp at h1 h2)]
      exact hH q h1 h2
    have um : t1.mem = s.mem := by rw [← ht1, D192T1Seg.out_mem_pd]; exact tm
    have ual : t1.spAligned = true := by rw [spAligned_of_sp' hsp1]; exact tal
    refine br_8bc_pd hP t1 _ hrun1 hCL1 hpc1 _ _ f1 ?_
  · -- three blocks: `C2`
    rw [h3, if_pos (by decide)]
    refine Reach.done_pd (tc_start_pd L h10 I h3 rfl hrun1 hCL1 ual (hsp1.trans hsp0) ux0 ux2
      (by rw [ux12, show k + 3 = g.N by omega]) uxk (uv5.trans tv5) (ux6.trans tx6)
      (ux7.trans tx7) (fun i h1 h2 => by
        obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · exact uv2
        · exact uv3) (uv8.trans tv8) uH (fun _ => uacc) um)
  all_goals rw [if_neg (by subst_vars; simp only [*]; decide)]
  all_goals refine reachD192T2_pd hP _ _ hrun1 hCL1 rfl ual fun hrun2 hpc2 hCL2 hsp2 _ => ?_
  all_goals generalize ht2 : runI iD192T2 { t1 with pc := pl.base + BitVec.ofNat 64 25584 } = t2 at hrun2 hpc2 hCL2 hsp2
  all_goals
    have t15 : t1.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
      rw [← ht1, D192T1Seg.out_x5_pd]; exact t5
    have f2 : t2.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k)))
        (~~~((0x010#12).zeroExtend 64)) true).2 := by
      rw [← ht2, D192T2Seg.out_flags_pd]; simp only [t15]
    have wx0 : t2.regs.regs 0#5 = s.regs.regs 0#5 + 16#64 := by
      rw [← ht2, D192T2Seg.out_x0_pd]; exact ux0
    have wx2 : t2.regs.regs 2#5 = s.regs.regs 2#5 := by rw [← ht2, D192T2Seg.out_x2_pd]; exact ux2
    have wx6 : t2.regs.regs 6#5 = t0.regs.regs 6#5 := by rw [← ht2, D192T2Seg.out_x6_pd]; exact ux6
    have wx7 : t2.regs.regs 7#5 = t0.regs.regs 7#5 := by rw [← ht2, D192T2Seg.out_x7_pd]; exact ux7
    have wx12 : t2.regs.regs 12#5 = cnt (hi g.c0) (k + 2) := by
      rw [← ht2, D192T2Seg.out_x12_pd]; simp only [ux12, cnt_pred_pd]
    have wxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t2.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht2, D192T2Seg.x_keep_pd _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact uxk q hq
    have wv5 : t2.vregs.regs 5#5 = t0.vregs.regs 5#5 := by rw [← ht2, D192T2Seg.out_v5_pd]; exact uv5
    have wv8 : t2.vregs.regs 8#5 = t0.vregs.regs 8#5 := by rw [← ht2, D192T2Seg.out_v8_pd]; exact uv8
    have wv3 : t2.vregs.regs 3#5 = s.vregs.regs 1#5 := by
      rw [← ht2, D192T2Seg.out_v3_pd, or_self128_pd]; exact uv1
    have wacc : t2.vregs.regs 9#5 = 0 ∧ t2.vregs.regs 10#5 = 0 ∧ t2.vregs.regs 11#5 = 0 := by
      rw [← ht2, D192T2Seg.out_v9_pd, D192T2Seg.out_v10_pd, D192T2Seg.out_v11_pd]; exact uacc
    have wH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → t2.vregs.regs q = s.vregs.regs q := by
      intro q h1 h2
      rw [← ht2, D192T2Seg.v_keep_pd _ q (fun hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm; simp at h1)]
      exact uH q h1 h2
    have wm : t2.mem = s.mem := by rw [← ht2, D192T2Seg.out_mem_pd]; exact um
    have wal : t2.spAligned = true := by rw [spAligned_of_sp' hsp2]; exact ual
    refine br_8cc_pd hP t2 _ hrun2 hCL2 hpc2 _ _ f2 ?_
  · -- two blocks: `C1`
    rw [h2, if_pos (by decide)]
    refine Reach.done_pd (tc_start_pd L h10 I h2 rfl hrun2 hCL2 wal ((hsp2.trans hsp1).trans hsp0) wx0
      wx2 (by rw [wx12, show k + 2 = g.N by omega]) wxk (wv5.trans tv5) (wx6.trans tx6)
      (wx7.trans tx7) (fun i h1 h2 => by
        obtain rfl : i = 1 := by omega
        exact wv3) (wv8.trans tv8) wH (fun _ => wacc) wm)
  · -- one block: `T3`, then `F1`
    rw [h1, if_neg (by decide)]
    refine reachD192T3_pd hP _ _ hrun2 hCL2 rfl wal fun hrun3 hpc3 hCL3 hsp3 _ => ?_
    generalize ht3 : runI iD192T3 { t2 with pc := pl.base + BitVec.ofNat 64 25600 } = t3 at hrun3 hpc3 hCL3 hsp3
    refine br_8d4_pd hP t3 _ hrun3 hCL3 hpc3 ?_
    have hx : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → t3.regs.regs q = s.regs.regs q := by
      intro q hq
      rw [← ht3, D192T3Seg.x_keep_pd _ q (fun hm => hq (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto))]
      exact wxk q hq
    refine Reach.done_pd (tc_start_pd L h10 I h1 rfl hrun3 hCL3
      (by show t3.spAligned = true; rw [spAligned_of_sp' hsp3]; exact wal)
      (((hsp3.trans hsp2).trans hsp1).trans hsp0)
      (by show t3.regs.regs 0#5 = _; rw [← ht3, D192T3Seg.out_x0_pd]; exact wx0)
      (by show t3.regs.regs 2#5 = _; rw [← ht3, D192T3Seg.out_x2_pd]; exact wx2)
      (by show t3.regs.regs 12#5 = _
          rw [← ht3, D192T3Seg.out_x12_pd]; simp only [wx12, cnt_pred_pd, show k + 1 = g.N by omega])
      hx (by show t3.vregs.regs 5#5 = _; rw [← ht3, D192T3Seg.out_v5_pd]; exact wv5.trans tv5)
      (by show t3.regs.regs 6#5 = _; rw [← ht3, D192T3Seg.out_x6_pd]; exact wx6.trans tx6)
      (by show t3.regs.regs 7#5 = _; rw [← ht3, D192T3Seg.out_x7_pd]; exact wx7.trans tx7)
      (fun i h1 h2 => absurd h2 (by omega))
      (by show t3.vregs.regs 8#5 = _; rw [← ht3, D192T3Seg.out_v8_pd]; exact wv8.trans tv8)
      (fun q h1 h2 => by
        show t3.vregs.regs q = _
        rw [← ht3, D192T3Seg.v_keep_pd _ q (by simp)]; exact wH q h1 h2)
      (fun _ => by
        show t3.vregs.regs 9#5 = 0 ∧ t3.vregs.regs 10#5 = 0 ∧ t3.vregs.regs 11#5 = 0
        rw [← ht3, D192T3Seg.out_v9_pd, D192T3Seg.out_v10_pd, D192T3Seg.out_v11_pd]; exact wacc)
      (by show t3.mem = _; rw [← ht3, D192T3Seg.out_mem_pd]; exact wm))

end

/-! ## The last block -/

end AesGcmPlain.D192
end

theorem solution : type_of% @AesGcmPlain.D192.tail_start_pd_oai := @AesGcmPlain.D192.tail_start_pd_oai
