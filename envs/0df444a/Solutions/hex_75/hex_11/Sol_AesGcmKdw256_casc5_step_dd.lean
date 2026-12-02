-- Prove2me | solution 1 for AesGcmKdw256.casc5_step_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:37:22.94266+00:00
-- url     : https://prove2.me/submissions/ba3104f8-f667-42dc-82b6-cb0fd4d3f0ae

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000
import Theorems.hex_46.hex_4f.Thm_AesGcmAllFw_Reach_done_dd
import Theorems.hex_c2.hex_ca.Thm_AesGcmKdw256_Casc5Seg_agree_dd
import Theorems.hex_22.hex_37.Thm_AesGcmKdw256_Casc5Seg_out_flags_dd
import Theorems.hex_be.hex_fb.Thm_AesGcmKdw256_Casc5Seg_out_mem_dd
import Theorems.hex_5a.hex_43.Thm_AesGcmKdw256_Casc5Seg_out_v12_dd
import Theorems.hex_30.hex_eb.Thm_AesGcmKdw256_Casc5Seg_out_v16_dd
import Theorems.hex_28.hex_a6.Thm_AesGcmKdw256_Casc5Seg_out_v17_dd
import Theorems.hex_99.hex_38.Thm_AesGcmKdw256_Casc5Seg_out_v18_dd
import Theorems.hex_4e.hex_fe.Thm_AesGcmKdw256_Casc5Seg_out_v19_dd
import Theorems.hex_d8.hex_21.Thm_AesGcmKdw256_Casc5Seg_out_v1_dd
import Theorems.hex_08.hex_0b.Thm_AesGcmKdw256_Casc5Seg_out_v20_dd
import Theorems.hex_61.hex_41.Thm_AesGcmKdw256_Casc5Seg_out_v21_dd
import Theorems.hex_7a.hex_d0.Thm_AesGcmKdw256_Casc5Seg_out_v22_dd
import Theorems.hex_14.hex_4c.Thm_AesGcmKdw256_Casc5Seg_out_v23_dd
import Theorems.hex_7a.hex_d0.Thm_AesGcmKdw256_Casc5Seg_out_v24_dd
import Theorems.hex_bb.hex_9f.Thm_AesGcmKdw256_Casc5Seg_out_v25_dd
import Theorems.hex_14.hex_f6.Thm_AesGcmKdw256_Casc5Seg_out_v29_dd
import Theorems.hex_4a.hex_2f.Thm_AesGcmKdw256_Casc5Seg_out_v30_dd
import Theorems.hex_86.hex_e2.Thm_AesGcmKdw256_Casc5Seg_out_v31_dd
import Theorems.hex_9d.hex_87.Thm_AesGcmKdw256_Casc5Seg_out_v6_dd
import Theorems.hex_9f.hex_90.Thm_AesGcmKdw256_Casc5Seg_out_v7_dd
import Theorems.hex_07.hex_d0.Thm_AesGcmKdw256_Casc5Seg_out_v9_dd
import Theorems.hex_3c.hex_f9.Thm_AesGcmKdw256_br_fc8_dd
import Theorems.hex_ce.hex_f6.Thm_AesGcmKdw256_casc_cond_dd
import Theorems.hex_4b.hex_b5.Thm_AesGcmKdw256_casc_to_c_dd
import Theorems.hex_82.hex_ad.Thm_AesGcmKdw256_casc_to_s_dd
import Theorems.hex_3a.hex_e9.Thm_AesGcmKdw256_goCasc5_dd
import Theorems.hex_91.hex_aa.Thm_AesGcmKdw256_tab_read_dd

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunC5
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem casc5_step_dd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 5 s)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => SIn pl ex g m0 k 6 k t ∨ CIn pl ex g m0 k 6 t) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc5_dd hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc5 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc5Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc5Seg.agree_dd s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc5Seg.out_mem_dd s
  have h9 := Casc5Seg.out_v9_dd s
  have h12 := Casc5Seg.out_v12_dd s
  have h16 := Casc5Seg.out_v16_dd s
  have h29 := Casc5Seg.out_v29_dd s
  have h1 := Casc5Seg.out_v1_dd s
  have h25 := Casc5Seg.out_v25_dd s
  have h23 := Casc5Seg.out_v23_dd s
  have h22 := Casc5Seg.out_v22_dd s
  have h20 := Casc5Seg.out_v20_dd s
  have h31 := Casc5Seg.out_v31_dd s
  have h30 := Casc5Seg.out_v30_dd s
  have h21 := Casc5Seg.out_v21_dd s
  have hs1 : (runI iCasc5 s).vregs.regs (BitVec.ofNat 5 6) = s.vregs.regs 1#5 := by
    show (runI iCasc5 s).vregs.regs 6#5 = _
    rw [Casc5Seg.out_v6_dd, BitVec.or_self]
  have hsh : ∀ j, 5 + 2 ≤ j → j < 8 → (runI iCasc5 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    obtain rfl : j = 7 := by omega
    show (runI iCasc5 s).vregs.regs 7#5 = s.vregs.regs 6#5
    rw [Casc5Seg.out_v7_dd, BitVec.or_self]
  have hz : (runI iCasc5 s).vregs.regs 17#5 = 0 ∧ (runI iCasc5 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc5 s).vregs.regs 19#5 = 0 := by
    rw [Casc5Seg.out_v17_dd, Casc5Seg.out_v18_dd, Casc5Seg.out_v19_dd]; exact I.z (by decide)
  have h24 : (runI iCasc5 s).vregs.regs 24#5 = if 5 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc5Seg.out_v24_dd, if_neg (by decide), e3,
      show (0x0000000000000060#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl,
      tab_read_dd L I.mem (by omega) 96 (by decide) (by decide)]
    exact L.tab.k34
  refine br_fc8_dd hP (runI iCasc5 s) _ hrun hCL hpc (s.regs.regs 5#5) _ (Casc5Seg.out_flags_dd s) ?_
  have hcond := casc_cond_dd I (by decide) 0x020#12 (by decide +kernel)
  generalize runI iCasc5 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21 hs1 hsh hz h24 ⊢
  by_cases hN : g.N + 5 = k + 8
  · rw [if_pos (hcond.mpr hN)]
    exact Reach.done_dd (Or.inl (casc_to_s_dd (by decide) (by decide) I rfl hrun hCL hal hsp hN hx hm h9 h12
      h16 h29 (fun _ => hs1) hsh hz h23 h22 h20 (fun _ => h21) (fun h => absurd h (by decide)) h24
      h30 h31))
  · rw [if_neg (fun h => hN (hcond.mp h))]
    exact Reach.done_dd (Or.inr (casc_to_c_dd (by decide) I rfl hrun hCL hal hsp
      (by have := I.hr; omega) hx hm h9 h12 h16 h29 h1 hs1 hsh hz h25 h23 h22 h20 h21 h24 h30 h31))

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.casc5_step_dd_oai := @AesGcmKdw256.casc5_step_dd_oai
