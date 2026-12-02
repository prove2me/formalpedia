-- Prove2me | solution 1 for AesGcmKdw256.casc2_step_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:36:32.773334+00:00
-- url     : https://prove2.me/submissions/924e211b-100d-4c97-a1c8-ef44df2d8b56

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
import Theorems.hex_99.hex_b9.Thm_AesGcmKdw256_Casc2Seg_agree_dd
import Theorems.hex_28.hex_a0.Thm_AesGcmKdw256_Casc2Seg_out_flags_dd
import Theorems.hex_76.hex_55.Thm_AesGcmKdw256_Casc2Seg_out_mem_dd
import Theorems.hex_a9.hex_75.Thm_AesGcmKdw256_Casc2Seg_out_v12_dd
import Theorems.hex_82.hex_e2.Thm_AesGcmKdw256_Casc2Seg_out_v16_dd
import Theorems.hex_a6.hex_91.Thm_AesGcmKdw256_Casc2Seg_out_v17_dd
import Theorems.hex_7a.hex_fe.Thm_AesGcmKdw256_Casc2Seg_out_v18_dd
import Theorems.hex_d3.hex_bf.Thm_AesGcmKdw256_Casc2Seg_out_v19_dd
import Theorems.hex_d8.hex_26.Thm_AesGcmKdw256_Casc2Seg_out_v1_dd
import Theorems.hex_d8.hex_ff.Thm_AesGcmKdw256_Casc2Seg_out_v20_dd
import Theorems.hex_ba.hex_3d.Thm_AesGcmKdw256_Casc2Seg_out_v21_dd
import Theorems.hex_f7.hex_ea.Thm_AesGcmKdw256_Casc2Seg_out_v22_dd
import Theorems.hex_b7.hex_8c.Thm_AesGcmKdw256_Casc2Seg_out_v23_dd
import Theorems.hex_d5.hex_11.Thm_AesGcmKdw256_Casc2Seg_out_v24_dd
import Theorems.hex_54.hex_8c.Thm_AesGcmKdw256_Casc2Seg_out_v25_dd
import Theorems.hex_57.hex_e7.Thm_AesGcmKdw256_Casc2Seg_out_v29_dd
import Theorems.hex_1c.hex_d7.Thm_AesGcmKdw256_Casc2Seg_out_v30_dd
import Theorems.hex_d1.hex_dd.Thm_AesGcmKdw256_Casc2Seg_out_v31_dd
import Theorems.hex_8e.hex_4e.Thm_AesGcmKdw256_Casc2Seg_out_v3_dd
import Theorems.hex_ce.hex_27.Thm_AesGcmKdw256_Casc2Seg_out_v4_dd
import Theorems.hex_03.hex_1a.Thm_AesGcmKdw256_Casc2Seg_out_v5_dd
import Theorems.hex_77.hex_ec.Thm_AesGcmKdw256_Casc2Seg_out_v6_dd
import Theorems.hex_14.hex_98.Thm_AesGcmKdw256_Casc2Seg_out_v7_dd
import Theorems.hex_8d.hex_c8.Thm_AesGcmKdw256_Casc2Seg_out_v9_dd
import Theorems.hex_d2.hex_8c.Thm_AesGcmKdw256_br_f7c_dd
import Theorems.hex_ce.hex_f6.Thm_AesGcmKdw256_casc_cond_dd
import Theorems.hex_4b.hex_b5.Thm_AesGcmKdw256_casc_to_c_dd
import Theorems.hex_82.hex_ad.Thm_AesGcmKdw256_casc_to_s_dd
import Theorems.hex_10.hex_a5.Thm_AesGcmKdw256_goCasc2_dd

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunC2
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

theorem casc2_step_dd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 2 s)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => SIn pl ex g m0 k 3 k t ∨ CIn pl ex g m0 k 3 t) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc2_dd hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc2 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc2Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc2Seg.agree_dd s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc2Seg.out_mem_dd s
  have h9 := Casc2Seg.out_v9_dd s
  have h12 := Casc2Seg.out_v12_dd s
  have h16 := Casc2Seg.out_v16_dd s
  have h29 := Casc2Seg.out_v29_dd s
  have h1 := Casc2Seg.out_v1_dd s
  have h25 := Casc2Seg.out_v25_dd s
  have h23 := Casc2Seg.out_v23_dd s
  have h22 := Casc2Seg.out_v22_dd s
  have h20 := Casc2Seg.out_v20_dd s
  have h31 := Casc2Seg.out_v31_dd s
  have h30 := Casc2Seg.out_v30_dd s
  have h21 := Casc2Seg.out_v21_dd s
  have hs1 : (runI iCasc2 s).vregs.regs (BitVec.ofNat 5 3) = s.vregs.regs 1#5 := by
    show (runI iCasc2 s).vregs.regs 3#5 = _
    rw [Casc2Seg.out_v3_dd, BitVec.or_self]
  have hsh : ∀ j, 2 + 2 ≤ j → j < 8 → (runI iCasc2 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    obtain rfl | rfl | rfl | rfl : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      omega
    · show (runI iCasc2 s).vregs.regs 4#5 = s.vregs.regs 3#5
      rw [Casc2Seg.out_v4_dd, BitVec.or_self]
    · show (runI iCasc2 s).vregs.regs 5#5 = s.vregs.regs 4#5
      rw [Casc2Seg.out_v5_dd, BitVec.or_self]
    · show (runI iCasc2 s).vregs.regs 6#5 = s.vregs.regs 5#5
      rw [Casc2Seg.out_v6_dd, BitVec.or_self]
    · show (runI iCasc2 s).vregs.regs 7#5 = s.vregs.regs 6#5
      rw [Casc2Seg.out_v7_dd, BitVec.or_self]
  have hz : (runI iCasc2 s).vregs.regs 17#5 = 0 ∧ (runI iCasc2 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc2 s).vregs.regs 19#5 = 0 := by
    rw [Casc2Seg.out_v17_dd, Casc2Seg.out_v18_dd, Casc2Seg.out_v19_dd]; exact I.z (by decide)
  have h24 : (runI iCasc2 s).vregs.regs 24#5 = if 2 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc2Seg.out_v24_dd, I.t24, if_pos (by decide), if_pos (by decide)]
  refine br_f7c_dd hP (runI iCasc2 s) _ hrun hCL hpc (s.regs.regs 5#5) _ (Casc2Seg.out_flags_dd s) ?_
  have hcond := casc_cond_dd I (by decide) 0x050#12 (by decide +kernel)
  generalize runI iCasc2 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21 hs1 hsh hz h24 ⊢
  by_cases hN : g.N + 2 = k + 8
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

theorem solution : type_of% @AesGcmKdw256.casc2_step_dd_oai := @AesGcmKdw256.casc2_step_dd_oai
