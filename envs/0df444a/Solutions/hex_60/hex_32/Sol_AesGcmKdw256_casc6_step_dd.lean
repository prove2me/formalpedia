-- Prove2me | solution 1 for AesGcmKdw256.casc6_step_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:36:36.324145+00:00
-- url     : https://prove2.me/submissions/83daaf2b-5cb5-40a6-8c2f-eba9cbaa3709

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
import Theorems.hex_aa.hex_5c.Thm_AesGcmKdw256_Casc6Seg_agree_dd
import Theorems.hex_9f.hex_ad.Thm_AesGcmKdw256_Casc6Seg_out_flags_dd
import Theorems.hex_c3.hex_42.Thm_AesGcmKdw256_Casc6Seg_out_mem_dd
import Theorems.hex_0f.hex_3b.Thm_AesGcmKdw256_Casc6Seg_out_v12_dd
import Theorems.hex_d5.hex_f4.Thm_AesGcmKdw256_Casc6Seg_out_v16_dd
import Theorems.hex_f6.hex_09.Thm_AesGcmKdw256_Casc6Seg_out_v17_dd
import Theorems.hex_fd.hex_35.Thm_AesGcmKdw256_Casc6Seg_out_v18_dd
import Theorems.hex_68.hex_22.Thm_AesGcmKdw256_Casc6Seg_out_v19_dd
import Theorems.hex_d2.hex_a7.Thm_AesGcmKdw256_Casc6Seg_out_v1_dd
import Theorems.hex_c3.hex_3b.Thm_AesGcmKdw256_Casc6Seg_out_v20_dd
import Theorems.hex_44.hex_58.Thm_AesGcmKdw256_Casc6Seg_out_v21_dd
import Theorems.hex_0a.hex_93.Thm_AesGcmKdw256_Casc6Seg_out_v22_dd
import Theorems.hex_0e.hex_ba.Thm_AesGcmKdw256_Casc6Seg_out_v23_dd
import Theorems.hex_d5.hex_45.Thm_AesGcmKdw256_Casc6Seg_out_v24_dd
import Theorems.hex_5e.hex_bd.Thm_AesGcmKdw256_Casc6Seg_out_v25_dd
import Theorems.hex_f4.hex_2e.Thm_AesGcmKdw256_Casc6Seg_out_v29_dd
import Theorems.hex_b3.hex_a7.Thm_AesGcmKdw256_Casc6Seg_out_v30_dd
import Theorems.hex_66.hex_3d.Thm_AesGcmKdw256_Casc6Seg_out_v31_dd
import Theorems.hex_48.hex_15.Thm_AesGcmKdw256_Casc6Seg_out_v7_dd
import Theorems.hex_6e.hex_df.Thm_AesGcmKdw256_Casc6Seg_out_v9_dd
import Theorems.hex_06.hex_3d.Thm_AesGcmKdw256_br_fd8_dd
import Theorems.hex_ce.hex_f6.Thm_AesGcmKdw256_casc_cond_dd
import Theorems.hex_4b.hex_b5.Thm_AesGcmKdw256_casc_to_c_dd
import Theorems.hex_82.hex_ad.Thm_AesGcmKdw256_casc_to_s_dd
import Theorems.hex_67.hex_c8.Thm_AesGcmKdw256_goCasc6_dd

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunC6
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

theorem casc6_step_dd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 6 s)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => SIn pl ex g m0 k 7 k t ∨ CIn pl ex g m0 k 7 t) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc6_dd hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc6 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc6Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc6Seg.agree_dd s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc6Seg.out_mem_dd s
  have h9 := Casc6Seg.out_v9_dd s
  have h12 := Casc6Seg.out_v12_dd s
  have h16 := Casc6Seg.out_v16_dd s
  have h29 := Casc6Seg.out_v29_dd s
  have h1 := Casc6Seg.out_v1_dd s
  have h25 := Casc6Seg.out_v25_dd s
  have h23 := Casc6Seg.out_v23_dd s
  have h22 := Casc6Seg.out_v22_dd s
  have h20 := Casc6Seg.out_v20_dd s
  have h31 := Casc6Seg.out_v31_dd s
  have h30 := Casc6Seg.out_v30_dd s
  have h21 := Casc6Seg.out_v21_dd s
  have hs1 : (runI iCasc6 s).vregs.regs (BitVec.ofNat 5 7) = s.vregs.regs 1#5 := by
    show (runI iCasc6 s).vregs.regs 7#5 = _
    rw [Casc6Seg.out_v7_dd, BitVec.or_self]
  have hsh : ∀ j, 6 + 2 ≤ j → j < 8 → (runI iCasc6 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    omega
  have hz : (runI iCasc6 s).vregs.regs 17#5 = 0 ∧ (runI iCasc6 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc6 s).vregs.regs 19#5 = 0 := by
    rw [Casc6Seg.out_v17_dd, Casc6Seg.out_v18_dd, Casc6Seg.out_v19_dd]; exact I.z (by decide)
  have h24 : (runI iCasc6 s).vregs.regs 24#5 = if 6 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc6Seg.out_v24_dd, I.t24, if_neg (by decide), if_neg (by decide)]
  refine br_fd8_dd hP (runI iCasc6 s) _ hrun hCL hpc (s.regs.regs 5#5) _ (Casc6Seg.out_flags_dd s) ?_
  have hcond := casc_cond_dd I (by decide) 0x010#12 (by decide +kernel)
  generalize runI iCasc6 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21 hs1 hsh hz h24 ⊢
  by_cases hN : g.N + 6 = k + 8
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

theorem solution : type_of% @AesGcmKdw256.casc6_step_dd_oai := @AesGcmKdw256.casc6_step_dd_oai
