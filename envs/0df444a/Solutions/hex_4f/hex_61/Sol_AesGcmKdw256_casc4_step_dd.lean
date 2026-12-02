-- Prove2me | solution 1 for AesGcmKdw256.casc4_step_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:36:35.006276+00:00
-- url     : https://prove2.me/submissions/ffa9214a-30f0-48ba-b5ad-b6a7312cf976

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
import Theorems.hex_5e.hex_6b.Thm_AesGcmKdw256_Casc4Seg_agree_dd
import Theorems.hex_a2.hex_5a.Thm_AesGcmKdw256_Casc4Seg_out_flags_dd
import Theorems.hex_f0.hex_05.Thm_AesGcmKdw256_Casc4Seg_out_mem_dd
import Theorems.hex_7e.hex_b2.Thm_AesGcmKdw256_Casc4Seg_out_v12_dd
import Theorems.hex_de.hex_ae.Thm_AesGcmKdw256_Casc4Seg_out_v16_dd
import Theorems.hex_a8.hex_0a.Thm_AesGcmKdw256_Casc4Seg_out_v17_dd
import Theorems.hex_29.hex_49.Thm_AesGcmKdw256_Casc4Seg_out_v18_dd
import Theorems.hex_41.hex_7f.Thm_AesGcmKdw256_Casc4Seg_out_v19_dd
import Theorems.hex_4e.hex_ea.Thm_AesGcmKdw256_Casc4Seg_out_v1_dd
import Theorems.hex_27.hex_38.Thm_AesGcmKdw256_Casc4Seg_out_v20_dd
import Theorems.hex_9e.hex_3b.Thm_AesGcmKdw256_Casc4Seg_out_v21_dd
import Theorems.hex_6d.hex_4b.Thm_AesGcmKdw256_Casc4Seg_out_v22_dd
import Theorems.hex_e8.hex_f3.Thm_AesGcmKdw256_Casc4Seg_out_v23_dd
import Theorems.hex_2c.hex_26.Thm_AesGcmKdw256_Casc4Seg_out_v24_dd
import Theorems.hex_9b.hex_be.Thm_AesGcmKdw256_Casc4Seg_out_v25_dd
import Theorems.hex_a0.hex_f6.Thm_AesGcmKdw256_Casc4Seg_out_v29_dd
import Theorems.hex_5c.hex_94.Thm_AesGcmKdw256_Casc4Seg_out_v30_dd
import Theorems.hex_1b.hex_7d.Thm_AesGcmKdw256_Casc4Seg_out_v31_dd
import Theorems.hex_f5.hex_0d.Thm_AesGcmKdw256_Casc4Seg_out_v5_dd
import Theorems.hex_d5.hex_14.Thm_AesGcmKdw256_Casc4Seg_out_v6_dd
import Theorems.hex_d8.hex_de.Thm_AesGcmKdw256_Casc4Seg_out_v7_dd
import Theorems.hex_7d.hex_74.Thm_AesGcmKdw256_Casc4Seg_out_v9_dd
import Theorems.hex_65.hex_2b.Thm_AesGcmKdw256_br_fb0_dd
import Theorems.hex_ce.hex_f6.Thm_AesGcmKdw256_casc_cond_dd
import Theorems.hex_4b.hex_b5.Thm_AesGcmKdw256_casc_to_c_dd
import Theorems.hex_82.hex_ad.Thm_AesGcmKdw256_casc_to_s_dd
import Theorems.hex_2c.hex_40.Thm_AesGcmKdw256_goCasc4_dd

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunC4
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

theorem casc4_step_dd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 4 s)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => SIn pl ex g m0 k 5 k t ∨ CIn pl ex g m0 k 5 t) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc4_dd hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc4 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc4Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc4Seg.agree_dd s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc4Seg.out_mem_dd s
  have h9 := Casc4Seg.out_v9_dd s
  have h12 := Casc4Seg.out_v12_dd s
  have h16 := Casc4Seg.out_v16_dd s
  have h29 := Casc4Seg.out_v29_dd s
  have h1 := Casc4Seg.out_v1_dd s
  have h25 := Casc4Seg.out_v25_dd s
  have h23 := Casc4Seg.out_v23_dd s
  have h22 := Casc4Seg.out_v22_dd s
  have h20 := Casc4Seg.out_v20_dd s
  have h31 := Casc4Seg.out_v31_dd s
  have h30 := Casc4Seg.out_v30_dd s
  have h21 := Casc4Seg.out_v21_dd s
  have hs1 : (runI iCasc4 s).vregs.regs (BitVec.ofNat 5 5) = s.vregs.regs 1#5 := by
    show (runI iCasc4 s).vregs.regs 5#5 = _
    rw [Casc4Seg.out_v5_dd, BitVec.or_self]
  have hsh : ∀ j, 4 + 2 ≤ j → j < 8 → (runI iCasc4 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    obtain rfl | rfl : j = 6 ∨ j = 7 := by
      omega
    · show (runI iCasc4 s).vregs.regs 6#5 = s.vregs.regs 5#5
      rw [Casc4Seg.out_v6_dd, BitVec.or_self]
    · show (runI iCasc4 s).vregs.regs 7#5 = s.vregs.regs 6#5
      rw [Casc4Seg.out_v7_dd, BitVec.or_self]
  have hz : (runI iCasc4 s).vregs.regs 17#5 = 0 ∧ (runI iCasc4 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc4 s).vregs.regs 19#5 = 0 := by
    rw [Casc4Seg.out_v17_dd, Casc4Seg.out_v18_dd, Casc4Seg.out_v19_dd]; exact I.z (by decide)
  have h24 : (runI iCasc4 s).vregs.regs 24#5 = if 4 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc4Seg.out_v24_dd, I.t24, if_pos (by decide), if_pos (by decide)]
  refine br_fb0_dd hP (runI iCasc4 s) _ hrun hCL hpc (s.regs.regs 5#5) _ (Casc4Seg.out_flags_dd s) ?_
  have hcond := casc_cond_dd I (by decide) 0x030#12 (by decide +kernel)
  generalize runI iCasc4 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21 hs1 hsh hz h24 ⊢
  by_cases hN : g.N + 4 = k + 8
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

theorem solution : type_of% @AesGcmKdw256.casc4_step_dd_oai := @AesGcmKdw256.casc4_step_dd_oai
