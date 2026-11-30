-- Prove2me | solution 1 for AesGcmKdw.casc7_step
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T18:56:38.632111+00:00
-- url     : https://prove2.me/submissions/3428b4b0-4b54-44d3-8e58-11a845cabe5e

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_b8.hex_9b.Thm_AesGcmFw_Reach_done
import Theorems.hex_b2.hex_c0.Thm_AesGcmKdw_Casc7Seg_agree
import Theorems.hex_61.hex_ef.Thm_AesGcmKdw_Casc7Seg_out_mem
import Theorems.hex_51.hex_27.Thm_AesGcmKdw_Casc7Seg_out_v1
import Theorems.hex_ae.hex_bd.Thm_AesGcmKdw_Casc7Seg_out_v12
import Theorems.hex_f3.hex_fa.Thm_AesGcmKdw_Casc7Seg_out_v16
import Theorems.hex_b6.hex_bc.Thm_AesGcmKdw_Casc7Seg_out_v17
import Theorems.hex_aa.hex_23.Thm_AesGcmKdw_Casc7Seg_out_v18
import Theorems.hex_f5.hex_71.Thm_AesGcmKdw_Casc7Seg_out_v19
import Theorems.hex_e2.hex_53.Thm_AesGcmKdw_Casc7Seg_out_v20
import Theorems.hex_47.hex_3d.Thm_AesGcmKdw_Casc7Seg_out_v21
import Theorems.hex_8f.hex_f3.Thm_AesGcmKdw_Casc7Seg_out_v22
import Theorems.hex_5b.hex_96.Thm_AesGcmKdw_Casc7Seg_out_v23
import Theorems.hex_84.hex_e9.Thm_AesGcmKdw_Casc7Seg_out_v24
import Theorems.hex_e1.hex_63.Thm_AesGcmKdw_Casc7Seg_out_v25
import Theorems.hex_ae.hex_4a.Thm_AesGcmKdw_Casc7Seg_out_v29
import Theorems.hex_2d.hex_ab.Thm_AesGcmKdw_Casc7Seg_out_v30
import Theorems.hex_d1.hex_62.Thm_AesGcmKdw_Casc7Seg_out_v31
import Theorems.hex_fc.hex_52.Thm_AesGcmKdw_Casc7Seg_out_v9
import Theorems.hex_72.hex_c7.Thm_AesGcmKdw_br_ccc
import Theorems.hex_8b.hex_2f.Thm_AesGcmKdw_casc_to_s
import Theorems.hex_02.hex_fa.Thm_AesGcmKdw_goCasc7
import Theorems.hex_b0.hex_c5.Thm_AesGcmKdw_tab_read

section
-- module Solutions.AesGcmDebianKdec.TRunC7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem casc7_step_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 7 s) :
    Reach (P pl ex) s (SIn pl ex g m0 k 8 k) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc7 hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc7 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc7Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc7Seg.agree s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc7Seg.out_mem s
  have h9 := Casc7Seg.out_v9 s
  have h12 := Casc7Seg.out_v12 s
  have h16 := Casc7Seg.out_v16 s
  have h29 := Casc7Seg.out_v29 s
  have h1 := Casc7Seg.out_v1 s
  have h25 := Casc7Seg.out_v25 s
  have h23 := Casc7Seg.out_v23 s
  have h22 := Casc7Seg.out_v22 s
  have h20 := Casc7Seg.out_v20 s
  have h31 := Casc7Seg.out_v31 s
  have h30 := Casc7Seg.out_v30 s
  have h21' : (runI iCasc7 s).vregs.regs 21#5 = kara (pw g.H 2) ++ kara (pw g.H 1) := by
    rw [Casc7Seg.out_v21, e3, show (0x0000000000000030#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
      tab_read L I.mem (by omega) 48 (by decide) (by decide)]
    exact L.tab.k12
  have hsh : ∀ j, 7 + 2 ≤ j → j < 8 → (runI iCasc7 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    omega
  have hz : (runI iCasc7 s).vregs.regs 17#5 = 0 ∧ (runI iCasc7 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc7 s).vregs.regs 19#5 = 0 := by
    rw [Casc7Seg.out_v17, Casc7Seg.out_v18, Casc7Seg.out_v19]; exact I.z (by decide)
  have h24 : (runI iCasc7 s).vregs.regs 24#5 = if 7 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc7Seg.out_v24, I.t24, if_neg (by decide), if_neg (by decide)]
  refine br_ccc hP (runI iCasc7 s) _ hrun hCL hpc ?_
  generalize runI iCasc7 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21' hsh hz h24 ⊢
  exact Reach.done (casc_to_s (by decide) (by decide) I rfl hrun hCL hal hsp
    (by have := I.hr; omega) hx hm h9 h12 h16 h29 (fun h => absurd h (by decide)) hsh hz h23 h22 h20
    (fun h => absurd h (by decide)) (fun _ => h21') h24 h30 h31)

end

end AesGcmKdw
end

theorem solution : type_of% @AesGcmKdw.casc7_step_oai := @AesGcmKdw.casc7_step_oai
