-- Prove2me | solution 1 for AesGcmKdw192.casc6_step
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T19:14:36.462111+00:00
-- url     : https://prove2.me/submissions/f1ff5b79-2199-43f4-8388-0d14850eaa76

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
import Theorems.hex_d7.hex_c2.Thm_AesGcmKdw192_Casc6Seg_agree
import Theorems.hex_87.hex_71.Thm_AesGcmKdw192_Casc6Seg_out_flags
import Theorems.hex_1d.hex_e3.Thm_AesGcmKdw192_Casc6Seg_out_mem
import Theorems.hex_1a.hex_b8.Thm_AesGcmKdw192_Casc6Seg_out_v1
import Theorems.hex_e2.hex_bd.Thm_AesGcmKdw192_Casc6Seg_out_v12
import Theorems.hex_21.hex_7c.Thm_AesGcmKdw192_Casc6Seg_out_v16
import Theorems.hex_0d.hex_05.Thm_AesGcmKdw192_Casc6Seg_out_v17
import Theorems.hex_62.hex_12.Thm_AesGcmKdw192_Casc6Seg_out_v18
import Theorems.hex_b8.hex_b2.Thm_AesGcmKdw192_Casc6Seg_out_v19
import Theorems.hex_5e.hex_76.Thm_AesGcmKdw192_Casc6Seg_out_v20
import Theorems.hex_ad.hex_3d.Thm_AesGcmKdw192_Casc6Seg_out_v21
import Theorems.hex_7b.hex_1a.Thm_AesGcmKdw192_Casc6Seg_out_v22
import Theorems.hex_6b.hex_26.Thm_AesGcmKdw192_Casc6Seg_out_v23
import Theorems.hex_61.hex_52.Thm_AesGcmKdw192_Casc6Seg_out_v24
import Theorems.hex_3f.hex_e6.Thm_AesGcmKdw192_Casc6Seg_out_v25
import Theorems.hex_37.hex_bc.Thm_AesGcmKdw192_Casc6Seg_out_v29
import Theorems.hex_01.hex_3f.Thm_AesGcmKdw192_Casc6Seg_out_v30
import Theorems.hex_fb.hex_11.Thm_AesGcmKdw192_Casc6Seg_out_v31
import Theorems.hex_d6.hex_8f.Thm_AesGcmKdw192_Casc6Seg_out_v7
import Theorems.hex_d8.hex_dc.Thm_AesGcmKdw192_Casc6Seg_out_v9
import Theorems.hex_af.hex_06.Thm_AesGcmKdw192_br_e50
import Theorems.hex_c6.hex_d1.Thm_AesGcmKdw192_goCasc6
import Theorems.hex_98.hex_19.Thm_AesGcmKdw192_toInt_rem

section
-- module Solutions.AesGcmDebianKdec.K192.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes12` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-! ## The counter -/

theorem addTop_addTop (a b : BitVec 32) (w : BitVec 128) :
    AesGcmKdec.addTop b (AesGcmKdec.addTop a w) = AesGcmKdec.addTop (a + b) w := by
  have h1 : (AesGcmKdec.addTop a w).extractLsb' 96 32 = w.extractLsb' 96 32 + a := by
    unfold AesGcmKdec.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ 96 + i < 96 by omega]
  have h2 : (AesGcmKdec.addTop a w).extractLsb' 0 96 = w.extractLsb' 0 96 := by
    unfold AesGcmKdec.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']
  show (_ ++ _) = _
  rw [h1, h2, BitVec.add_assoc]; rfl

/-! ## The cipher -/

/-! ## The table -/

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunCtr
/-! # The counter in the cascade of the dec-192 tail: `sub .4s v30, v30, v31` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 AesGcmFw AesGcmKdw

theorem sub4s_oneTop (v : BitVec 128) : sub4s v oneTop = AesGcmKdec.addTop (0#32 - 1#32) v := by
  have h : ∀ a b : BitVec 128, sub4s a b =
      (a.extractLsb' 96 32 - b.extractLsb' 96 32) ++ (a.extractLsb' 64 32 - b.extractLsb' 64 32) ++
      (a.extractLsb' 32 32 - b.extractLsb' 32 32) ++ (a.extractLsb' 0 32 - b.extractLsb' 0 32) := by
    intro a b
    have r : sub4s a b = 0#128 |||
        ((((a >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (0 * 32)) |||
        ((((a >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (1 * 32)) |||
        ((((a >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (2 * 32)) |||
        ((((a >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) := by
      simp [sub4s, zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        List.range']
    have lane : ∀ (x : BitVec 128) (s : Nat),
        ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
      intro x s
      rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]
    have sub : ∀ x y : BitVec 32,
        (x.setWidth 128 - y.setWidth 128) &&& 4294967295#128 = (x - y).setWidth 128 := by
      intro x y
      rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat,
        show (2 ^ 32 - 1) % 2 ^ 128 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have := x.isLt; have := y.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
      omega
    rw [r]
    simp only [show (1#128 <<< 32) - 1#128 = 4294967295#128 by decide, Nat.zero_mul, Nat.one_mul,
      Nat.reduceMul, lane, sub]
    generalize a.extractLsb' 0 32 - b.extractLsb' 0 32 = w0
    generalize a.extractLsb' 32 32 - b.extractLsb' 32 32 = w1
    generalize a.extractLsb' 64 32 - b.extractLsb' 64 32 = w2
    generalize a.extractLsb' 96 32 - b.extractLsb' 96 32 = w3
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.getLsbD_zero]
    interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]
  rw [h]
  have e : oneTop.extractLsb' 96 32 = 1#32 ∧ oneTop.extractLsb' 64 32 = 0#32 ∧
      oneTop.extractLsb' 32 32 = 0#32 ∧ oneTop.extractLsb' 0 32 = 0#32 := by decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp only [BitVec.sub_zero, AesGcmKdec.addTop]
  have e1 : v.extractLsb' 96 32 - 1#32 = v.extractLsb' 96 32 + (0#32 - 1#32) := by
    rw [BitVec.zero_sub, BitVec.sub_eq_add_neg]
  rw [e1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem sub4s_rawCtr (c0 : BitVec 128) (j : Nat) :
    sub4s (rawCtr c0 (j + 1)) oneTop = rawCtr c0 j := by
  have e : BitVec.ofNat 32 (j + 1) + (0#32 - 1#32) = BitVec.ofNat 32 j := by
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show (BitVec.ofNat 32 1 : BitVec 32) + (0#32 - 1#32) = 0#32 by decide, BitVec.add_zero]
  unfold rawCtr
  rw [sub4s_oneTop, addTop_addTop, e]

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunCc
/-! # The cascade of the dec-192 tail: the common step -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The branch of `Casc c`: `x5 = 16 r` against `16 (7 - c)`. -/
theorem casc_cond {k c : Nat} {s : State} (I : CIn pl ex g m0 k c s) (hc : c ≤ 7) (lit : BitVec 12)
    (hl : (lit.zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 (16 * (7 - c))) :
    ((lit.zeroExtend 64 : BitVec 64).toInt < (s.regs.regs 5#5).toInt) ↔ g.N + c = k + 8 := by
  have := I.hr; have := I.hk
  rw [hl, I.x5, toInt_rem _ (by omega), toInt_rem _ (by omega)]
  omega

/-- Not taken: on to `Casc (c+1)`. -/
theorem casc_to_c {k c : Nat} (hc : c ≤ 6) {s t : State} (I : CIn pl ex g m0 k c s)
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (cOff (c + 1))) (hrun : t.status = .Running)
    (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = s.sp)
    (hr : g.N + (c + 1) ≤ k + 8) (hx : ∀ r, t.regs.regs r = s.regs.regs r) (hm : t.mem = s.mem)
    (h9 : t.vregs.regs 9#5 = s.vregs.regs 9#5) (h12 : t.vregs.regs 12#5 = s.vregs.regs 12#5)
    (h16 : t.vregs.regs 16#5 = s.vregs.regs 16#5) (h29 : t.vregs.regs 29#5 = s.vregs.regs 29#5)
    (h1 : t.vregs.regs 1#5 = s.vregs.regs 1#5)
    (hs1 : t.vregs.regs (BitVec.ofNat 5 (c + 1)) = s.vregs.regs 1#5)
    (hsh : ∀ j, c + 2 ≤ j → j < 8 →
      t.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 (j - 1)))
    (hz : t.vregs.regs 17#5 = 0 ∧ t.vregs.regs 18#5 = 0 ∧ t.vregs.regs 19#5 = 0)
    (h25 : t.vregs.regs 25#5 = s.vregs.regs 25#5) (h23 : t.vregs.regs 23#5 = s.vregs.regs 23#5)
    (h22 : t.vregs.regs 22#5 = s.vregs.regs 22#5) (h20 : t.vregs.regs 20#5 = s.vregs.regs 20#5)
    (h21 : t.vregs.regs 21#5 = s.vregs.regs 21#5)
    (h24 : t.vregs.regs 24#5 = if c + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3))
    (h30 : t.vregs.regs 30#5 = sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))
    (h31 : t.vregs.regs 31#5 = s.vregs.regs 31#5) :
    CIn pl ex g m0 k (c + 1) t := by
  have := I.hr
  refine
    { pc := hpc, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp, hr := hr, hk := I.hk
      x0 := by rw [hx]; exact I.x0
      x2 := by rw [hx]; exact I.x2
      x5 := by rw [hx]; exact I.x5
      xother := fun r h0 h2 h5 => by rw [hx]; exact I.xother r h0 h2 h5
      v9 := by rw [h9]; exact I.v9
      v12 := by rw [h12]; exact I.v12
      v16 := by rw [h16]; exact I.v16
      v29 := by rw [h29]; exact I.v29
      ks1 := fun h => by rw [h1]; exact I.ks1 h
      ks := fun j hj1 hj2 hjN => ?_
      z := fun _ => hz
      t8 := by rw [h25]; exact I.t8
      t7 := by rw [h23]; exact I.t7
      t6 := by rw [h22]; exact I.t6
      t5 := by rw [h20]; exact I.t5
      t56 := by rw [h21]; exact I.t56
      t24 := h24
      v30 := by
        rw [h30, I.v30, I.v31, show k + 9 - c = (k + 9 - (c + 1)) + 1 by omega, sub4s_rawCtr]
      v31 := by rw [h31]; exact I.v31
      mem := by rw [hm]; exact I.mem }
  by_cases hj : j = c + 1
  · subst hj
    rw [hs1, show k + (c + 1) + 1 - (c + 1) = k + 1 by omega]
    exact I.ks1 (by omega)
  · rw [hsh j (by omega) hj2]
    have := I.ks (j - 1) (by omega) (by omega) (by omega)
    rwa [show k + (j - 1) + 1 - c = k + j + 1 - (c + 1) by omega] at this

/-- Taken: to stage `c + 1` with `8 - c` blocks left. -/
theorem casc_to_s {k c : Nat} (hc1 : 1 ≤ c) (hc : c ≤ 7) {s t : State} (I : CIn pl ex g m0 k c s)
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (stOff (c + 1))) (hrun : t.status = .Running)
    (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = s.sp)
    (hN : g.N + c = k + 8) (hx : ∀ r, t.regs.regs r = s.regs.regs r) (hm : t.mem = s.mem)
    (h9 : t.vregs.regs 9#5 = s.vregs.regs 9#5) (h12 : t.vregs.regs 12#5 = s.vregs.regs 12#5)
    (h16 : t.vregs.regs 16#5 = s.vregs.regs 16#5) (h29 : t.vregs.regs 29#5 = s.vregs.regs 29#5)
    (hs1 : c ≤ 6 → t.vregs.regs (BitVec.ofNat 5 (c + 1)) = s.vregs.regs 1#5)
    (hsh : ∀ j, c + 2 ≤ j → j < 8 →
      t.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 (j - 1)))
    (hz : t.vregs.regs 17#5 = 0 ∧ t.vregs.regs 18#5 = 0 ∧ t.vregs.regs 19#5 = 0)
    (h23 : t.vregs.regs 23#5 = s.vregs.regs 23#5)
    (h22 : t.vregs.regs 22#5 = s.vregs.regs 22#5) (h20 : t.vregs.regs 20#5 = s.vregs.regs 20#5)
    (h21 : c ≤ 6 → t.vregs.regs 21#5 = s.vregs.regs 21#5)
    (h21' : c = 7 → t.vregs.regs 21#5 = kara (pw g.H 2) ++ kara (pw g.H 1))
    (h24 : t.vregs.regs 24#5 = if c + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3))
    (h30 : t.vregs.regs 30#5 = sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))
    (h31 : t.vregs.regs 31#5 = s.vregs.regs 31#5) :
    SIn pl ex g m0 k (c + 1) k t := by
  have := I.hr
  have hk := I.hk
  have e0 : ents g k (k - k) = [] := by rw [Nat.sub_self]; rfl
  refine
    { pc := hpc, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
      hb := by omega, hkb := Nat.le_refl _, hk8 := by omega
      x0 := by rw [hx]; exact I.x0
      x2 := by rw [hx]; exact I.x2
      xother := fun r h0 h2 h5 => by rw [hx]; exact I.xother r h0 h2 h5
      v9 := by rw [h9]; exact I.v9
      v12 := by rw [h12]; exact I.v12
      v16 := by rw [h16, if_pos rfl]; exact I.v16
      v29 := by rw [h29]; exact I.v29
      ks := fun j hj1 hj2 => ?_
      a17 := fun _ => by rw [hz.1, e0]; rfl
      a19 := fun _ => by rw [hz.2.2, e0]; rfl
      a18 := fun _ => by rw [hz.2.1, e0]; rfl
      tab := ⟨fun h => absurd h (by omega), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
        fun h => ?_, fun h => ?_, fun h => h21' (by omega)⟩
      v30 := by
        rw [h30, I.v30, I.v31, show k + 9 - c = (k + 9 - (c + 1)) + 1 by omega, sub4s_rawCtr]
        congr 1; omega
      v31 := by rw [h31]; exact I.v31
      mem := by rw [hm]; exact I.mem }
  · by_cases hj : j = c + 1
    · subst hj
      rw [hs1 (by omega), show k + 1 + (c + 1 - (c + 1)) = k + 1 by omega]
      exact I.ks1 (by omega)
    · rw [hsh j (by omega) hj2]
      have := I.ks (j - 1) (by omega) (by omega) (by omega)
      rwa [show k + (j - 1) + 1 - c = k + 1 + (j - (c + 1)) by omega] at this
  · rw [h24, if_pos (by omega)]
  · rw [h23]; exact I.t7
  · rw [h22]; exact I.t6
  · rw [h21 (by omega)]; exact I.t56
  · rw [h20]; exact I.t5
  · rw [h24, if_neg (by omega)]

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunC6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem casc6_step_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k : Nat} {s : State} (I : CIn pl ex g m0 k 6 s) :
    Reach (P pl ex) s (fun t => SIn pl ex g m0 k 7 k t ∨ CIn pl ex g m0 k 7 t) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have hkN := I.hk
  refine goCasc6 hP s _ I.run I.code I.pc I.al ?_ ?_
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, (runI iCasc6 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, decide (Casc6Seg.sym.x r = .reg r) = true := by decide +kernel
    intro r
    rw [(Casc6Seg.agree s).x, of_decide_eq_true (h r)]
    simp only [T.A.den]
  have hm := Casc6Seg.out_mem s
  have h9 := Casc6Seg.out_v9 s
  have h12 := Casc6Seg.out_v12 s
  have h16 := Casc6Seg.out_v16 s
  have h29 := Casc6Seg.out_v29 s
  have h1 := Casc6Seg.out_v1 s
  have h25 := Casc6Seg.out_v25 s
  have h23 := Casc6Seg.out_v23 s
  have h22 := Casc6Seg.out_v22 s
  have h20 := Casc6Seg.out_v20 s
  have h31 := Casc6Seg.out_v31 s
  have h30 := Casc6Seg.out_v30 s
  have h21 := Casc6Seg.out_v21 s
  have hs1 : (runI iCasc6 s).vregs.regs (BitVec.ofNat 5 7) = s.vregs.regs 1#5 := by
    show (runI iCasc6 s).vregs.regs 7#5 = _
    rw [Casc6Seg.out_v7, BitVec.or_self]
  have hsh : ∀ j, 6 + 2 ≤ j → j < 8 → (runI iCasc6 s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 (j - 1)) := by
    intro j hj1 hj2
    omega
  have hz : (runI iCasc6 s).vregs.regs 17#5 = 0 ∧ (runI iCasc6 s).vregs.regs 18#5 = 0 ∧
      (runI iCasc6 s).vregs.regs 19#5 = 0 := by
    rw [Casc6Seg.out_v17, Casc6Seg.out_v18, Casc6Seg.out_v19]; exact I.z (by decide)
  have h24 : (runI iCasc6 s).vregs.regs 24#5 = if 6 + 1 ≤ 5 then kara (pw g.H 8) ++ kara (pw g.H 7)
      else kara (pw g.H 4) ++ kara (pw g.H 3) := by
    rw [Casc6Seg.out_v24, I.t24, if_neg (by decide), if_neg (by decide)]
  refine br_e50 hP (runI iCasc6 s) _ hrun hCL hpc (s.regs.regs 5#5) _ (Casc6Seg.out_flags s) ?_
  have hcond := casc_cond I (by decide) 0x010#12 (by decide +kernel)
  generalize runI iCasc6 s = s' at hrun hCL hsp hal hx hm h9 h12 h16 h29 h1 h25 h23 h22 h20 h31 h30 h21 hs1 hsh hz h24 ⊢
  by_cases hN : g.N + 6 = k + 8
  · rw [if_pos (hcond.mpr hN)]
    exact Reach.done (Or.inl (casc_to_s (by decide) (by decide) I rfl hrun hCL hal hsp hN hx hm h9 h12
      h16 h29 (fun _ => hs1) hsh hz h23 h22 h20 (fun _ => h21) (fun h => absurd h (by decide)) h24
      h30 h31))
  · rw [if_neg (fun h => hN (hcond.mp h))]
    exact Reach.done (Or.inr (casc_to_c (by decide) I rfl hrun hCL hal hsp
      (by have := I.hr; omega) hx hm h9 h12 h16 h29 h1 hs1 hsh hz h25 h23 h22 h20 h21 h24 h30 h31))

end

end AesGcmKdw192
end

theorem solution : type_of% @AesGcmKdw192.casc6_step_oai := @AesGcmKdw192.casc6_step_oai
