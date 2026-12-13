-- Prove2me | solution 1 for Q794N.epi5_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:48.404297+00:00
-- url     : https://prove2.me/submissions/d48505ac-d87a-46d3-9e9c-b7de5a300f53

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_8a.hex_50.Thm_Q772_Poly_ex_ret_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_5a.hex_aa.Thm_Q772_Reach_done_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_2a.hex_29.Thm_Q783_ChN_Cx_frw_q809l
import Theorems.hex_12.hex_9b.Thm_Q783_ChN_canRead_rwN_q809l
import Theorems.hex_99.hex_34.Thm_Q783_ChN_ex_addsp_q809l

section
-- module Solutions.Q809L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) := by
  have e : a.toNat = 0x1001000 + o := by rw [ha, BitVec.toNat_ofNat]; omega
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = scriptElfAt (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = 0x1001000#64 + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = word o := by
    unfold Mem.read32 word
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

end Q772
end

section
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem not_inMain_of (o : Nat) (pcv : BitVec 64) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) : ¬ InMain pcv := by
  subst ha
  unfold InMain
  rw [BitVec.toNat_ofNat]
  omega

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  intro hS
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hS b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho.1 h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    have ncs : ¬ CallStop (s₀ b) (S b) := by
      rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
      · rw [hpc b] at h1; exact hra b h1
      · rw [(hg b).2.1] at h1; cases h1
      · rw [(hg b).2.1] at h1; cases h1
    refine ⟨.step ncs hstep (hr b).1, .step ?_ hstep (hr b).2⟩
    rintro (h1 | h1 | h1)
    · exact ncs h1
    · exact absurd (hS b) (Nat.not_le.mpr h1)
    · rw [hpc b] at h1; exact not_inMain_of o pcv ha ho h1
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q772
end

section
-- module Solutions.Q809L.Q772.HChacha
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

theorem dec_of {o : Nat} {is : List Instr}
    (h : (List.range is.length).map (fun n => decode (word (o + 4 * n))) = is.map some) :
    ∀ n (hn : n < is.length), decode (word (o + 4 * n)) = some is[n] := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

end Q772
end

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem good_mk {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (hc : ∀ b, Code (V b).m)
    (pc : BitVec 64) : Good (fun b => mk (E b) (V b) pc) :=
  fun b => ⟨hc b, hR.status b, hR.dit b⟩

theorem kstep {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (he : ∀ b, instEffects (mk (E b) (V b) pcv) (mk (E b) (W b) pc') i = eff)
    (hcl : Clean eff)
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q :=
  step (S := fun b => mk (E b) (V b) pcv) pcv o i eff (fun b _ => mk (E b) (W b) pc') hdec ha ho
    h4 hi (good_mk hR hc pcv) (fun _ => rfl) hra hx he hcl h hspf

/-! ## Register instructions

Each is stated as a new value of one register. -/

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem align_iff (x : BitVec 64) : (x &&& 0b1111#64) = 0#64 ↔ x.toNat % 16 = 0 := by
  have e : (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; rw [← e, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h]; rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q783.ChNohwBase
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

/-! ## Memory instructions -/

theorem kldpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead ea 8, .memRead (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `ldp x_d1, x_d2, [sp], #off`. -/
theorem kldpPost {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hsp' : ∀ b, (V b).sp = sp) (hsp : (sp &&& 0b1111#64) = 0#64)
    (hr1 : ∀ b, (V b).m.canRead sp 8 = true) (hr2 : ∀ b, (V b).m.canRead (sp + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 sp = v1 b) (hv2 : ∀ b, (V b).m.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setSp (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) (sp + off)) pc') Q)
    (hspf : ∀ b, sp.toNat ≤ (s₀ b).sp.toNat → (sp + off).toNat ≤ (s₀ b).sp.toNat)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.PostIndex .sp off)
      = (sp, some (.sp, sp + off)) := fun b => by
    show ((V b).sp, some (Reg.sp, (V b).sp + off)) = _
    rw [hsp' b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.PostIndex .sp off) = true := by
    intro b
    show (((V b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp' b, hsp]; rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead sp 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (sp + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead sp 8, .memRead (sp + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
    (fun b hb => hspf b (by rw [← hsp' b]; exact hb))
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Other register and control instructions -/

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.code' (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) : Code m :=
  code_wrote_q809l (X.code b) w (fun x hx => by
    rcases hx with h | h
    · exact X.rwo b x h
    · exact X.srw b x h)

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q794N.Epi5
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 512-byte path's epilogue (`0x100ab38`) and the zero-extended `d8..d15` view

After `ldp d8..d15` the high halves of `v8..v15` are zero. `zx8 E` is `E` with those halves zeroed;
runs from `zx8 E` are runs from `E` (`reach_congr`), and its `Fin` gives `Fin'` for `E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

/-! ## The epilogue -/

theorem epi5_dec : ∀ j (h : j < epiL5.length), decode (word (0x9b38 + 4 * j)) = some epiL5[j] :=
  dec_of (by decide +kernel)

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- The epilogue `0x100ab38` with `sp = F - 128`. -/
theorem epi5_q809l_oai (X : Cx E F lo out inp n) (raN : RaOutN E)
    (V : Bool → Vw) (hF : ∀ b, Frm (E b) F lo out n ⟨(V b).r, F, (V b).ps, (V b).m, (V b).v⟩)
    (hsp : ∀ b, (V b).sp = F - 128#64) (P : Bool → Memory → Prop)
    (hP : ∀ b, P b (V b).m) :
    Reach k E (fun b => mk (E b) (V b) 0x100ab38#64)
      (fun T => ∀ b, Ret (Ar F lo out n) (E b) (T b) ∧ P b (T b).mem) := by
  have hR := X.hR
  have hdec := epi5_dec
  have hra : ∀ j, j < 8 → ∀ b, BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * j) ≠ (E b).regs.read 30 := by
    intro j hj
    refine raN _ ?_ ?_ <;> rw [BitVec.toNat_ofNat] <;> omega
  have hpc : ∀ j, BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * j) = BitVec.ofNat 64 (0x1001000 + (0x9b38 + 4 * j)) := by
    intro j; rw [Nat.add_assoc]
  have nxt : ∀ j, BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * j) + 4#64 =
      BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * (j + 1)) := by
    intro j; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1
  have ho4 : ∀ j, j < 8 → 0x9b38 + 4 * j + 4 ≤ 0xe000 ∧ (0x9b38 + 4 * j + 4 ≤ 0x704 ∨ 0x197c ≤ 0x9b38 + 4 * j) := by
    intro j hj; omega
  have h4 : ∀ j, (0x9b38 + 4 * j) % 4 = 0 := by intro j; omega
  have rd : ∀ b (c : Nat), c + 8 ≤ 160 → (V b).m.canRead (F + BitVec.ofNat 64 c) 8 = true :=
    fun b c h => canRead_rwN_q809l (X.frw_q809l (hF b).w c 8 h)
  have sv : ∀ b q, q < 12 → (V b).m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav (E b) q :=
    fun b => (hF b).sv
  have x29 : ∀ b, (V b).r 29#5 = F + 64#64 := fun b => (hF b).x29
  have e16 : ∀ c, F + 64#64 + BitVec.ofNat 64 c = F + BitVec.ofNat 64 (64 + c) := fun c => Cx.fadd_q809l 64 c F
  have e8 : ∀ c, F + BitVec.ofNat 64 c + 8#64 = F + BitVec.ofNat 64 (c + 8) := fun c => Cx.fadd_q809l c 8 F
  have st : (0x100ab38#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 0) := rfl
  rw [st]
  -- ldp x19, x20, [x29, #16]
  have d0 := hdec 0 (by simp [epiL5])
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 0)) (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * (0 + 1)))
    (0x9b38 + 4 * 0) 19#5 20#5 29#5 0x10#64 (F + BitVec.ofNat 64 80) (fun b => sav (E b) 2)
    (fun b => sav (E b) 3) d0 (fun b => X.code' (hF b).w) (hra 0 (by decide)) rfl rfl rfl
    (fun b => by rw [x29 b]; exact e16 16) (fun b => rd b 80 (by omega))
    (fun b => by rw [e8]; exact rd b 88 (by omega)) (fun b => sv b 2 (by omega))
    (fun b => by rw [e8]; exact sv b 3 (by omega)) ?_ (hpc 0) (nxt 0).symm (ho4 0 (by omega)) (h4 0)
  -- add sp, sp, #0xc0
  have d1 := hdec 1 (by simp [epiL5])
  refine kpure_q809l hR (fun b => setSp (setR (setR (V b) 19#5 (sav (E b) 2)) 20#5 (sav (E b) 3)) (F + 64#64))
    (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 1)) (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 1) + 4#64)
    (0x9b38 + 4 * 1) _ d1 (fun b => X.code' (hF b).w) (hra 1 (by decide))
    (fun b => by
      show execInstPure (.addSubImm .W64 .ADD .sp .sp 0x0c0#12 false) _ = _
      rw [Q783.ChN.ex_addsp_q809l]
      simp only [setR_sp, hsp b]
      congr 2
      rw [show ((0x0c0#12).zeroExtend 64 : BitVec 64) = 192#64 from rfl]
      bv_omega) ?_ (hpc 1) (ho4 1 (by omega)) (h4 1) (by decide) rfl (fun _ _ => rfl)
    (fun b h => by
      show (F + 64#64).toNat ≤ (E b).sp.toNat
      rw [X.sp b, toNat_add_of_q809l F 64 (by have := X.fsz; omega), toNat_add_of_q809l F 160 (by have := X.fsz; omega)]
      omega)
  rw [nxt 1]
  -- ldp x21, x22 / x23, x24 / x25, x26 / x27, x28
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 2)) (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * (2 + 1)))
    (0x9b38 + 4 * 2) 21#5 22#5 29#5 0x20#64 (F + BitVec.ofNat 64 96) (fun b => sav (E b) 4)
    (fun b => sav (E b) 5) (hdec 2 (by simp [epiL5])) (fun b => X.code' (hF b).w) (hra 2 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 32)
    (fun b => rd b 96 (by omega))
    (fun b => by rw [e8]; exact rd b 104 (by omega)) (fun b => sv b 4 (by omega))
    (fun b => by rw [e8]; exact sv b 5 (by omega)) ?_ (hpc 2) (nxt 2).symm (ho4 2 (by omega)) (h4 2)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 3)) (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * (3 + 1)))
    (0x9b38 + 4 * 3) 23#5 24#5 29#5 0x30#64 (F + BitVec.ofNat 64 112) (fun b => sav (E b) 6)
    (fun b => sav (E b) 7) (hdec 3 (by simp [epiL5])) (fun b => X.code' (hF b).w) (hra 3 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 48)
    (fun b => rd b 112 (by omega))
    (fun b => by rw [e8]; exact rd b 120 (by omega)) (fun b => sv b 6 (by omega))
    (fun b => by rw [e8]; exact sv b 7 (by omega)) ?_ (hpc 3) (nxt 3).symm (ho4 3 (by omega)) (h4 3)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 4)) (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * (4 + 1)))
    (0x9b38 + 4 * 4) 25#5 26#5 29#5 0x40#64 (F + BitVec.ofNat 64 128) (fun b => sav (E b) 8)
    (fun b => sav (E b) 9) (hdec 4 (by simp [epiL5])) (fun b => X.code' (hF b).w) (hra 4 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 64)
    (fun b => rd b 128 (by omega))
    (fun b => by rw [e8]; exact rd b 136 (by omega)) (fun b => sv b 8 (by omega))
    (fun b => by rw [e8]; exact sv b 9 (by omega)) ?_ (hpc 4) (nxt 4).symm (ho4 4 (by omega)) (h4 4)
  refine kldpX hR (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 5)) (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * (5 + 1)))
    (0x9b38 + 4 * 5) 27#5 28#5 29#5 0x50#64 (F + BitVec.ofNat 64 144) (fun b => sav (E b) 10)
    (fun b => sav (E b) 11) (hdec 5 (by simp [epiL5])) (fun b => X.code' (hF b).w) (hra 5 (by decide)) rfl rfl rfl
    (fun b => by simp only [setSp_r, setR_r]; simp (config := { decide := true }) only [Poly.set, if_false]; rw [x29 b]; exact e16 80)
    (fun b => rd b 144 (by omega))
    (fun b => by rw [e8]; exact rd b 152 (by omega)) (fun b => sv b 10 (by omega))
    (fun b => by rw [e8]; exact sv b 11 (by omega)) ?_ (hpc 5) (nxt 5).symm (ho4 5 (by omega)) (h4 5)
  -- ldp x29, x30, [sp], #96
  have f64 : F + 64#64 = F + BitVec.ofNat 64 64 := rfl
  refine kldpPost hR (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 6)) (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * (6 + 1)))
    (0x9b38 + 4 * 6) 29#5 30#5 0x60#64 (F + 64#64) (fun b => sav (E b) 0)
    (fun b => sav (E b) 1) (hdec 6 (by simp [epiL5])) (fun b => X.code' (hF b).w) (hra 6 (by decide)) rfl rfl
    (fun b => rfl) (by
      have := X.fal
      rw [align_iff] at this ⊢
      rw [toNat_add_of_q809l F 64 (by have := X.fsz; omega)]
      omega)
    (fun b => by rw [f64]; exact rd b 64 (by omega))
    (fun b => by rw [f64, e8]; exact rd b 72 (by omega))
    (fun b => by rw [f64]; exact sv b 0 (by omega))
    (fun b => by rw [f64, e8]; exact sv b 1 (by omega)) ?_
    (fun b h => by
      rw [X.sp b, BitVec.add_assoc]; exact Nat.le_refl _) (hpc 6) (nxt 6).symm (ho4 6 (by omega)) (h4 6)
  -- ret
  refine kpure_q809l hR _ (BitVec.ofNat 64 (0x1001000 + 0x9b38 + 4 * 7)) ((E false).regs.read 30#5) (0x9b38 + 4 * 7) _
    (hdec 7 (by simp [epiL5]))
    (fun b => X.code' (hF b).w) (hra 7 (by decide))
    (fun b => ?_) ?_ (hpc 7) (ho4 7 (by omega)) (h4 7)
  · show execInstPure (.ret (.gpr 30#5)) _ = _
    rw [ex_ret_q809l _ _ _ 30#5 rfl]
    congr 1
    simp (config := { decide := true }) only [setSp_r, setR_r, Poly.set, if_true, if_false]
    exact X.r30 b
  have hi19 : ∀ i : BitVec 5, 18 < i.toNat → i ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5,
      28#5, 29#5, 30#5, 31#5] := by decide
  refine Reach.done_q809l (fun b => Or.inl ⟨hR.status b, (X.r30 b).symm, ?_⟩) (fun b => ⟨⟨(X.r30 b).symm,
    fun i hi => ?_, ?_, fun j h1 h2 => (hF b).v j h1 h2, rfl, rfl, rfl, rfl, rfl, rfl, (hF b).w⟩, hP b⟩)
  · show F + 64#64 + 0x60#64 = (E b).sp
    rw [X.sp b, BitVec.add_assoc]; rfl
  · have h := hi19 i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rw [show ∀ E V pc i, (mk E V pc).regs.read i = V.r i from fun _ _ _ _ => rfl]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [setSp_r, setR_r, Poly.set, if_true, if_false] <;>
    first | rfl | exact (hF b).r31
  · show F + 64#64 + 0x60#64 = (E b).sp
    rw [X.sp b, BitVec.add_assoc]; rfl

end

/-! ## Flags and lanes -/

end Q794N
end

theorem solution : type_of% @Q794N.epi5_q809l_oai := @Q794N.epi5_q809l_oai
