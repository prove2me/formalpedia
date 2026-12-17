-- Prove2me | solution 1 for Q798.SealW.callS_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:19:24.556738+00:00
-- url     : https://prove2.me/submissions/4c71809a-63e6-4ba3-b1cc-4028e0332227

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_20.hex_6c.Thm_Q789_SealErr_Wrote_refl_q853x
import Theorems.hex_65.hex_94.Thm_Q789_SealErr_Wrote_rwN_q853x
import Theorems.hex_b1.hex_90.Thm_Q789_SealErr_Wrote_then64_q853x
import Theorems.hex_8e.hex_f0.Thm_Q789_SealErr_aligned_of_q853x
import Theorems.hex_13.hex_df.Thm_Q789_SealErr_code_wrote_q853x
import Theorems.hex_0d.hex_23.Thm_Q789_SealErr_exec_addfromsp_q853x
import Theorems.hex_6b.hex_6d.Thm_Q789_SealErr_exec_bl_q853x
import Theorems.hex_73.hex_f2.Thm_Q789_SealErr_exec_movz32_q853x
import Theorems.hex_b4.hex_d7.Thm_Q789_SealErr_rd_write_q853x
import Theorems.hex_b7.hex_ec.Thm_Q789_SealErr_toNat_add_of_q853x
import Theorems.hex_af.hex_52.Thm_Q789_stepA_q853x
import Theorems.hex_fc.hex_32.Thm_Q789_stepStp_q853x
import Theorems.hex_4c.hex_e3.Thm_Q789_stepStr_q853x
import Theorems.hex_eb.hex_ab.Thm_Q791_Ctx_exec_movr0_q853x
import Theorems.hex_c1.hex_e1.Thm_Q798_SealW_atCallS_q853x

section
-- module Solutions.Q853X.Q789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789

/-! ## Instruction fetch from `ImageLoaded` -/

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) :=
  Arm64Ct.fetch_of_codeAt prog hc a o (by rw [ha, BitVec.ofNat_add]) ho h4 (by decide) (by decide)

end Q789
end

section
-- module Solutions.Q853X.Q789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


end Q789

/-! ## The environment (`EnvOk`) along a frame -/
end

section
-- module Solutions.Q853X.Q789.Fw.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) := by
  obtain ⟨t, ht, -⟩ := ctTraceEquiv_of_clean hc
  obtain ⟨u, ha, hb⟩ := h
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ht ha, app _ _ _ _ ht hb⟩

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  intro hsb
  obtain ⟨tr, S', hr, hcs, hcl, hq⟩ := h (fun b => hspf b (hsb b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, hcs,
    ctTraceEquiv_prefix hcl' hcl, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    refine .step ?_ hstep (hr b)
    rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h1 | h1)
    · rw [hpc b] at h1; exact hra b h1
    · rw [(hg b).2.1] at h1; cases h1
    · rw [(hg b).2.1] at h1; cases h1
    · exact absurd (hsb b) (by omega)
    · rw [hpc b] at h1; exact hm h1

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q789
end

section
-- module Solutions.Q853X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem isReadable_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsReadable m a) :
    IsReadable m' a := by
  refine ⟨by rw [h.1]; exact hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨-, h2⟩ := hm
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hv h2 <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hv <;> simp at hv ⊢
  simp only [] at h2
  rw [hv]; exact h2

/-! ## Readable loads -/

theorem allPerm_r (m : Memory) :
    ∀ n (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsReadable m a := by simpa using h 0 (by omega)
    obtain ⟨⟨p, hp, hr⟩, _⟩ := h0
    rw [hp, ih]
    · simpa using hr
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_r (m : Memory) :
    ∀ n (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsReadable m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_r {m : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) : m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_r m n a h, allMeta_r m n a h]
  rfl

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldp x_d1, x_d2` of two doublewords, without write-back, from readable memory. -/
theorem stepLdpR (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, (S b).mem.canRead ea 8 = true) (hr2 : ∀ b, (S b).mem.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, hr1 b,
      hr2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, hr1 b, hr2 b,
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Instructions -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem addWC_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## Frame slots -/

theorem nf8 (base : BitVec 64) (o : Nat) :
    base + BitVec.ofNat 64 o + 8#64 = base + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end Q789.SealErr
end

section
-- module Solutions.Q853X.Q789.SealErr2Loop
/-!
# q789 seal method: the loop summing the iovec lengths (0x1003bd0-0x1003bdc)

```
0x1003bd0  ldr  x11, [x10], #24
0x1003bd4  subs x9, x9, #0x18
0x1003bd8  add  x8, x11, x8
0x1003bdc  b.ne 0x1003bd0
```

`sum_loop`: from the loop head with `x8 = 0`, `x9 = 24 n`, `x10 = at + 16`, the two runs reach
0x1003be0 with `x8` the (wrapping) sum of the `n` length words, everything else unchanged except
`x9`, `x10`, `x11` and the flags.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

end Q789.SealErr2
end

section
-- module Solutions.Q853X.Q791.CtxApi
/-!
# M16: facts at the entry of an API function on a context object

From `ApiPre`, `ObjOk` and `CtxHolds CInv`: the argument registers, the object's bytes
read-write, the `ctx->aead` pointer (the same in both runs: it is fixed by the public `ae`,
`zeroed`), and the success-path postcondition of a leaf-shaped run (`LeafFin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s : State}

/-- The fields of `ApiPre` this file uses. -/
theorem apiPre_parts (hA : ApiPre HInv EInv env p sh s) :
    HInv env p.L p.R p.b p.n p.t s ∧ ArgsAtExcept s sh.args sh.free ∧
      (∀ i : BitVec 5, i.toNat < min 8 sh.args.length → i.toNat ∉ sh.free → ¬ p.sec.regs i) ∧
      ¬ p.sec.regs 30 := by
  obtain ⟨hHI, _, _, _, _, _, _, _, _, hargs, _, _, _, _, _, _, _, _, _, _, _, _, hreg, h30, _,
    _⟩ := hA
  exact ⟨hHI, hargs, hreg, h30⟩

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxCleanup
/-!
# M16 `CtxOk.cleanup`: `EVP_AEAD_CTX_cleanup`

```
1005340 ldr x8, [x0]             ; ctx->aead (aeadWord p, the same in both runs)
1005344 cbz x8, 100536c          ; cleared context: return
1005348 stp x29, x30, [sp, #-32]!
100534c ldr x8, [x8, #24]        ; aead->cleanup = 0x1003b00 (.rodata)
1005350 str x19, [sp, #16]
1005354 mov x29, sp
1005358 mov x19, x0
100535c blr x8                   ; 0x1003b00: ret
1005360 str xzr, [x19]           ; ctx->aead = NULL
1005364 ldr x19, [sp, #16]
1005368 ldp x29, x30, [sp], #32
100536c ret
```
Writes only the 32-byte frame below the entry `sp` and the object (`RegFin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789 Q789.SealErr

theorem spAligned_of' {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of_q853x _ h

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxGetIv
/-!
# M16 `CtxOk.getIv`: `EVP_AEAD_CTX_get_iv`

```
1005f90 ldr x8, [x0]             ; ctx->aead = aeadAddr p.ae
1005f94 ldr x3, [x8, #0x38]      ; aead->get_iv = NULL for both AEADs (.rodata)
1005f98 cbz x3, 1005fa0          ; taken
1005fa0 stp x29, x30, [sp, #-16]!
1005fa4 adrp x3, 0x1000000
1005fa8 add x3, x3, #0x280
1005fac mov w0, #30
1005fb0 mov w1, wzr
1005fb4 mov w2, #66
1005fb8 mov w4, #591
1005fbc mov x29, sp
1005fc0 bl ERR_put_error         ; ErrOk.put, lib 30, reason 66
1005fc4 mov w0, wzr
1005fc8 ldp x29, x30, [sp], #16
1005fcc ret
```
The put is called with the secrets `secG`: `x5`–`x29`, the caller's `x30`/`x31` if secret (the
argument registers `x0`–`x4` hold public constants), the caller's vector registers, the flags, the
caller's secret memory and the stack below the entry `sp`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.Ctx

open Q789 Q789.SealErr

theorem reach_named {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (h : ∀ U, U = S → Reach k s₀ U Q) : Reach k s₀ S Q := h S rfl

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q798.SealvBase
/-!
# q798 `EVP_AEAD_CTX_sealv`: entry facts, the secret bounds, the invariants

`Hyp p s B`: the entry facts (`ApiPre`, `ObjOk`, a live context, the argument arrays, the frame
base `B = sp - 80`). `G p s B X`: the states before any call (only the frame `[B, B+80)` written).
`Hc p s B w T`: the states after an inner call (`Acc`, the running secret bound `CS`, the saved
registers in the frame). `FinQ`: what the runs must reach.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

/-! ## Addresses -/

/-! ## Secret bounds -/

/-! ## Entry facts -/

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem read64_of_readLe {m : Memory} {a : BitVec 64} {n : Nat} (h : readLe m a 8 = n) :
    m.read64 a = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [readLe_read64, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [← h, ← readLe_read64]; exact (m.read64 a).isLt

end

/-! ## The invariant before any call -/

/-! ## The invariant after an inner call -/

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.SealvEpi
/-!
# q798 `EVP_AEAD_CTX_sealv`: the epilogue (0x1005620-0x1005634)

```
1005620 ldp x20, x19, [sp, #0x40]
1005624 ldp x22, x21, [sp, #0x30]
1005628 ldp x24, x23, [sp, #0x20]
100562c ldp x29, x30, [sp, #0x10]
1005630 add sp, sp, #0x50
1005634 ret
```
`epi`: from `Hc` states at 0x1005620 with the status `v` in `x0`, the runs reach `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

theorem chk_sp {X : State} {B : BitVec 64} (h : X.sp = B) (al : B.toNat % 16 = 0)
    (off : BitVec 64) : checkAddrSPAligned X (.Offset .sp off) = true := by
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  exact spAligned_of' (by rw [h]; exact al)

theorem ea_sp {X : State} {B : BitVec 64} (h : X.sp = B) (off : BitVec 64) :
    evalAddrMode X (.Offset .sp off) = (B + off, none) := by
  simp only [evalAddrMode, CpuState.readReg64, h]

theorem ea_reg {X : State} {n : BitVec 5} (hn : (n == 31#5) = false) (off : BitVec 64) :
    evalAddrMode X (.Offset (.gpr n) off) = (X.regs.read n + off, none) := by
  simp only [evalAddrMode, CpuState.readReg64, hn]; rfl

theorem chk_reg {X : State} {n : BitVec 5} (off : BitVec 64) :
    checkAddrSPAligned X (.Offset (.gpr n) off) = true := rfl

end Q798.Sealv
end

section
-- module Solutions.Q853X.Q798.SealWBase
/-!
# q798 `EVP_AEAD_CTX_seal` and `_seal_scatter` (M16 `CtxOk.seal_`, `.sealScatter`): the
common frame

Both wrappers build `CRYPTO_IOVEC`/`CRYPTO_IVEC` arrays in their own frame and call
`EVP_AEAD_CTX_sealv` (`Q798.Sealv.ctx_sealvL`); on failure they clear their outputs (`memset`)
and `*cell = 0`; on success they add a length to `*cell`.

Generic over the wrapper's shape `sh`, its frame size `F` (frame `[B, B+F)`, `sp = B + F` at
the entry) and its entry `ent`:
- `WHyp`: the entry facts;
- `WG`: the states before any call (only the frame written);
- `WHc`: the states after an inner call (`Acc` from the entry, the running secret bound `WCS`,
  the frame's bytes those of a snapshot `M`, the callee-saved registers `R`);
- `WFinQ`: what the runs must reach (the field's postcondition, with the cell bound `lim`);
- `acc_methW`: `Acc` after a call of an `ApiPost` callee whose outputs lie in the wrapper's.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}

theorem WHyp.stkOk (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) :
    StackOk p.stackLo sh.need (s b) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h

theorem WHyp.stkRw (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + BitVec.ofNat 64 F) a) : IsRw (s b).mem a ∧ ¬ InImage a :=
  (H.stkOk b).2.2 a (by rw [H.sp b]; exact ha)

theorem WHyp.topN (H : WHyp HInv EInv env p sh ent F s B) :
    (B + BitVec.ofNat 64 F).toNat = B.toNat + F :=
  toNat_add_of_q853x _ F (by have := H.h48; omega)

/-- A byte of the frame. -/
theorem WHyp.frame (H : WHyp HInv EInv env p sh ent F s B) {a : BitVec 64} (ha : InRange B F a) :
    stackBelow p.stackLo (B + BitVec.ofNat 64 F) a := by
  have := H.lo; have := H.hF
  unfold InRange at ha; unfold stackBelow
  rw [H.topN]; omega

theorem WHyp.frameB (H : WHyp HInv EInv env p sh ent F s B) (o : Nat) (ho : o < F) :
    InRange B F (B + BitVec.ofNat 64 o) := by
  have := H.h48
  unfold InRange; rw [toNat_add_of_q853x _ _ (by omega)]; omega

theorem WHyp.rwF (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) (o n : Nat) (h : o + n ≤ F) :
    RwN (s b).mem (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (H.stkRw b _ (H.frame (H.frameB (o + i) (by omega)))).1

theorem WHyp.inF (H : WHyp HInv EInv env p sh ent F s B) (o n : Nat) (h : o + n ≤ F) :
    InSet (InRange B F) (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact H.frameB (o + i) (by omega)

theorem WHyp.frameImg (H : WHyp HInv EInv env p sh ent F s B) (a : BitVec 64)
    (ha : InRange B F a) : ¬ InImage a := (H.stkRw false a (H.frame ha)).2

end

/-! ## Before any call -/

/-! ## After an inner call -/

end Q798.SealW
end

section
-- module Solutions.Q853X.Q798.SealWSBase
/-!
# q798 `EVP_AEAD_CTX_seal` (0x1005408-0x10054d7): frame, entry facts, invariants

Frame `B = sp - 0x70`: `[B]` `&aadvec`, `[B+8]` 1 (sealv's stack arguments), `[B+0x18]` the
`CRYPTO_IVEC` `{ad, ad_len}`, `[B+0x28]` the `CRYPTO_IOVEC` `{out, in, in_len}`, `[B+0x40]` x29,
`[B+0x48]` x30, `[B+0x50]` x22, `[B+0x58]` x21, `[B+0x60]` x20, `[B+0x68]` x19. Callee-saved copies:
`x19 = out_len`, `x20 = max_out_len`, `x21 = out`, `x22 = in_len`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem returnSites_seal : returnSites ctxSealAddr = [0x1002d50#64] := by decide +kernel

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem WHyp.hraS (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) (b : Bool)
    (x : BitVec 64) (h1 : 0x1005408 ≤ x.toNat) (h2 : x.toNat < 0x10054d8) :
    x ≠ (s b).regs.read 30 := by
  intro e
  have hm := H.ra b
  rw [returnSites_seal, ← e] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm; simp at h1

/-- The stack arguments `ad`, `ad_len`. -/
theorem WHyp.stackArgsS (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B)
    (b : Bool) :
    (s b).mem.read64 (B + 112#64) = p.ad.1 ∧
    (s b).mem.read64 (B + 112#64 + 8#64) = len64 p.ad.2 := by
  obtain ⟨_, ⟨_, ha⟩, _, _⟩ := apiPre_parts (H.A b)
  have h0 := ha 0 (by simp [sealOpenShape])
  have h1 := ha 1 (by simp [sealOpenShape])
  simp only [sealOpenShape] at h0 h1
  rw [H.sp b] at h0 h1
  refine ⟨?_, ?_⟩
  · have := read64_of_readLe h0
    rw [BitVec.add_zero] at this
    rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, this]
    simp
  · have := read64_of_readLe h1
    rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, this]
    apply BitVec.eq_of_toNat_eq
    simp [len64]

/-- The stack arguments: readable, off the frame. -/
theorem WHyp.stkArgS (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) (b : Bool)
    {a : BitVec 64} (ha : InRange (B + 112#64) 16 a) :
    IsReadable (s b).mem a ∧ ¬ InRange B 112 a ∧ ¬ p.sec.mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  have hB : (B + 112#64).toNat = B.toNat + 112 := toNat_add_of_q853x _ 112 (by have := H.h48; omega)
  have h' := h a (by
    show InRange (s b).sp (8 * ((sealOpenShape p).args.length - 8)) a
    rw [H.sp b]
    simpa [sealOpenShape] using ha)
  refine ⟨h'.2, fun hF => ?_, h'.1⟩
  unfold InRange at ha hF; rw [hB] at ha; omega

end

/-! ## Reading the frame after inner calls -/

end Q798.SealW
end

section
-- module Solutions.Q853X.Q798.SealWSCall
/-!
# q798 `EVP_AEAD_CTX_seal`: the call setup (0x1005458-0x100548c)

```
1005458 ldp x9, x10, [x29, #0x30]   ; ad, ad_len (stack arguments)
100545c mov x8, x4
1005460 stp x21, x6, [x29, #-0x18]  ; iovec {out, in, ...}
1005464 sub x1, x29, #0x18          ; &iovec
1005468 add x3, x21, x22            ; out + in_len
100546c mov w2, #1
1005470 mov x4, x19
1005474 mov x6, x8
1005478 stp x9, x10, [sp, #0x18]    ; aadvec {ad, ad_len}
100547c mov w9, #1
1005480 add x10, sp, #0x18          ; &aadvec
1005484 stur x22, [x29, #-8]        ; iovec.len
1005488 stp x10, x9, [sp]           ; sealv's stack arguments
100548c bl EVP_AEAD_CTX_sealv
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem exec_subiW (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub]

theorem ea_uns {X : State} {n : BitVec 5} (hn : (n == 31#5) = false) (off : BitVec 64) :
    evalAddrMode X (.UnscaledOffset (.gpr n) off) = (X.regs.read n + off, none) := by
  simp only [evalAddrMode, CpuState.readReg64, hn]; rfl

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1005458: the call of `sealv`, then its status. -/
theorem callS_q853x_oai (hk : KernelOk k) (hH : HeapOk_v2 (kernelProgram k) HInv)
    (hErr : ErrOk (kernelProgram k) HInv EInv) (hS : GlueSealOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {X : Bool → State}
    (hX : GS p s B X) (hpc : ∀ b, (X b).pc = 0x1005458#64)
    (h5 : ∀ b, (X b).regs.read 5#5 = len64 (p.out.2 - p.inp.2)) (hle : p.inp.2 ≤ p.out.2) :
    Reach k s X (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) := by
  have h48 := H.h48
  have hlo := H.lo
  have hG := hX.g
  have hal := H.al
  have al : (B &&& 0xf#64 == 0#64) = true := aligned_of_q853x _ H.al
  have hA : ∀ x, InRange B 112 x → ¬ InImage x := H.frameImg
  have g1 : ∀ b (W : Memory), Wrote (InRange B 112) (X b).mem W → Code W :=
    fun b W w => code_wrote_q853x (hG.good b).1 w hA
  have rwX : ∀ b o, o + 8 ≤ 112 → RwN (X b).mem (B + BitVec.ofNat 64 o) 8 := fun b o ho =>
    (hG.mem b).rwN_q853x (H.rwF b o 8 ho)
  have ins := H.inF
  -- ldp x9, x10, [x29, #0x30]
  have stk : ∀ b (j : Nat), j < 16 → IsReadable (X b).mem (B + BitVec.ofNat 64 112 + BitVec.ofNat 64 j) ∧
      ¬ InRange B 112 (B + BitVec.ofNat 64 112 + BitVec.ofNat 64 j) := by
    intro b j hj
    have hin : InRange (B + 112#64) 16 (B + BitVec.ofNat 64 112 + BitVec.ofNat 64 j) := by
      unfold InRange
      rw [show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, toNat_add_of_q853x _ _ (by omega), toNat_add_of_q853x _ _ (by omega)]; omega
    obtain ⟨h1, h2, -⟩ := H.stkArgS b hin
    exact ⟨isReadable_congr ⟨(hG.mem b).perm _, (hG.mem b).vm _⟩ h1, h2⟩
  have e8 : B + BitVec.ofNat 64 112 + 8#64 = B + BitVec.ofNat 64 120 := nf8 _ _
  have stk8 : ∀ b (j : Nat), j < 8 → IsReadable (X b).mem (B + BitVec.ofNat 64 120 + BitVec.ofNat 64 j) ∧
      ¬ InRange B 112 (B + BitVec.ofNat 64 120 + BitVec.ofNat 64 j) := by
    intro b j hj
    have := stk b (8 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, nf8] at this
  refine stepLdpR 0x1005458#64 0x4458 9#5 10#5 (.Offset (.gpr 29#5) 0x30#64) (B + BitVec.ofNat 64 112)
    (fun _ => p.ad.1) (fun _ => len64 p.ad.2) (by rfl) rfl (by omega) (by omega) rfl rfl
    hG.good hpc (fun b => H.hraS b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), hX.r29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_r fun i hi => (stk b i (by omega)).1)
    (fun b => by rw [e8]; exact canRead_r fun i hi => (stk8 b i hi).1)
    (fun b => (read64_congr (P := fun a => ¬ InRange B 112 a) (fun a ha => (hG.mem b).rd a ha) _
      (fun i hi => (stk b i (by omega)).2)).trans (H.stackArgsS b).1)
    (fun b => (read64_congr (P := fun a => ¬ InRange B 112 a) (fun a ha => (hG.mem b).rd a ha) _
      (fun i hi => by rw [e8]; exact (stk8 b i hi).2)).trans (H.stackArgsS b).2) ?_
  -- mov x8, x4
  refine stepA_q853x 0x100545c#64 0x445c (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 4#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 8#5 (t.regs.read 4#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q853x _ _ _ rfl rfl) ?_
  -- stp x21, x6, [x29, #-0x18]
  refine stepStp_q853x 0x1005460#64 0x4460 (.gpr 21#5) (.gpr 6#5) (.Offset (.gpr 29#5) 0xffffffffffffffe8#64)
    (B + BitVec.ofNat 64 40) (fun _ => p.out.1) (fun _ => p.inp.1)
    (by rfl) rfl (by omega) (by omega) (fun b => hG.good b) (fun b => rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg (by rfl)]
      simp (config := { decide := true }) only [rd_write_q853x, ↓reduceIte]
      rw [hX.r29 b, show B + 64#64 + 0xffffffffffffffe8#64 = B + BitVec.ofNat 64 40 by bv_omega])
    (fun b => rwX b 40 (by omega)) (fun b => by rw [nf8]; exact rwX b 48 (by omega))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q853x, ↓reduceIte]
      exact hX.rs.r21 b)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q853x, ↓reduceIte]
      exact hX.r6 b) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((Wrote.refl_q853x (InRange B 112) (X b).mem).then64_q853x p.out.1 (ins 40 8 (by omega))
    (rwX b 40 (by omega))).then64_q853x p.inp.1 (ins 48 8 (by omega)) (rwX b 48 (by omega))
  have gd1 : ∀ b, Code (((X b).mem.write64 (B + BitVec.ofNat 64 40) p.out.1).write64
      (B + BitVec.ofNat 64 48) p.inp.1) := fun b => g1 b _ (w1 b)
  -- sub x1, x29, #0x18
  refine stepA_q853x 0x1005464#64 0x4464 (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 1#5 (t.regs.read 29#5 - (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => exec_subiW _ _ _ _ rfl rfl) ?_
  -- add x3, x21, x22
  refine stepA_q853x 0x1005468#64 0x4468 (.addSubShift .W64 .ADD (.gpr 3#5) (.gpr 21#5) (.gpr 22#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 21#5 + t.regs.read 22#5),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- mov w2, #1
  refine stepA_q853x 0x100546c#64 0x446c (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => exec_movz32_q853x _ _ _ rfl) ?_
  -- mov x4, x19
  refine stepA_q853x 0x1005470#64 0x4470 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 4#5 (t.regs.read 19#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q853x _ _ _ rfl rfl) ?_
  -- mov x6, x8
  refine stepA_q853x 0x1005474#64 0x4474 (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 8#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 6#5 (t.regs.read 8#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q853x _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #0x18]
  refine stepStp_q853x 0x1005478#64 0x4478 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x18#64)
    (B + BitVec.ofNat 64 24) (fun _ => p.ad.1) (fun _ => len64 p.ad.2)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0x18#64) (fun b => ea_sp (hG.sp b) 0x18#64)
    (fun b => (w1 b).rwN_q853x (rwX b 24 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN_q853x (rwX b 32 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q853x, ↓reduceIte])
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q853x, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64_q853x p.ad.1 (ins 24 8 (by omega))
    (rwX b 24 (by omega))).then64_q853x (len64 p.ad.2) (ins 32 8 (by omega)) (rwX b 32 (by omega))
  -- mov w9, #1
  refine stepA_q853x 0x100547c#64 0x447c (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 9#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => exec_movz32_q853x _ _ _ rfl) ?_
  -- add x10, sp, #0x18
  refine stepA_q853x 0x1005480#64 0x4480 (.addSubImm .W64 .ADD (.gpr 10#5) .sp 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.sp + (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => exec_addfromsp_q853x _ _ _ rfl) ?_
  -- stur x22, [x29, #-8]
  refine stepStr_q853x 0x1005484#64 0x4484 .X64 (.gpr 22#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64)
    (B + BitVec.ofNat 64 56) (fun _ => len64 p.inp.2)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w2 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide)) (fun b => rfl)
    (fun b => by
      rw [ea_uns (by rfl)]
      simp (config := { decide := true }) only [rd_write_q853x, ↓reduceIte]
      rw [hX.r29 b, show B + 64#64 + 0xfffffffffffffff8#64 = B + BitVec.ofNat 64 56 by bv_omega])
    (fun b => (w2 b).rwN_q853x (rwX b 56 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q853x, ↓reduceIte]
      exact hX.rs.r22 b) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64_q853x (len64 p.inp.2) (ins 56 8 (by omega)) (rwX b 56 (by omega))
  -- stp x10, x9, [sp]
  refine stepStp_q853x 0x1005488#64 0x4488 (.gpr 10#5) (.gpr 9#5) (.Offset .sp 0#64)
    (B + BitVec.ofNat 64 0) (fun _ => B + BitVec.ofNat 64 24) (fun _ => 1#64)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w3 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0#64) (fun b => ea_sp (hG.sp b) 0#64)
    (fun b => (w3 b).rwN_q853x (rwX b 0 (by omega)))
    (fun b => by rw [nf8]; exact (w3 b).rwN_q853x (rwX b 8 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q853x, ↓reduceIte]
      rw [hG.sp b]; rfl)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q853x, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64_q853x (B + BitVec.ofNat 64 24) (ins 0 8 (by omega))
    (rwX b 0 (by omega))).then64_q853x 1#64 (ins 8 8 (by omega)) (rwX b 8 (by omega))
  -- bl EVP_AEAD_CTX_sealv
  refine stepA_q853x 0x100548c#64 0x448c (.bl 0x4c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x4c#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_bl_q853x _ _) ?_
  refine reach_named fun U hU => ?_
  refine atCallS_q853x hk hH hErr hS hM H hX hle (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b i h1 h2 => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_)
  · subst hU; exact ⟨g1 b _ (w4 b), (hG.good b).2.1, (hG.good b).2.2⟩
  · subst hU; rfl
  · subst hU; exact hG.sp b
  · subst hU; rfl
  · subst hU; rfl
  · subst hU; rfl
  · subst hU; rfl
  · subst hU; rfl
  · subst hU
    have n : ∀ d : BitVec 5, d.toNat < 11 → i ≠ d := by rintro d hd rfl; omega
    simp only [rd_write_q853x, h2, n 1#5 (by decide), n 2#5 (by decide), n 3#5 (by decide),
      n 4#5 (by decide), n 6#5 (by decide), n 8#5 (by decide), n 9#5 (by decide),
      n 10#5 (by decide), ↓reduceIte]
  · subst hU
    simp (config := { decide := true }) only [rd_write_q853x, ↓reduceIte]
    refine ⟨hX.r0 b, ?_, trivial, ?_, hX.rs.r19 b, h5 b, hX.r4 b, hX.r7 b⟩
    · rw [hX.r29 b]; bv_omega
    · rw [hX.rs.r21 b, hX.rs.r22 b]
  · subst hU; simp (config := { decide := true }) only [rd_write_q853x, ↓reduceIte]
  · subst hU; rfl

end

end Q798.SealW
end

theorem solution : type_of% @Q798.SealW.callS_q853x_oai := @Q798.SealW.callS_q853x_oai
