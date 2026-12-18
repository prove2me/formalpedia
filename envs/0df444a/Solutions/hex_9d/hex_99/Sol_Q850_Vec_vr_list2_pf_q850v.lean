-- Prove2me | solution 1 for Q850.Vec.vr_list2_pf_q850v
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T21:39:37.847209+00:00
-- url     : https://prove2.me/submissions/1716d95f-ffb4-42e8-94ba-7bccc1936431

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_54.hex_0b.Def_Q850V000

section
-- module Solutions.Q850V3.Q810D.Q786.Common
/-!
# q786 (copied from q771): determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

set_option maxRecDepth 100000

namespace Q786

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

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

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Mem
/-!
# q786 (copied from q771): reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TExec
/-!
# q786: lockstep execution of two runs to an arbitrary stop (the driver's token)

`TReach k St S Q`: the two states `S false`, `S true` run, each to the first state where its stop
`St b` holds, with constant-time equivalent effect traces, to states satisfying `Q`. This is
q771's `Reach` (calls, stop `NStop`) with the stop a parameter, so that `main`'s token code, which
stops at `TokStop` and runs inside `main`, can be executed the same way.

- `TReach.done`, `tstep` (one instruction, the same in both runs, same clean effects), `tstepA`
  (no effects of its own), `tstepLdr`, `tstepStr`;
- `treach_call`: an inner call under its `CtCallOut` contract (its `StaysNested` keeps its states
  off any stop whose running states are in `main`);
- `ctRun_of_treach`: the `CtRun` of the code from `entry` to `stop`, from `TReach` of every
  admissible pair.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

theorem ctTraceEquiv_append {a b c d : List Effect} (h1 : ctTraceEquiv a b)
    (h2 : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  obtain ⟨t, ha, hb⟩ := h1
  obtain ⟨u, hc, hd⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ha hc, app _ _ _ _ hb hd⟩

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) :=
  ctTraceEquiv_append (ctTraceEquiv_of_clean hc) h

variable {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
  {Q : (Bool → State) → Prop}

/-- One instruction, the same in both runs, with the same clean effects. -/
theorem tstep (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, ctTraceEquiv_prefix hcl' hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
    rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
  have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-- A DIT-covered instruction without effects of its own. -/
theorem tstepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  refine tstep pcv o i [] f hdec ha ho h4 hi hg hpc hns hx (fun b => ?_) clean_nil h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

/-- A load from readable memory, the same address in both runs. -/
theorem tstepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : TReach k St (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) h
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- A store to writable memory, the same address in both runs. -/
theorem tstepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : TReach k St (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_write _ _) h
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-! ## Inner calls -/

theorem step_running' {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running' hs)) hs (ih h2)

theorem runTo_of_reaches {prog : Program} {stop : State → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun s _ => stop s) s tr) :
    ∃ t a, RunTo prog stop s t a := by
  induction h with
  | here h => exact ⟨_, _, .here h⟩
  | @step s _ _ hp _ ih =>
    by_cases c : stop s
    · exact ⟨_, _, .here c⟩
    obtain ⟨s', hs⟩ := hp
    obtain ⟨t, a, r⟩ := ih s' hs
    exact ⟨t, _, .step c hs r⟩

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A run to `CallStop` that stays nested is a run to `NStop`. -/
theorem nrun_of_staysNested {prog : Program} {t v : State} {tr : List Effect}
    (hn : StaysNested prog t) (h : RunTo prog (CallStop t) t v tr) :
    RunTo prog (NStop t) t v tr := by
  have := hn v tr h
  -- `StaysNested`'s stop is literally `NStop t`
  exact this

/-- An inner call made by both runs at `T` under the contract `hc`, its admissible pair: the
callee runs to its return (or the end of the process) without meeting the outer stop, and the
outer runs continue from there. -/
theorem treach_call {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {T : Bool → State}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, ImageLoaded (T b)) (hns : ∀ b, ¬ CallStop (T b) (T b))
    (hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites entry ∧ Pre p (T b))
    (hlow : LowEq (secIn p) (T false) (T true))
    (hst : ∀ b, MainStop (St b) (T b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  -- each run exists (the contract's reachability, at the pair `(T b, T b)`)
  have hex : ∀ b, ∃ U tr, RunTo (kernelProgram k) (CallStop (T b)) (T b) U tr := fun b =>
    runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b) (hns b)
      (hpre b) (hpre b) (lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, RunTo (kernelProgram k) (CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  obtain ⟨tr', S', hr', hcl', hq'⟩ := h w U (fun b => runTo_stop (rU b))
    (fun b => by cases b <;> assumption) hlowU (fun b => by cases b <;> assumption)
  refine ⟨fun b => trs b ++ tr' b, S', fun b => ?_, ctTraceEquiv_append heq hcl', hq'⟩
  have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b)
  refine runTo_compose (nrun_of_staysNested hn (rU b)) (fun u hu hr hs => ?_) (hr' b)
  rcases hst b u hs hr with hm | hsp
  · exact hu (Or.inr (Or.inr hm))
  · exact hu (Or.inr (Or.inl hsp))

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Dispatch
/-!
# q786: leaf calls from `main` inside a token (the dispatch chain's `strncmp`/`strcmp`)

`CallInv env p s₀ S R`: both runs at `main`'s stack pointer, the image loaded, the shared
environment, memory changed since the token's entry `s₀` only in the scratch stack and the extra
bytes `R` (permissions and VM metadata not at all), the operating-system state and the thread
pointer unchanged, and the two runs low-equivalent for the token's secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem metaReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) : m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p, v⟩, c⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, c'⟩ <;>
    rw [h1] at hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  rw [hv]

theorem isRw_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp.trans h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem isReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) : IsReadable m' a :=
  ⟨by rw [hp]; exact h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (hs : S.Sub T) (h : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hl, hh, hf, hp, hv, hm, rest⟩ := h
  obtain ⟨sr, sl, sh, sf, sm⟩ := hs
  exact ⟨fun i hi => hr i (fun h => hi (sr i h)), fun i hi => hl i (fun h => hi (sl i h)),
    fun i hi => hh i (fun h => hi (sh i h)), fun hi => hf (fun h => hi (sf h)), hp, hv,
    fun a ha => hm a (fun h => ha (sm a h)), rest⟩

/-- Registers outside `S`'s secret ones that hold equal values may be made public. -/
theorem lowEq_pubRegs {S : Secrets} {s₁ s₂ : State} (P : BitVec 5 → Prop)
    (hP : ∀ i, P i → s₁.regs.read i = s₂.regs.read i) (h : LowEq S s₁ s₂) :
    LowEq { S with regs := fun i => S.regs i ∧ ¬ P i } s₁ s₂ := by
  obtain ⟨hr, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases hp : P i
  · exact hP i hp
  · exact hr i (fun h => hi ⟨h, hp⟩)

theorem inWritableImage_inImage {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h
  unfold InImage InRange
  have e1 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e2 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  have e3 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1, e2] at h; rw [e3]
  omega

/-- `EnvOk` survives a call that keeps the environment. -/
theorem envOk_of_kept {s₀ s : State} (h : EnvOk s₀) (hk : EnvKept s₀ s) : EnvOk s :=
  ⟨hk.1.trans h.1, fun a ha =>
    isRw_of_pv (hk.2.1 a (inWritableImage_inImage ha)).1 (hk.2.1 a (inWritableImage_inImage ha)).2
      (h.2.1 a ha),
   fun a ha => (hk.2.2 a (Or.inr (Or.inr (Or.inl ha)))).trans (h.2.2 a ha)⟩

theorem memFrame_trans {A B : BitVec 64 → Prop} {s₁ s₂ s₃ : State} (h1 : MemFrame A s₁ s₂)
    (h2 : MemFrame B s₂ s₃) : MemFrame (fun a => A a ∨ B a) s₁ s₃ := by
  intro a ha
  have a1 := h1 a (fun h => ha (Or.inl h))
  have a2 := h2 a (fun h => ha (Or.inr h))
  exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩

theorem memFrame_mono {A B : BitVec 64 → Prop} {s₁ s₂ : State} (h : MemFrame A s₁ s₂)
    (hab : ∀ a, A a → B a) : MemFrame B s₁ s₂ :=
  fun a ha => h a (fun h' => ha (hab a h'))

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Frame
/-!
# q786: `DrvMem` survives code that writes only `main`'s frame and the scratch stack

`drvMem_of_frame`: from `DrvMem` at `s₀`, a later state with the same permissions, VM metadata,
operating-system state, thread pointer and stack pointer, whose bytes differ only in `main`'s frame
and the scratch stack below it, satisfies `DrvMem` for the same parameter. (The representations
`HInv` and `EInv` are carried by the families' `frame` clauses.) This covers every stretch of a
token between calls that change other memory: `main`'s own stores to its locals, and leaf calls
that write only their own stack.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem toNat_add_ofNat (a : BitVec 64) (j : Nat) (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem readLe_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a n = readLe m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
    show (m'.read8 a).toNat + 256 * readLe m' (a + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hooks_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *
  omega

theorem exitBytes_image {a : BitVec 64} (h : ExitBytes a) : InImage a := by
  simp only [ExitBytes, ExitStatics, InRange, InImage, finiBoundsAddr, oflHeadAddr, oflLockAddr,
    stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr, BitVec.reduceAdd,
    BitVec.toNat_ofNat] at *
  omega

/-- A byte at offset `j < n` of a range `[x, x + n)` that does not wrap. -/
theorem inRange_off (x : BitVec 64) (n j : Nat) (hj : j < n) (hx : x.toNat + n ≤ 2 ^ 64) :
    InRange x n (x + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [toNat_add_ofNat x j (by omega)]
  omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Steps
/-!
# q786: the effects of the register and branch instructions `main`'s dispatch uses
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem exec_movx (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, shift64]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]
  rw [addWC_add]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_cbz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 false (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Probe
/-!
# q786: one probe of `main`'s dispatch chain

`mov x0, x27; adrp x1, 0x1000000; add x1, x1, #lit; mov w2, #n; bl strncmp; cbz w0, target`:
both runs call `strncmp(tok, lit, n)` and branch the same way on its public result.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

theorem tokLike_tokStop (s : Bool → State) : TokLike (fun b => TokStop (s b)) := by
  intro b u h hr
  rcases h with ⟨-, -, (⟨h, -⟩ | h)⟩ | ⟨c, h⟩ | ⟨c, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

theorem mainStop_of_tokLike {St : Bool → State → Prop} (h : TokLike St) (sp : BitVec 64) :
    ∀ b, MainStop (St b) sp := by
  intro b u hs hr
  left
  rcases h b u hs hr with e | e <;> rw [e] <;> unfold InMain <;> decide

theorem not_stop {St : Bool → State → Prop} (h : TokLike St) {u : State} {b : Bool}
    (hr : u.status = .Running) (h1 : u.pc ≠ loopHead) (h2 : u.pc ≠ mainEpilogue) : ¬ St b u :=
  fun hs => (h b u hs hr).elim h1 h2

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Lits
/-!
# Strings the dispatch compares: literals in read-only data, the token on the command line

`CStrAt` facts for the dispatch's `strncmp`/`strcmp` arguments, their transport along a
`MemFrame`, and the secrecy facts (`drvSec` memory is off the image and off the command line).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `CStrAt` along a memory frame that misses the string. -/
theorem cstrAt_frame {fp : BitVec 64 → Prop} {s₀ s : State} {a : BitVec 64} {u : Bytes}
    (hf : MemFrame fp s₀ s) (h : CStrAt s₀.mem a u)
    (hd : ∀ j, j ≤ u.length → ¬ fp (a + BitVec.ofNat 64 j)) : CStrAt s.mem a u := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [← h.2.2.1]; unfold readBytes
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.mp hj
    exact (hf _ (hd j (by omega))).2.2
  · intro j hj
    obtain ⟨hp, hv, -⟩ := hf _ (hd j hj)
    obtain ⟨⟨q, hq, hr⟩, hm⟩ := h.2.2.2 j hj
    refine ⟨⟨q, by rw [hp]; exact hq, hr⟩, ?_⟩
    rw [metaReadable_of_pv hp hv]; exact hm

theorem cstr_tok (p : DrvArgs) : cstr (p.args.getD (p.i - 1) []) = tokStr p ++ [0#8] := by
  unfold cstr tokStr DrvArgs.tok; rw [List.getD_eq_getElem?_getD]

theorem tokStr_nz (p : DrvArgs) : ∀ b ∈ tokStr p, b ≠ 0#8 := by
  intro b hb
  unfold tokStr at hb
  have := List.all_takeWhile (p := fun x : BitVec 8 => decide (x ≠ 0#8)) (l := p.tok)
  rw [List.all_eq_true] at this
  simpa using this b hb

/-- The token is a C string on the command line, and every byte of it is command line. -/
theorem tok_cstrAt {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : DrvArgs}
    {s : State} (hd : DrvMem H E env p s) (hi1 : 1 ≤ p.i) (hi2 : p.i ≤ p.args.length) :
    CStrAt s.mem (tokAddr p) (tokStr p) ∧
      readLe s.mem (p.argv + BitVec.ofNat 64 (8 * p.i)) 8 = (tokAddr p).toNat ∧
      ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, -, hb48, -⟩ := hd
  obtain ⟨hlen, hj, hrd⟩ := hav
  have hlt : p.i - 1 < p.argp.length := by omega
  have ht : tokAddr p = p.argp[p.i - 1]'hlt := by
    unfold tokAddr; rw [List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨hle, hbytes⟩ := hj (p.i - 1) hlt
  have hcl := cstr_tok p
  have hlen' : (cstr (p.args.getD (p.i - 1) [])).length = (tokStr p).length + 1 := by
    rw [hcl, List.length_append, List.length_singleton]
  have hmem : ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
    intro a ha
    refine Or.inr ⟨p.i - 1, hlt, ?_⟩
    rw [hlen', ← ht]; exact ha
  have h48 := hb48 (p.i - 1) hlt
  rw [hlen', ← ht] at h48
  refine ⟨⟨by omega, tokStr_nz p, ?_, ?_⟩, ?_, hmem⟩
  · rw [← hlen', ht, hbytes, hcl]
  · intro j hj
    apply hrd; apply hmem
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [ht, ← hle]; congr 2; congr 1; omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Entry
/-!
# q786: the token's entry and the dispatch invariant `DAt`

From an admissible entry pair (`TokEntry`) at the loop head: the stack facts every call needs,
`CallInv` at the start, and `DAt` (the dispatch invariant: `CallInv`, the `pc`, the callee-saved
registers as at entry except `x27`, which holds the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tokEntry_drvMem {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvMem H E env p (s b) := (h.2.2.2.2.1 b).1.1

theorem tokEntry_drvAt {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvAt H E env p (s b) := (h.2.2.2.2.1 b).1

/-- The stack facts from the driver's state. -/
theorem stack_facts {s : State} (hd : DrvMem H E env p s) :
    (∀ a, DrvScratch p a → IsRw s.mem a ∧ ¬ InImage a) ∧
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat ≤ 2 ^ 48 ∧ p.sp.toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, hal, hlo, h48⟩ := hd
  refine ⟨fun a ha => ⟨(hreg a (Or.inr ha)).2, env.others_offImage a (hreg a (Or.inr ha)).1⟩,
    hlo, by simp only [mainFrameSize] at h48; omega, hal⟩

/-- The token's string, at any point of the dispatch. -/
theorem tok_at {s : Bool → State} (h : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hR : ROk p R) {U : Bool → State} (hU : CallInv p s U R) (b : Bool) :
    CStrAt (U b).mem (tokAddr p) (tokStr p) := by
  have hd := tokEntry_drvMem h b
  have hi := tokEntry_drvAt h b
  obtain ⟨ht, -, hm⟩ := tok_cstrAt hd hi.2.2.2.2.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2
  refine cstrAt_frame (hU.fr b) ht (fun j hj => ?_)
  have ha : ArgvMem p (tokAddr p + BitVec.ofNat 64 j) := by
    apply hm; unfold InRange
    rw [toNat_add_ofNat _ _ (by have := ht.1; omega)]; omega
  rintro (hs | hr)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdisj, -⟩ := hd
    exact hdisj _ (Or.inr hs) ha
  · exact (hR _ hr).1 ha

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Head
/-!
# q786: the loop head: `ldr x27, [x25, x24, lsl #3]` and the first probe (`strncmp(tok, "new:", 4)`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

theorem shl3 (i : Nat) : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 2 ^ 3 = 8 from rfl, Nat.mul_comm 8 i, Nat.mod_mul_mod]

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Store
/-! # q786: an 8-byte store of a public value inside the frame `R` keeps `CallInv` -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem vmMeta_write8_of {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : m.metaReadable a = true)
    (x : BitVec 64) : (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    unfold Mem.vmMeta Mem.write8
    unfold Mem.metaReadable at h
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩
    · rfl
    · rfl
    · rw [hc] at h
      simp only [VmMeta.readable, VmMeta.onWrite, Bool.not_eq_true'] at h ⊢
      cases w; simp only at h ⊢; rw [h]
  · exact vmMeta_write8_ne m a x v e

theorem write64_pv {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : RwN m a 8) (x : BitVec 64) :
    (m.write64 a v).perm x = m.perm x ∧ (m.write64 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 8 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 8 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write64
  refine step _ 7 _ (by omega) (step _ 6 _ (by omega) (step _ 5 _ (by omega) (step _ 4 _ (by omega)
    (step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))))))) x

theorem read8_write64_congr {m m' : Memory} (a v x : BitVec 64) (h : m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8, h]

theorem off_of_ne {x a : BitVec 64} (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : Off x a 8 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 8 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Tail
/-!
# q786: generic dispatch steps (`dstep`, `pstep`) and the frame slot `main` writes

`dstep`: one pure instruction writing a low register (`x0`–`x18`) in both runs, in terms of
`DAt`. `pstep`: one pure instruction changing only `pc`. `slot p`: the local at `sp + 0x70`
(`stur x24, [x29, #-0x30]`), the only memory the dispatch writes outside the calls.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop}

theorem slot_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainLocals p a := by
  unfold slot InRange at h
  unfold MainLocals InRange mainLocalsSize
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem slot_mainFrame {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainFrame p a := by
  have := slot_mainLocals h48 h
  unfold MainLocals InRange mainLocalsSize at this
  unfold MainFrame InRange mainFrameSize
  omega

theorem rOk_slot {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {u : State}
    (hd : DrvMem H E env p u) : ROk p (slot p) := by
  intro a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -, -, -, h48⟩ := hd
  have hf := slot_mainFrame h48 ha
  exact ⟨hdisj a (Or.inl hf), env.others_offImage a (hreg a (Or.inl hf)).1⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Kept
/-!
# q786: the driver's state across a heap or queue call (`drvMem_gen`)

`drvMem_of_frame` generalised: the next parameter may change the live blocks, the credits and
the queue, and the frame is the one a heap or queue call gives (bytes kept in `others` outside
main's frame and scratch, in the image outside the allocator's, queue's and `errno`'s statics,
and in the live blocks the queue does not own).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem live_disj {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e f : BitVec 64 × Nat} (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f) :
    ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a := by
  induction L with
  | nil => cases he
  | cons h t ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp he with rfl | he'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact absurd rfl hne
      · exact hp.1 f hf'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact fun a ha hb => hp.1 e he' a hb ha
      · exact ih hp.2 he' hf'

/-- A live block outside the queue's: its bytes are not the queue's. -/
theorem notInO {p : DrvArgs} (hB : DrvBlocks p)
    (hp : p.L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e : BitVec 64 × Nat} (he : e ∈ p.L) (hno : e ∉ p.O) {a : BitVec 64} (ha : InRange e.1 e.2 a) :
    ¬ InLive p.O a := by
  rintro ⟨f, hf, hfa⟩
  exact live_disj hp he (hB.2.2.1 f hf) (fun h => hno (h ▸ hf)) a ha hfa

/-- A static range is kept. -/
theorem kept_range (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j) := by
  intro j hj
  have e := toNat_add_ofNat x j (by omega)
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [e, BitVec.toNat_ofNat]
  omega

/-- Every byte of a kept static range. -/
theorem kept_in (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ a, InRange x n a → KeptImg a := by
  intro a ha
  unfold InRange at ha
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [BitVec.toNat_ofNat]
  omega

theorem kept_le {m m' : Memory} (x : BitVec 64) (n : Nat)
    (hk : ∀ a, KeptImg a → m'.read8 a = m.read8 a) (hr : ∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j)) :
    readLe m' x n = readLe m x n :=
  readLe_congr fun j hj => hk _ (hr j hj)

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TailExec
/-! # q786: exec lemmas for the next-token tail (`ldp`, `mov w0, wzr`, `cmp`, `b.ne`, `b`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, awc_sub]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_ne (x y : BitVec 64) : ConditionHolds .NE (cmp64 x y) = decide (x ≠ y) := by
  show (!(cmp64 x y).z) = _
  rw [cmp64_z, ← decide_not]

theorem exec_cmpx (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := cmp64 (s.regs.read n) (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, hm, shift64, cmp64,
    CpuState.setPState]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rfl

theorem exec_b (s : State) (off : BitVec 64) : execInstPure (.b off) s = { s with pc := s.pc + off } :=
  rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-- `ldp x_d1, x_d2` of two doublewords without write-back, the same address in both runs. -/
theorem tstepLdp {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : TReach k St (fun b => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) (S b)) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) s)
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b, ldpS]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q788.Exec
/-!
# q788: exec lemmas for `write_u64`, `aead_of` and the `query:` command
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

theorem exec_subsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) s
      = { s with sp := s.sp - imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [awc_sub]

theorem exec_addsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) s
      = { s with sp := s.sp + imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add]

theorem exec_addspr (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp + imm.setWidth 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rw [addWC_add]

theorem exec_cbz64 (s : State) (off : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.cbz .W64 false (.gpr d) off) s
      = { s with pc := if s.regs.read d = 0#64 then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : s.regs.read d = 0#64
  · simp only [if_pos hz]
    rw [if_pos (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl
  · simp only [if_neg hz]
    rw [if_neg (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl

theorem exec_subr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [awc_sub]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem exec_movxzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, shift64]

theorem exec_stp (s : State) (a c : BitVec 5) (off ea : BitVec 64)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off)) s
      = { s with mem := (s.mem.write64 ea (s.regs.read a)).write64 (ea + 8#64) (s.regs.read c), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, ha, hc, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC]

theorem eff_stp (s s' : State) (a c : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false]

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.WriteU64
/-!
# q788: `write_u64` (`0x1003718`) called from `main` inside a token

```
1003718 sub sp, sp, #0x30          1003748 cmp x0, #0
100371c stp x20, x19, [sp, #32]    100374c add x19, x19, x0
1003720 add x19, sp, #0x8          1003750 sub x20, x20, x0
1003724 mov w20, #0x8              1003754 b.gt 0x1003734
1003728 stp x29, x30, [sp, #16]    1003758 mov w0, wzr
100372c add x29, sp, #0x10         100375c ldp x20, x19, [sp, #32]
1003730 str x0, [sp, #8]           1003760 ldp x29, x30, [sp, #16]
1003734 mov w0, #0x1               1003764 add sp, sp, #0x30
1003738 cbz x20, 0x100375c         1003768 ret
100373c mov x1, x19
1003740 mov x2, x20
1003744 bl write
```
`write(1, buf, 8)` returns 8 (`IoOk.write`), so the loop runs once and `write_u64` returns 1.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem spAligned_of {x : BitVec 64} (h : x.toNat % 16 = 0) :
    ((x &&& 0b1111#64) == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem q_add8 (q : BitVec 64) (o : Nat) : q + BitVec.ofNat 64 o + 8#64 = q + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]


end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.TokSupp
/-!
# q788: the driver's state across a change of the output trace, its interpreter representation
across a frame, and the token's bytes
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- A byte of a C string. -/
theorem cstr_byte {m : Memory} {a : BitVec 64} {bs : Bytes} (h : CStrAt m a bs) (j : Nat)
    (hj : j ≤ bs.length) : (bs ++ [0#8])[j]? = some (m.read8 (a + BitVec.ofNat 64 j)) := by
  rw [← h.2.2.1]
  unfold readBytes
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrCall
/-!
# q796: an error-queue call from `main` (`ERR_clear_error`, `ERR_get_error`)

`errArgs p`: the queue call's public parameter at the token's parameter `p` (the token's secrets,
its blocks, credits and queue). `errNext p N Q'`: the token's parameter after the call, with the
first-use blocks `N` (now nonempty by `FreshBlock`'s `0 < n`) added to the live blocks and the
queue's, the credits of a first use spent, and the queue `Q'`.

- `errPre_of`: the queue call's precondition from the driver's state and the token's credits;
- `drvBlocks_errNext`: `DrvBlocks` after the call (the first-use blocks are fresh and nonempty);
- `errPost_facts`: what the token's postcondition needs after the call (frame, credits, `DrvMem`
  at the next parameter, the interpreter view, `main`'s frame kept).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

/-- A context object lies in a live block outside the queue's. -/
theorem ctxObj_live {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {x : SlotPub} (hx : x ∈ p.ctxs) {a : BitVec 64} (ha : CtxObj x.q a) :
    InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hlive := hl.2 _ hL
  have hin : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
    obtain ⟨hq, a1, a2⟩ := ha
    have hb := hlive.1
    unfold ctxBlock at hb ⊢
    unfold InRange
    simp only at hb ⊢
    have hq8 : 8 ≤ x.q.toNat := by
      rcases Nat.lt_or_ge x.q.toNat 8 with hlt | hge
      · exfalso
        rw [BitVec.toNat_sub] at hb
        simp only [BitVec.toNat_ofNat] at hb
        have := x.q.isLt
        rw [Nat.mod_eq_of_lt (by omega)] at hb
        simp only [ctxSize] at hb
        omega
      · exact hge
    have he : (x.q - 8#64).toNat = x.q.toNat - 8 := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := x.q.isLt
      omega
    rw [he]
    constructor <;> omega
  exact ⟨⟨_, hL, hin⟩, notInO dB hl.1 hL hnO hin⟩

theorem inRange_self {x : BitVec 64} {n : Nat} (h : 0 < n) : InRange x n x := by
  unfold InRange; omega

/-- `main`'s frame is apart from the scratch stack. -/
theorem mainFrame_not_scratch {a : BitVec 64} (h : MainFrame p a) : ¬ DrvScratch p a := by
  unfold MainFrame InRange at h
  unfold DrvScratch stackBelow
  omega

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.WriteMain
/-!
# q796: `write(1, sp + 0x98, n)` from `main`'s own frame (`n ≤ 8`)

The `err` command and the shared status block write their bytes from `main`'s local at
`x29 - 8 = sp + 0x98`. `wm_call` crosses the call under `CallInv` (adapted from q788's `wu_call`,
whose buffer is in `write_u64`'s frame).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem pc_add4 (x : BitVec 64) (o : Nat) (h : x = BitVec.ofNat 64 (0x1001000 + o)) :
    x + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [h, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrTail
/-!
# q796: the `err` command after `ERR_get_error` (`0x1002618` to the next-token tail)

```
1002618 sub  x24, x29, #8
100261c mov  w25, #4
1002620 stur w0, [x29, #-8]
1002624 cbz  x25, 1002684        ; write_all(sp + 0x98, 4): one write of 4 bytes
...     (the loop of `wloop`)
1002684 mov  x25, x19
1002688 b    1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem addWC_sub96 (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem exec_subi96 (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub96]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse0
/-!
# q796: instruction lemmas for the driver's parsers (`slot_field`, `field`)
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem exec_subwI (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (subwI (s.regs.read n) imm), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    subwI, evalAddSub]
  try rfl

theorem exec_cmpwI (s : State) (op : AddSubOp) (hop : op = .SUBS ∨ op = .ADDS) (n : BitVec 5)
    (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 op .xzr (.gpr n) imm false) s
      = { s with pstate := flagsWI op (s.regs.read n) imm, pc := s.pc + 4#64 } := by
  rcases hop with rfl | rfl <;>
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn,
    Bool.false_eq_true, if_false, flagsWI, evalAddSub] <;> try rfl

theorem exec_andwI (s : State) (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) s
      = { s with regs := s.regs.write d (andwI (s.regs.read n) mask), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    andwI, evalLogical]
  try rfl

theorem exec_eorI (s : State) (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .EOR (.gpr d) (.gpr n) mask) s
      = { s with regs := s.regs.write d (s.regs.read n ^^^ mask), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    evalLogical]
  try rfl

theorem exec_movz64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm hw) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_movk64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVK (.gpr d) imm hw) s
      = { s with regs := s.regs.write d ((s.regs.read d &&& ~~~(0xffff#64 <<< hw)) ||| imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_umulh (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr m) .xzr) s
      = { s with regs := s.regs.write d (BitVec.ofNat 64 ((s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64)), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execDataProc3, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false]
  have e : BitVec.truncate 64 ((BitVec.zeroExtend 128 (s.regs.read n) * BitVec.zeroExtend 128 (s.regs.read m)) >>> 64)
      = BitVec.ofNat 64 ((s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hx := (s.regs.read n).isLt
    have hy := (s.regs.read m).isLt
    have hp : (s.regs.read n).toNat * (s.regs.read m).toNat < 2 ^ 128 := by
      calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
        _ = 2 ^ 128 := by rfl
    have hq : (s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; calc _ < 2 ^ 128 := hp
        _ = 2 ^ 64 * 2 ^ 64 := by rfl
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := (s.regs.read n).toNat) (by omega),
      Nat.mod_eq_of_lt (a := (s.regs.read m).toNat) (by omega), Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt hq]
  rw [e]

theorem exec_lslv (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc2 .W64 .LSLV (.gpr d) (.gpr n) (.gpr m)) s
      = { s with regs := s.regs.write d (shift64 (s.regs.read n) .LSL (s.regs.read m).toNat), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execDataProc2, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false]
  try rfl

theorem exec_tstr (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := { n := (s.regs.read n &&& s.regs.read m).msb, z := (s.regs.read n &&& s.regs.read m) == 0#64, c := false, v := false }, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm, evalLogical, shiftVal, shift64]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, evalLogical, shiftVal, shift32]

theorem exec_madd' (s : State) (d rn rm ra : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (rn == 31#5) = false) (hm : (rm == 31#5) = false) (ha : (ra == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr rn) (.gpr rm) (.gpr ra)) s
      = { s with regs := s.regs.write d ((s.regs.read ra) + (s.regs.read rn) * (s.regs.read rm)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, hd, hn, hm, ha]

theorem exec_orrI (s : State) (d : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ORR (.gpr d) .xzr imm) s
      = { s with regs := s.regs.write d imm, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_ldrbPre (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n + off) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PreIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d ((s.mem.read8 (s.regs.read n + off)).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, ldVal]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse1
/-!
# q796: flags and byte facts for the parsers
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem cmp64_c' (x y : BitVec 64) : (cmp64 x y).c = decide (y.toNat ≤ x.toNat) := by
  have : (cmp64 x y).c
      = ((1#65 : BitVec 65) + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb := rfl
  rw [this, BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z' (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, addWC_sub96]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_hi' (x y : BitVec 64) : ConditionHolds .HI (cmp64 x y) = decide (y.toNat < x.toNat) := by
  show ((cmp64 x y).c && !(cmp64 x y).z) = _
  rw [cmp64_c', cmp64_z', Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.lt_of_le_of_ne h1 (fun e => h2 (BitVec.eq_of_toNat_eq e.symm))
  · intro h
    exact ⟨by omega, fun e => by rw [e] at h; omega⟩

/-- Every byte. -/
theorem byte_all {P : BitVec 8 → Prop} (h : ∀ n, n < 256 → P (BitVec.ofNat 8 n)) : ∀ c, P c := by
  intro c
  have := h c.toNat c.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem digit?_of {c : BitVec 8} (h : isDig c) : digit? c = some (c.toNat - 48) := by
  unfold digit?; exact if_pos h

theorem digit?_none {c : BitVec 8} (h : ¬ isDig c) : digit? c = none := by
  unfold digit?; exact if_neg h

theorem b_ne3a : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (c ≠ 0x3a#8) :=
  byte_all (by decide +kernel)

theorem b_cc : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = decide (isDig c) :=
  byte_all (by decide +kernel)

theorem b_and : ∀ c : BitVec 8, isDig c →
    andwI (zb8 c) 0x0000000f0000000f#64 = BitVec.ofNat 64 (c.toNat - 48) :=
  byte_all (by decide +kernel)

theorem b_hi3a : ∀ c : BitVec 8, ConditionHolds .HI (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (58 < c.toNat) :=
  byte_all (by decide +kernel)

theorem b_delim : ∀ c : BitVec 8, c.toNat ≤ 58 →
    ((shift64 1#64 .LSL (zb8 c).toNat &&& 0x0400100000000001#64) == 0#64) =
      decide (¬ (c = 0#8 ∨ c = 0x2c#8 ∨ c = 0x3a#8)) :=
  byte_all (by decide +kernel)

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfLoop
/-!
# q796: the digit loop of `slot_field` (`0x1003624`-`0x1003648`)

```
1003624 and   w14, w11, #0xf
1003628 sub   x11, x8, x14          ; x8 = 2^40 (MAXLEN)
100362c umulh x11, x11, x12         ; x12 = 0x199999999999999a: (2^40 - d) / 10
1003630 cmp   x9, x11
1003634 b.hi  1003608               ; overflow: return -1
1003638 madd  x9, x9, x13, x14      ; x13 = 10
100363c ldrb  w11, [x10, #1]!
1003640 sub   w14, w11, #0x30
1003644 cmp   w14, #0xa
1003648 b.lo  1003624
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem addr_succ (A : BitVec 64) (i : Nat) : A + BitVec.ofNat 64 i + 1#64 = A + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem tok_drop_cons {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) :
    (tokStr p).drop i = tb p i :: (tokStr p).drop (i + 1) := by
  unfold tb
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  exact List.drop_eq_getElem_cons hi

theorem tb_len (p : DrvArgs) : tb p (tokStr p).length = 0#8 := by
  unfold tb; simp

theorem tb_nz {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) : tb p i ≠ 0#8 := by
  have h := tok_drop_cons hi
  exact tokStr_nz p _ (List.mem_of_mem_drop (by rw [h]; exact List.mem_cons_self))

theorem tb_lt_of_nz {p : DrvArgs} {i : Nat} (hi : i ≤ (tokStr p).length) (h : tb p i ≠ 0#8) :
    i < (tokStr p).length := by
  rcases Nat.lt_or_ge i (tokStr p).length with h' | h'
  · exact h'
  · exfalso; apply h; rw [show i = (tokStr p).length by omega, tb_len]

theorem isDig_nz {c : BitVec 8} (h : isDig c) : c ≠ 0#8 := by
  intro e; subst e; unfold isDig at h; simp at h

/-- The overflow test of `slot_field`. -/
theorem sf_sub (d : Nat) (hd : d ≤ 9) :
    (0x10000000000#64 - BitVec.ofNat 64 d).toNat = 0x10000000000 - d := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]
  omega

theorem sf_umulh (d : Nat) (hd : d ≤ 9) :
    (BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
      (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64)).toNat = (0x10000000000 - d) / 10 := by
  rw [sf_sub d hd, show (0x199999999999999a#64 : BitVec 64).toNat = 0x199999999999999a from
    BitVec.toNat_ofNat _ _]
  have hq : (0x10000000000 - d) * 0x199999999999999a / 2 ^ 64 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
  omega

theorem madd_val (x d : Nat) (h : x * 10 + d < 2 ^ 64) :
    BitVec.ofNat 64 d + BitVec.ofNat 64 x * 10#64 = BitVec.ofNat 64 (x * 10 + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem digits_cons_dig {max x d : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = some d) (hle : ¬ x * 10 + d > max) :
    digits max x any (b :: bs) = digits max (x * 10 + d) true bs := by
  rw [digits, hb]; simp only [hle, if_false]

theorem digits_cons_nd {max x : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = none) : digits max x any (b :: bs) = some (x, any, b :: bs) := by
  rw [digits, hb]

theorem digits_nil' (max x : Nat) (any : Bool) : digits max x any [] = some (x, any, []) := by
  rw [digits]

theorem rws (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem rwn (r : RegFile) {d i : BitVec 5} (v : BitVec 64) (h : i ≠ d) : (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

theorem maxLen_eq : maxLen = 0x10000000000 := by unfold maxLen; rfl

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfCall
/-!
# q796: `slot_field` (`0x10035e8`), its exits and its whole contract
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem zx_ldb : ∀ e : BitVec 8,
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if false = true then BitVec.signExtend 64 e else BitVec.zeroExtend 64 e))
      = zb8 e := byte_all (by decide +kernel)

theorem cond_eq_z (q : PState) : ConditionHolds .EQ q = q.z := rfl

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagBase
/-!
# q796: the exits a parsing command needs

`epi_goal_R` / `malformed_R`: q786's malformed-token exit for a frame `R` inside `main`'s locals
(the parsers' cursor and outputs), not only the loop index's slot. `tag_fail`: `0x1001bb0` with
`w0 = 0`. `next_tail19`: q786's next-token tail without `x19` (the next token's `DrvAt` does not
constrain it; a command may keep its slot index there).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem locals_frame (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : MainLocals p a) :
    MainFrame p a := by
  unfold MainLocals InRange mainLocalsSize at h; unfold MainFrame InRange mainFrameSize; omega


end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagSpec
/-!
# q796: the specification side of `taglen:`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- After `Pre p n lit` (a literal without `0` of length `n`), the token starts with `lit`. -/
theorem tokStr_pre {p : DrvArgs} {n : Nat} {lit : Bytes} (hl : lit.length = n) (h0 : (0#8 : BitVec 8) ∉ lit)
    (hpre : (tokStr p ++ [0#8]).take n = (lit ++ [0#8]).take n) : ∃ r, tokStr p = lit ++ r := by
  have en : (lit ++ [0#8]).take n = lit := by rw [List.take_append_of_le_length (by omega), ← hl, List.take_length]
  rw [en] at hpre
  rcases Nat.lt_or_ge (tokStr p).length n with hlt | hge
  · exfalso
    rw [List.take_append, List.take_of_length_le (by omega)] at hpre
    obtain ⟨m, hm⟩ : ∃ m, n - (tokStr p).length = m + 1 := ⟨n - (tokStr p).length - 1, by omega⟩
    rw [hm] at hpre
    apply h0
    rw [← hpre]; simp
  · rw [List.take_append_of_le_length hge] at hpre
    exact ⟨(tokStr p).drop n, by rw [← hpre, List.take_append_drop]⟩

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.ApiCall
/-!
# q796: crossing a context-API call (`CtxOk`) from `main`

`secA p na`: the token's secrets with the first `na` argument registers public. `apiOf p na x`: a
context call's parameter on slot object `x` (callers override the shape fields with `{ · with … }`).
`apiPre_of`: `ApiPre` from `DrvMem`, the token's credits and the shape's own obligations.
`apiPost_facts`: after the call, as `errPost_facts` for the error queue: the token's frame, the
credits, `DrvMem` and the interpreter view at `errNext p w.1 w.2`, and `main`'s frame off `R`.
`apiSecOut_sub`: the call's secrets out are among the token's at the next parameter.
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- A context object lies in its block, past the block's 8-byte size prefix. -/
theorem ctxObj_block {y : SlotPub} (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {a : BitVec 64} (ha : CtxObj y.q a) :
    InRange (ctxBlock y).1 (ctxBlock y).2 a ∧ y.q.toNat ≤ a.toNat ∧
      (y.q - 8#64).toNat + 8 = y.q.toNat := by
  obtain ⟨hq, a1, a2⟩ := ha
  unfold ctxBlock at hb ⊢
  unfold InRange
  simp only at hb ⊢
  have hq8 : 8 ≤ y.q.toNat := by
    rcases Nat.lt_or_ge y.q.toNat 8 with hlt | hge
    · exfalso
      rw [BitVec.toNat_sub] at hb
      simp only [BitVec.toNat_ofNat] at hb
      have := y.q.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hb
      simp only [ctxSize] at hb
      omega
    · exact hge
  have he : (y.q - 8#64).toNat = y.q.toNat - 8 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := y.q.isLt
    omega
  rw [he]
  refine ⟨⟨by omega, ?_⟩, a1, by omega⟩
  simp only [ctxSize] at a2 ⊢
  omega

/-- The size prefix of a context's block is not the context object. -/
theorem ctxBlock_pre {y : SlotPub} (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {a : BitVec 64} (ha : InRange (y.q - 8#64) 8 a) : ¬ CtxObj y.q a := fun h => by
  obtain ⟨-, h1, h2⟩ := ctxObj_block hb h
  unfold InRange at ha
  omega

/-- Another live block's bytes are not the context object. -/
theorem ctxObj_other {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {y : SlotPub} (hy : ctxBlock y ∈ L) (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {e : BitVec 64 × Nat} (he : e ∈ L) (hne : e ≠ ctxBlock y) {a : BitVec 64}
    (ha : InRange e.1 e.2 a) : ¬ CtxObj y.q a := fun h =>
  live_disj hp he hy hne a ha (ctxObj_block hb h).1

/-- `drvMem_gen` when the call may also change the context object at `y.q`. -/
theorem drvMem_genCtx {prog : Program} (hH : HeapOk_v2 prog H) {s₀ s : State}
    (hd : DrvMem H E env p s₀) {y : SlotPub} (hy : y ∈ p.ctxs)
    (L' O' : Live) (b' n' t' : Nat) (Q' : List (BitVec 32))
    (hH' : H env L' p.R b' n' t' s) (hE' : E env O' Q' s)
    (hB' : DrvBlocks { p with L := L', b := b', n := n', t := t', O := O', Q := Q' })
    (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpk : ∀ a, env.others a ∨ InImage a ∨ (InLive p.L a ∧ ¬ InLive p.O a) →
      s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hbo : ∀ a, env.others a → ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hbi : ∀ a, KeptImg a → s.mem.read8 a = s₀.mem.read8 a)
    (hbl : ∀ a, InLive p.L a → ¬ InLive p.O a → ¬ CtxObj y.q a → s.mem.read8 a = s₀.mem.read8 a)
    (hfs : s.os.fs = s₀.os.fs) (htp : s.tpidrEl0 = s₀.tpidrEl0) :
    DrvMem H E env { p with L := L', b := b', n := n', t := t', O := O', Q := Q' } s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t s₀ dH
  have hlive := hl.2
  have hyL := (dB.2.2.2.2.1 y hy).1
  have hyO := (dB.2.2.2.2.1 y hy).2
  have hyb := (hlive _ hyL).1
  have nLive : ∀ e ∈ p.L, e ∉ p.O → e ≠ ctxBlock y → ∀ a, InRange e.1 e.2 a →
      s.mem.read8 a = s₀.mem.read8 a :=
    fun e he hno hne a ha => hbl a ⟨e, he, ha⟩ (notInO dB hl.1 he hno ha)
      (ctxObj_other hl.1 hyL hyb he hne ha)
  have nPre : ∀ a, InRange (y.q - 8#64) 8 a → s.mem.read8 a = s₀.mem.read8 a := fun a ha => by
    have hin : InRange (ctxBlock y).1 (ctxBlock y).2 a := by
      unfold ctxBlock InRange at *; simp only at hyb ⊢; omega
    exact hbl a ⟨_, hyL, hin⟩ (notInO dB hl.1 hyL hyO hin) (ctxBlock_pre hyb ha)
  have rdI : ∀ a, InImage a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inr (Or.inl hi))).1 (hpk a (Or.inr (Or.inl hi))).2 h
  have rdO : ∀ a, env.others a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have rwI : ∀ a, InImage a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inr (Or.inl hi))).1 (hpk a (Or.inr (Or.inl hi))).2 h
  have rwO : ∀ a, env.others a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hbo a (dAo a ha) (fun h => dDis a h ha)
  refine ⟨hst, hsp.trans d2, hH', hE', hB', ?_, ?_, ?_, ?_, ?_, ?_, dLe, dC0, ?_, ?_, dAb, dPb,
    hfs ▸ dIn, hfs ▸ dOut, fun a ha => ⟨(dReg a ha).1, rwO a (dReg a ha).1 (dReg a ha).2⟩, dAo,
    dDis, ?_, dAl, dLo, dHi⟩
  · -- the contexts' size prefixes
    intro x hx
    rw [← dPre x hx]
    obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
    have hb := (hlive _ hL).1
    by_cases hxy : ctxBlock x = ctxBlock y
    · have e : x.q - 8#64 = y.q - 8#64 := congrArg Prod.fst hxy
      rw [e]
      exact readLe_congr fun j hj => nPre _ (inRange_off _ _ _ hj
        (by simp only [ctxBlock] at hyb; omega))
    · exact readLe_congr fun j hj => nLive _ hL hnO hxy _ (inRange_off _ _ _
        (by simp [ctxBlock]; omega) (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rdI a (hooks_image ha) (dHk a ha).1, (hbi a (kept_in _ _ (by decide) a ha)).trans (dHk a ha).2⟩
  · exact ⟨htp.trans dEnv.1, fun a ha => rwI a (inWritableImage_inImage ha) (dEnv.2.1 a ha),
      fun a ha => (hbi a (kept_in vmlockAddr 8 (by decide) a ha)).trans (dEnv.2.2 a ha)⟩
  · rw [← dSl]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · rw [← dNs]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · rw [← dCap]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · -- the table's entries
    intro j hj
    have hcap : p.cap ≠ 0 := by simp only at hj dLe ⊢; omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := (dB.2.2.2.1 (p.tab, 16 * p.cap)
      (by simp [DrvArgs.tableBlock, hcap])).1
    have hTO : (p.tab, 16 * p.cap) ∉ p.O := (dB.2.2.2.1 (p.tab, 16 * p.cap)
      (by simp [DrvArgs.tableBlock, hcap])).2
    have hTy : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    have hb := (hlive _ hT).1
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      nLive _ hT hTO hTy _ (inRange_off _ _ _ (by simp only at hb hj ⊢; omega)
        (by simp only at hb ⊢; omega))
    have h0 := dEnt j hj
    revert h0
    cases p.slots[j]'hj with
    | none => intro h0; show s.mem.read8 _ = _; rw [tb 9 (by omega)]; exact h0
    | some x =>
      rintro ⟨e1, e2, e3⟩
      refine ⟨?_, by rw [tb 8 (by omega)]; exact e2, by rw [tb 9 (by omega)]; exact e3⟩
      rw [← e1]
      refine readLe_congr fun i hi => ?_
      have := tb i (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨a1, fun j hj => ⟨?_, ?_⟩, fun a ha => rdO a (dAo a ha) (a3 a ha)⟩
    · dsimp only at hj ⊢
      rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · dsimp only at hj ⊢
      refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj, ?_⟩)).trans (a2 j hj).2
      exact inRange_off _ _ _ hi (by have := dPb j hj; omega)
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j)) →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => kept_le x n hbi h
    refine ⟨fun a ha => rdI a (exitBytes_image ha) (x1 a ha), fun a ha => rwI a ?_ (x2 a ha), ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · revert ha; unfold InImage InRange oflLockAddr; simp only [BitVec.toNat_ofNat]; omega
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x3
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x4
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x5
    · rw [hbi _ ?_]
      · exact x6
      · exact kept_in (libcAddr + 3#64) 1 (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x7
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x8
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x9
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x10
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x11
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x12

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewX
/-!
# q804 `new:`: lockstep execution with an arbitrary secret set (`XI`)

`CallInv` fixes the secrets to the token's (`drvSec p false`). Once `secret` has read a key into
a fresh heap block, that block is secret too, and `CallInv` no longer holds. `XI S U` is the part
of `CallInv` that execution needs, for any secret set `S`: both runs good, image loaded, in the
shared environment, low-equivalent for `S`. Memory and operating-system facts are tracked by hand.

- `xi_regs`, `xstepR`: an effect-free instruction (registers, `sp`, `pc`, flags);
- `xi_mem`: any memory update keeping permissions, the protected image bytes, and public bytes;
- `xi_store64`, `xi_store8`, `xi_store32`: stores;
- `xstepLdr`: a load.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem afterClosed_drvSec (p : DrvArgs) : AfterClosed (drvSec p false) :=
  ⟨fun i h => by simp [drvSec]; omega, fun i h => h, fun _ => trivial, trivial⟩

/-! ## Registers -/

theorem xi_regs {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile)
    (spv pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true) :
    XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, hfl, l5, l6, l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- One effect-free instruction under `XI` (registers, stack pointer, `pc`, flags). -/
theorem xstepR {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (spv pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h : XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) hdec rfl
    ho h4 hi hcov hbase hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (xi_regs hX Rf spv pc' ps hpub hfl))

/-! ## Memory -/

theorem xi_mem {S : Secrets} {T : Bool → State} (h : XI S T) (m' : Bool → Memory) (pc' : BitVec 64)
    (hpv : ∀ b x, (m' b).perm x = (T b).mem.perm x ∧ (m' b).vmMeta x = (T b).mem.vmMeta x)
    (hprot : ∀ b x, Prot (T b).mem x → (m' b).read8 x = (T b).mem.read8 x)
    (hlow : ∀ a, ¬ S.mem a → (m' false).read8 a = (m' true).read8 a) :
    XI S (fun b => { T b with mem := m' b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  have notRw : ∀ b x (pm : Perm), (T b).mem.perm x = some pm → pm ≠ Perm.rw → ¬ IsRw (T b).mem x :=
    fun b x pm hp hne hrw => hne (Option.some.inj (hp.symm.trans hrw.1))
  refine ⟨fun b => ⟨fun i hi => ?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, fun b => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := (g b).1 i hi
    refine ⟨(hpv b _).1.trans c1, ?_⟩
    rw [hprot b _ (Or.inl (notRw b _ _ c1 (by decide)))]
    exact c2
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hne : r.perm ≠ Perm.rw := fun e => by rw [e] at hf; revert hf; decide
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inl (notRw b _ _ a1 hne))]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InGot (gotAddr + BitVec.ofNat 64 i) := by
        unfold InGot gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi ⊢
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inr (Or.inl hin))]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    exact ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha),
      fun a ha => (hprot b a (Or.inr (Or.inr ha))).trans (e3 a ha)⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, _, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a, hlow, l8, rfl, l10, l11, l12,
      l13, l14, l15⟩

theorem storeOk_of_off {m : Memory} {ea : BitVec 64} {n : Nat} (hw : RwN m ea n)
    (hni : ∀ i, i < n → ¬ InImage (ea + BitVec.ofNat 64 i)) : StoreOk m ea n := by
  refine ⟨hw, fun i hi => ⟨fun h => hni i hi ?_, fun h => hni i hi ?_⟩⟩
  · unfold InGot gotAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat, gotLen] at h ⊢; omega
  · unfold InVmlock InRange vmlockAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat] at h ⊢; omega

/-- A protected byte is not one of the stored bytes. -/
theorem prot_ne {m : Memory} {ea : BitVec 64} {n : Nat} (h : StoreOk m ea n) {x : BitVec 64}
    (hx : Prot m x) : ∀ i, i < n → x ≠ ea + BitVec.ofNat 64 i := by
  intro i hi e
  subst e
  rcases hx with h1 | h1 | h1
  · exact h1 (h.1 i hi)
  · exact (h.2 i hi).1 h1
  · exact (h.2 i hi).2 h1

theorem xi_store64 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 64)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 8)
    (hv : v false = v true ∨ ∀ i, i < 8 → S.mem (ea + BitVec.ofNat 64 i)) :
    XI S (fun b => { T b with mem := (T b).mem.write64 ea (v b), pc := pc' }) := by
  refine xi_mem h _ pc' (fun b x => write64_pv (v b) (hw b).1 x) (fun b x hx => ?_) (fun a ha => ?_)
  · exact read8_write64_off _ _ _ _ (off_of_ne (prot_ne (hw b) hx))
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write64_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hoff : Off a ea 8 := off_of_ne fun i hi e => ha (e ▸ hs i hi)
      rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
      exact h.low.2.2.2.2.2.2.1 a ha

end Q804.New

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A doubleword store under `XI`. -/
theorem xstepStr {S : Secrets} {T : Bool → State} (htl : TokLike St) (o : Nat) (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hw : ∀ b, RwN (T b).mem ea sz.bytes)
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : TReach k St (fun b => { T b with mem := (T b).mem.writeSized sz ea (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St T Q :=
  tstepStr _ o sz rt addr ea v hdec rfl ho h4 hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hal hea hw hv h

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewExec
/-!
# q804 `new:`: instruction lemmas (`stp`/`ldp` with write-back, `csel`, `csinc`, `cmp` immediate)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

/-- `csel xd, xn, xm, c`. -/
theorem exec_csel (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m),
                 pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, hc]

/-- `cmp xn, #imm`. -/
theorem exec_cmpi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := cmp64 (s.regs.read n) (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewCall
/-!
# q804 `new:`: crossing a `CtCall` contract under `XI`, and `OPENSSL_malloc`

`xcall` crosses any callee contract from a pair under `XI S` (the caller's secrets `S`), giving
the callee's postcondition and the low-equivalence for its output secrets. `xi_after` rebuilds
`XI` after the call. `xcall_malloc` is `OPENSSL_malloc` (`OsslOk.malloc`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A call under `XI` (any `CtCall` contract). -/
theorem xcall {entry : BitVec 64} {P : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post : P → State → State → Prop}
    (hc : CtCall (kernelProgram k) entry Pre secIn secOut Post) (pp : P)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (hX : XI S T)
    (hpc : ∀ b, (T b).pc = entry) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites entry) (hne : r ≠ entry)
    (hpre : ∀ b, Pre pp (T b)) (hlow : LowEq (secIn pp) (T false) (T true))
    (h : ∀ U : Bool → State, (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut pp (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post pp (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  refine treach_call (Q := Q) hc pp hpc (fun b => (hX.good b).2.1) hX.il (fun b hc => ?_)
    (fun b => ⟨hX.envok b, (hX.good b).2.2, hal b,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩)
    hlow (fun b => mainStop_of_tokLike htl _ b) (fun _ U h1 h2 h3 h4 => h U h1 h2 h3 h4)
  rcases hc with ⟨-, hc, -⟩ | ht
  · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
    exact hne hc.symm
  · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hX.good b).2.1] at hc <;> cases hc

/-- `XI` after a call that returned (`AbiReturn`), for output secrets inside `S`. -/
theorem xi_after {S S' : Secrets} {T U : Bool → State} (hX : XI S T)
    (hil : ∀ b, ImageLoaded (U b)) (hlow : LowEq S' (U false) (U true)) (hs : S'.Sub S)
    (hk : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) (hrun : ∀ b, (U b).status = .Running) :
    XI S U :=
  ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hk b).2]; exact (hX.good b).2.2⟩, hil,
    fun b => envOk_of_kept (hX.envok b) (hk b).1, lowEq_mono hs hlow⟩

theorem lowEq_pub030 {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂)
    (h0 : s₁.regs.read 0#5 = s₂.regs.read 0#5) (h30 : s₁.regs.read 30#5 = s₂.regs.read 30#5) :
    LowEq (pub030 S) s₁ s₂ :=
  lowEq_pubRegs (fun i => i = 0#5 ∨ i = 30#5)
    (fun i hi => by rcases hi with rfl | rfl <;> assumption) h

/-- The allocator's output secrets lie in `S` when `S` is `AfterClosed` and holds the stack. -/
theorem heapSecOut_sub {S : Secrets} (hcl : AfterClosed S) (p : HeapArgs) (s₀ : State)
    (hp : p.sec = pub030 S) (hstk : ∀ a, stackBelow p.stackLo s₀.sp a → S.mem a) :
    (heapSecOut p s₀).Sub S := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
  · rcases hi with h | ⟨h, -⟩
    · rw [hp] at h; exact h.1
    · exact hcl.regs i h
  · rcases hi with h | h
    · rw [hp] at h; exact h
    · exact hcl.vlo i h
  · rcases ha with h | h
    · rw [hp] at h; exact h
    · exact hstk a h

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewKLoop
/-!
# q804 `new:`: the key length's digit loop (`0x10019b0`-`0x10019dc`)

```
10019b0 and   w12, w10, #0xf
10019b4 sub   x8, x21, x12          ; x21 = 2^40 (MAXLEN)
10019b8 umulh x8, x8, x22           ; x22 = 0x199999999999999a
10019bc cmp   x28, x8
10019c0 b.hi  1002948               ; overflow: malformed
10019c4 madd  x28, x28, x20, x12    ; x20 = 10
10019c8 ldrb  w10, [x9], #1
10019cc mov   x8, x11
10019d0 sub   w11, w10, #0x30
10019d4 cmp   w11, #0xa
10019d8 add   x11, x8, #1
10019dc b.lo  10019b0
```
A port of q796's `sf_loop` (as q804 `Slotop.sl_loop`): the value in `x28`, the byte in `x10`, the
cursor `x9` post-indexed, and `x11` = the cursor + 3 (`x8` at the exit).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem exec_ldrbPost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d ((s.mem.read8 (s.regs.read n)).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecret
/-!
# q804: `secret(n, room)` (`0x100382c`), its prologue

```
100382c stp  x29, x30, [sp, #-48]!     1003844 mov  x29, sp
1003830 cmp  x0, x1                    1003848 cmp  x8, #1
1003834 stp  x20, x19, [sp, #32]       100384c csinc x0, x8, xzr, hi
1003838 mov  x19, x0                   1003850 bl   OPENSSL_malloc
100383c csel x8, x0, x1, hi
1003840 str  x21, [sp, #16]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}


/-! ## Small helpers -/

theorem xi_congr {S : Secrets} {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : XI S U) : XI S U' := by
  have : U = U' := funext e
  subst this; exact h

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecLoop
/-!
# q804: `secret(n, room)`'s read loop: the invariant `SecL` at `0x1003860`

`SecL … T0 u m n off d W`: run state `W` at the loop head of the `secret` call entered at `T0`,
having read `d` of `n` bytes into the `OPENSSL_malloc` block `u` of `m` bytes.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InVmlock, InThreadDesc, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, BitVec.toNat_ofNat] at *; omega

theorem envKept_trans {s₁ s₂ s₃ : State} (h1 : EnvKept s₁ s₂) (h2 : EnvKept s₂ s₃) : EnvKept s₁ s₃ :=
  ⟨h2.1.trans h1.1, fun a ha => ⟨(h2.2.1 a ha).1.trans (h1.2.1 a ha).1,
    (h2.2.1 a ha).2.trans (h1.2.1 a ha).2⟩, fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩

/-! ## `secret`'s request -/

/-! ## The prologue's memory -/

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecEnd
/-!
# q804: `secret(n, room)` as a call lemma (`treach_secret`)

The loop (`sec_loop`, by induction on the bytes left), the epilogue (`sec_epi`) and the whole call.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem xi_regs' {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i) :
    XI S (fun b => { T b with regs := Rf b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewGrow
/-!
# q804 `new:`: the table's growth (`0x1001afc`-`0x1001b24`), to `GAt`

```
1001afc lsl  x8, x24, #1            ; ubfm x8, x24, #63, #62
1001b00 cmp  x24, #0
1001b04 mov  w9, #4
1001b08 csel x23, x9, x8, eq        ; nc = cap ? 2 * cap : 4
1001b0c lsl  x1, x23, #4            ; 16 * nc
1001b10 bl   realloc
1001b14 cbz  x0, 0x1002974          ; dead (a fresh block is not null)
1001b18 adrp x8, 0x1011000
1001b1c str  x0, [x8, #8]           ; slots
1001b20 adrp x8, 0x1011000
1001b24 str  x23, [x8, #0x18]       ; cap
```
`realloc` is `HeapOk_v2.realloc` of the table block (capacity `≠ 0`) or `HeapOk_v2.realloc_null`
(capacity `0`, table `NULL`). The allocator contract is used for the program actually run, so
`grow_path'` takes `HeapOk_v2 (kernelProgram k) H`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

theorem gr_exec_lsl1 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 63 62) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 1), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem gr_shl1 (v : Nat) (h : v < 2 ^ 62) : BitVec.ofNat 64 v <<< 1 = BitVec.ofNat 64 (2 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  omega

/-! ## `realloc` under `XI` -/

theorem gr_lowEq_pub {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂)
    (h0 : s₁.regs.read 0#5 = s₂.regs.read 0#5) (h1 : s₁.regs.read 1#5 = s₂.regs.read 1#5)
    (h30 : s₁.regs.read 30#5 = s₂.regs.read 30#5) :
    LowEq (gr_pub S) s₁ s₂ :=
  lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 30#5)
    (fun i hi => by rcases hi with rfl | rfl | rfl <;> assumption) h

theorem gr_secOut_sub {S : Secrets} (hcl : AfterClosed S) (pp : HeapArgs) (s₀ : State)
    (hp : pp.sec = gr_pub S) (hstk : ∀ a, stackBelow pp.stackLo s₀.sp a → S.mem a) :
    (heapSecOut pp s₀).Sub S := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
  · rcases hi with h | ⟨h, -⟩
    · rw [hp] at h; exact h.1
    · exact hcl.regs i h
  · rcases hi with h | h
    · rw [hp] at h; exact h
    · exact hcl.vlo i h
  · rcases ha with h | h
    · rw [hp] at h; exact h
    · exact hstk a h

/-- `realloc(ptr, req)` of the live block at index `idx`, under `XI`. -/
theorem gr_xrealloc (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt req idx : Nat) (lo : BitVec 64)
    (e : BitVec 64 × Nat)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = reallocAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites reallocAddr)
    (hne : r ≠ reallocAddr)
    (hblk : blockAt L idx = some e) (h0 : ∀ b, (T b).regs.read 0#5 = e.1)
    (hfree : ∀ a, InRange e.1 e.2 a → ¬ S.mem a)
    (h1 : ∀ b, (T b).regs.read 1#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hreq : 1 ≤ req ∧ req ≤ R ∧ mallocPhysCost req ≤ bb ∧ mapCountCost req + 4 ≤ nn ∧
      mapByteCost req ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (InRange e.1 e.2) (InRange e.1 e.2) (T b) (U b) ∧
        FreshBlock env.others (L.eraseIdx idx) (U b).mem ((U b).regs.read 0) req ∧
        (∀ j < min e.2 req,
          (U b).mem.read8 ((U b).regs.read 0 + BitVec.ofNat 64 j) = (T b).mem.read8 (e.1 + BitVec.ofNat 64 j)) ∧
        H env (L.eraseIdx idx ++ [((U b).regs.read 0, req)]) R
          (bb - mallocPhysCost req + freePhysRefund e.2)
          (nn - mapCountCost req + mapCountCost e.2) (tt - mapByteCost req + mapByteCost e.2) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := gr_args S L R bb nn tt req idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    gr_lowEq_pub hX.low (by rw [h0, h0]) (by rw [h1, h1]) (by rw [hr30, hr30])
  refine xcall (hH.realloc env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr (Or.inr rfl)), hstk b,
      hstko b⟩, ⟨e, hblk, h0 b, fun a ha hs => hfree a ha hs⟩, fun h => h.2 (Or.inr (Or.inl rfl)),
      h1 b, hreq⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := gr_secOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e', -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · exact h.2 (Or.inl rfl)
      · exact h rfl)
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hx0
  obtain ⟨e', he', hp, hf, hc, hi⟩ := (hpost b).2.2
  have : e' = e := by
    have := hblk.symm.trans he'
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hf, hc, hi⟩

/-- `realloc(NULL, req)` under `XI`. -/
theorem gr_xrealloc_null (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt req : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = reallocAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites reallocAddr)
    (hne : r ≠ reallocAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = 0#64)
    (h1 : ∀ b, (T b).regs.read 1#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hreq : 1 ≤ req ∧ req ≤ R ∧ mallocPhysCost req ≤ bb ∧ mapCountCost req ≤ nn ∧
      mapByteCost req ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        FreshBlock env.others L (U b).mem ((U b).regs.read 0) req ∧
        H env (L ++ [((U b).regs.read 0, req)]) R (bb - mallocPhysCost req)
          (nn - mapCountCost req) (tt - mapByteCost req) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := gr_args S L R bb nn tt req 0 lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    gr_lowEq_pub hX.low (by rw [h0, h0]) (by rw [h1, h1]) (by rw [hr30, hr30])
  refine xcall (hH.realloc_null env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · exact ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr (Or.inr rfl)), hstk b,
      hstko b⟩, h0 b, fun h => h.2 (Or.inr (Or.inl rfl)), h1 b, hreq⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := gr_secOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · exact h.2 (Or.inl rfl)
      · exact h rfl)
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hx0

/-! ## Facts for the post-call part -/

theorem gr_post_mono {L : Live} {lo : BitVec 64} {X Y : BitVec 64 → Prop} {s₀ s : State}
    (h : HeapCallPost env L lo X X s₀ s) (hXY : ∀ a, X a → Y a) :
    HeapCallPost env L lo Y Y s₀ s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, memFrame_mono h2 fun a ha => ?_, fun a ha => h3 a ?_, h4⟩
  · rcases ha with ha | ha | ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hXY a ha))))
  · rcases ha with ha | ⟨ha, hn⟩
    · exact Or.inl ha
    · exact Or.inr ⟨ha, fun hx => hn (hXY a hx)⟩

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewFinA
/-!
# q804 `new:`: `0x1001bf8`-`0x1001c0c`, from `FAt` to `FinAt` (`OPENSSL_free` of the key, the
`live` byte)

```
1001bf8 mov  x0, x24
1001bfc bl   OPENSSL_free
1001c00 cmp  w25, #0
1001c04 mov  w0, w25
1001c08 cset w8, ne                ; csinc w8, wzr, wzr, eq
1001c0c strb w8, [x23, #9]
1001c10 bl   status                ; (stat_part)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem eraseIdx_mid {α : Type} (A B : List α) (k : α) : (A ++ [k] ++ B).eraseIdx A.length = A ++ B := by
  rw [List.append_assoc, List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewCtxF
/-!
# q804 `new:`: facts at `CAt` (hooks, stack, secrets, the key block)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

end Q804.New
end

section
-- module Solutions.Q850V3.SealBA1
/-!
# q850 `seal:`/`open:`: facts at any body state (`BR`)

`sq_facts` (the slot's context), `bfp_not` (what `BFp` leaves alone), `bfr` (the frame since the
token's entry), `b_scr` (the scratch stack), `b_glob` (the driver's globals), `b_ent` (the slot's
table entry).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- What `BFp` does not hold. -/
theorem bfp_not {prog : Program} (hH : HeapOk_v2 prog H) {w : State} (hd : DrvMem H E env p w)
    {q : BitVec 64} (hq : ∀ a, CtxObj q a → InLive p.L a ∧ ¬ InLive p.O a) :
    (∀ x, env.others x → ¬ DrvScratch p x → ¬ BFp env p q x) ∧
    (∀ x, KeptImg x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ InLive p.O x → ¬ CtxObj q x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x) := by
  have hScr : ∀ x, DrvScratch p x → env.others x := fun x hx =>
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t w dH
  have hLo : ∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x := fun x ⟨e, he, hx⟩ =>
    ⟨((hl.2 e he).2 x hx).2.1, ((hl.2 e he).2 x hx).2.2⟩
  have hOL : ∀ x, InLive p.O x → InLive p.L x := fun x ⟨e, he, hx⟩ => ⟨e, dB.2.2.1 e he, hx⟩
  refine ⟨fun x ho hs h => ?_, fun x hk h => ?_, fun x hL hO hE h => ?_, hLo⟩
  · have hi := env.others_offImage x ho
    rcases h with h | h | h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · exact hs h
    · exact hi (errno_image h)
    · exact hi (errStatic_image h)
    · exact (hLo x (hOL x h)).1 ho
    · exact (hLo x (hq x h).1).1 ho
  · obtain ⟨hi, h1, h2, h3⟩ := hk
    rcases h with h | h | h | h | h | h | h
    · exact h.2.2 hi
    · exact h1 h
    · exact env.others_offImage x (hScr x h) hi
    · exact h3 h
    · exact h2 h
    · exact (hLo x (hOL x h)).2 hi
    · exact (hLo x (hq x h).1).2 hi
  · have hlo := hLo x hL
    rcases h with h | h | h | h | h | h | h
    · exact h.1 hL
    · exact hlo.2 (heapStatic_image h)
    · exact hlo.1 (hScr x h)
    · exact hlo.2 (errno_image h)
    · exact hlo.2 (errStatic_image h)
    · exact hO h
    · exact hE h

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP1
/-!
# q850 `seal:`/`open:` (prover F): the body's state `BR` at `PAt` and under steps

`lf` (facts of the token's entry), `xi_Y` (`XI` at `PAt`), `br0` (`BR` at `PAt`: no blocks, no
input read), `br_step` (GENERIC: a step changing memory only in the scratch stack outside the
frame's cells other than `[fq+0x20, fq+0x28)`, or in the body's blocks off the queue's, keeping
permissions and the OS state except standard input's offset), `br_regs` (registers, `pc`, flags).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem inLive_r {L Lx : Live} {a : BitVec 64} (h : InLive Lx a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_right _ he, ha⟩

theorem inLive_l {L Lx : Live} {a : BitVec 64} (h : InLive L a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_left _ he, ha⟩

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP3
/-!
# q850 `seal:`/`open:` (prover F): `BR` across `OPENSSL_malloc` (`br_mal`) and standard input

`br_mal` (GENERIC): `BR` at the `bl OPENSSL_malloc` and `MalPost` give `BR` at the return with the
block `blk u m` appended to `Lx` and its credits spent. `br_stdin`: standard input at `p.pos + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem errS_facts {a : BitVec 64} (h : ErrStatic a) : ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ErrStatic, HeapStatic, InErrno, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr,
    BitVec.toNat_ofNat] at *
  omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBQ6
/-!
# q850 `seal:`/`open:` (prover H): `b_fin` facts — the interpreter's step (`rep_fin`), the
contexts kept (`c_at`), `DrvBlocks` at the next parameter (`drvBlocks_next`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- `DrvBlocks` after the token: the queue's first-use blocks `N` (nonempty, off `p.L`) added. -/
theorem drvBlocks_next {N : Live} {Q' : List (BitVec 32)} (hB : DrvBlocks p)
    (hpw : (p.L ++ N).Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    (hne : ∀ e ∈ N, 0 < e.2) (hNL : ∀ e ∈ N, ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a) :
    DrvBlocks (errNext p N Q') := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  have nL : ∀ e ∈ N, e ∉ p.L := fun e he hL =>
    hNL e he e.1 (inRange_self (hne e he)) ⟨e, hL, inRange_self (hne e he)⟩
  have hpN : N.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) :=
    (List.pairwise_append.1 hpw).2.1
  have nN : N.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hpN
    intro e f he _ h hef
    subst hef
    exact h e.1 (inRange_self (hne e he)) (inRange_self (hne e he))
  show (p.L ++ N).Nodup ∧ (p.ctxs.map SlotPub.q).Nodup ∧ (∀ e ∈ p.O ++ N, e ∈ p.L ++ N) ∧
    (∀ e ∈ p.tableBlock, e ∈ p.L ++ N ∧ e ∉ p.O ++ N) ∧
    (∀ x ∈ p.ctxs, ctxBlock x ∈ p.L ++ N ∧ ctxBlock x ∉ p.O ++ N) ∧
    ∀ e ∈ p.L ++ N, e ∈ p.O ++ N ∨ p.tableBlock = some e ∨ ∃ x ∈ p.ctxs, e = ctxBlock x
  refine ⟨?_, b2, fun e he => ?_, fun e he => ?_, fun x hx => ?_, fun e he => ?_⟩
  · exact List.nodup_append.2 ⟨b1, nN, fun a ha b hb hab => nL b hb (hab ▸ ha)⟩
  · rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ (b3 e h)
    · exact List.mem_append_right _ h
  · obtain ⟨h1, h2⟩ := b4 e he
    refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · exact nL e h h1
  · obtain ⟨h1, h2⟩ := b5 x hx
    refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · exact nL _ h h1
  · rcases List.mem_append.1 he with h | h
    · rcases b6 e h with h' | h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · exact Or.inl (List.mem_append_right _ h)

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealFld
/-!
# q850 `seal:`/`open:`: one middle field of `do_seal_open` (fields 2-4)

At `B` (`0x1002a7c`, `0x1002ad4`, `0x1002b2c`; accumulator `x20`, `x27`, `x19`), the cursor `x8`
with `[x8, #offA]` the byte after the previous field's `:`:
```
B      ldurb w9, [x8, #offA]
B+4    sub   w10, w9, #0x3a
B+8    cmn   w10, #10
B+12   b.cc  0x10029b8             ; not a digit
B+16   mov   x11, #0x9999999999999999
B+20   mov   xA, xzr
B+24   mov   x10, #0x10000000000
B+28   eor   x11, x11, #0x8000000000000003
B+32   mov   w12, #10
B+36   (dg_loop, ldurb offset offA + 1)
B+80   cmp   w9, #':'
B+84   b.ne  0x10029b8
```
`mid_field`: to `0x10029b8` or to `B + 88` with `field maxLen` of the token from the `:`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem b_ccA : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = decide (¬ isDig c) :=
  byte_all (by decide +kernel)


end Q850.Seal
end

section
-- module Solutions.Q850V3.VecFrame
/-!
# q850 Task B: `do_vec`'s frame (`sp = p.sp - 0xf0`) under `WInv`

`do_vec` saves `x29, x30` at `sp + 0x90`, `x28, x27` at `+0xa0`, `x26, x25` at `+0xb0`,
`x24, x23` at `+0xc0`, `x22, x21` at `+0xd0`, `x20, x19` at `+0xe0`; `x29 = sp + 0x90`.
Ports of q788's `scr_q`, `rwN_q`, `wstp` from a `0x30`-byte frame to `0xf0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem scr_vq {p : DrvArgs} (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (o i : Nat)
    (hoi : o + i < 0xf0) : DrvScratch p (vq p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold DrvScratch stackBelow vq
  have := p.sp.isLt
  simp only [drvStackNeed] at hlo
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem vq_al {p : DrvArgs} (hal : p.sp.toNat % 16 = 0) (hlo : 0xf0 ≤ p.sp.toNat) :
    (vq p).toNat % 16 = 0 := by
  unfold vq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem vq_toNat {p : DrvArgs} (hlo : 0xf0 ≤ p.sp.toNat) : (vq p).toNat = p.sp.toNat - 0xf0 := by
  unfold vq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := p.sp.isLt; omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecEpi
/-!
# q850 Task B: `do_vec`'s epilogue and its `return 0` exits

```
1002e78 mov  w0, wzr
1002e7c ldp  x20, x19, [sp, #0xe0]
1002e80 ldp  x22, x21, [sp, #0xd0]
1002e84 ldp  x24, x23, [sp, #0xc0]
1002e88 ldp  x26, x25, [sp, #0xb0]
1002e8c ldp  x28, x27, [sp, #0xa0]
1002e90 ldp  x29, x30, [sp, #0x90]
1002e94 add  sp, sp, #0xf0
1002e98 ret
```
`vec_epi`: the epilogue under `WInv` with the saved registers (`VSaved`) in the frame.
`vret_fail`: back in `main` with `w0 = 0` and memory changed only in the scratch stack and the
slot: `VRet` with `p' = p`. `vec_fail`: both, from `0x1002e78` or from `0x1002e7c` with `w0 = 0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem cs_cases : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
    i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨
      i = 28#5 ∨ i = 29#5 := by decide

theorem epiRegs_cs (s : State) (tok : BitVec 64) (r : RegFile) (i : BitVec 5) (h1 : 19 ≤ i.toNat)
    (h2 : i.toNat ≤ 29) (h27 : i ≠ 27#5) : (epiRegs s tok r).read i = s.regs.read i := by
  unfold epiRegs
  rcases cs_cases i h1 h2 h27 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rd_write]

theorem epiRegs_lo (s : State) (tok : BitVec 64) (r : RegFile) (i : BitVec 5) (h : i.toNat ≤ 18) :
    (epiRegs s tok r).read i = r.read i := by
  unfold epiRegs
  have n : ∀ j : Nat, 19 ≤ j → j < 32 → i ≠ BitVec.ofNat 5 j := fun j h1 h2 e => by
    rw [e] at h; simp only [BitVec.toNat_ofNat] at h; omega
  simp only [rd_write, n 19 (by omega) (by omega), n 20 (by omega) (by omega), n 21 (by omega) (by omega),
    n 22 (by omega) (by omega), n 23 (by omega) (by omega), n 24 (by omega) (by omega),
    n 25 (by omega) (by omega), n 26 (by omega) (by omega), n 27 (by omega) (by omega),
    n 28 (by omega) (by omega), n 29 (by omega) (by omega), n 30 (by omega) (by omega)]
  rfl

theorem epiRegs_30 (s : State) (tok : BitVec 64) (r : RegFile) : (epiRegs s tok r).read 30#5 = vRetAddr := by
  unfold epiRegs; simp [rd_write]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPro2
/-!
# q850 Task B: `do_vec`'s prologue, the proof

`vstepR` (a register/flags instruction) and `vstpV` (an `stp` in the frame) on the flat states
`vst`; `vec_pro`: from `VEntry` to `VPro` at `0x1002e68` (the keyword's `:` checked).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vpub_write {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  simp only [rd_write]
  split
  · rfl
  · exact hR i hi

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecSlot
/-!
# q850 Task B: `do_vec`'s slot digit loop (`0x1002eb8`-`0x1002ee0`)

```
1002eb8 dcore (c = x10, dg = x13, K = x8, M = x11, T = x12, A = x20; b.hi 0x1002e78)
1002ed0 ldurb w10, [x9, #-1]
1002ed4 add   x9, x9, #1
1002ed8 sub   w13, w10, #0x30
1002edc cmp   w13, #0xa
1002ee0 b.lo  1002eb8
```
At the head for the token's digit `i`: `x10` its byte, `x9 = tok + i + 2`, `x20` the value so far.
`vldb`: a byte load without write-back on flat states.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {p : DrvArgs} {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem nlo_ok {o : Nat} (h1 : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead)
    (h2 : BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue) : NLo o := ⟨h1, h2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF0
/-!
# q850 Task B: helpers for `do_vec`'s fields on flat states

`vst_self` (a state as a flat state), `vsaved_frame` (the saved registers after frame stores
below `0x90`), `vstr` (a 64/32-bit store into the frame), `vstpz` (`stp xzr, xzr, [x29, #off]`),
`vldr` (a load of a value known in both runs), frame read/write algebra.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vsaved_frame {Y Y' : Bool → State} (hY : VSaved p s Y)
    (h : ∀ b c, 0x90 ≤ c → c + 8 ≤ 0xf0 →
      (Y' b).mem.read64 (vq p + BitVec.ofNat 64 c) = (Y b).mem.read64 (vq p + BitVec.ofNat 64 c)) :
    VSaved p s Y' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hY
  exact ⟨fun b => (h b 0x90 (by omega) (by omega)).trans (a1 b),
    fun b => (h b 0x98 (by omega) (by omega)).trans (a2 b),
    fun b => (h b 0xa0 (by omega) (by omega)).trans (a3 b),
    fun b => (h b 0xa8 (by omega) (by omega)).trans (a4 b),
    fun b => (h b 0xb0 (by omega) (by omega)).trans (a5 b),
    fun b => (h b 0xb8 (by omega) (by omega)).trans (a6 b),
    fun b => (h b 0xc0 (by omega) (by omega)).trans (a7 b),
    fun b => (h b 0xc8 (by omega) (by omega)).trans (a8 b),
    fun b => (h b 0xd0 (by omega) (by omega)).trans (a9 b),
    fun b => (h b 0xd8 (by omega) (by omega)).trans (a10 b),
    fun b => (h b 0xe0 (by omega) (by omega)).trans (a11 b),
    fun b => (h b 0xe8 (by omega) (by omega)).trans (a12 b)⟩

theorem x29_off (a : Nat) (off : BitVec 64) (h : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 a) :
    vq p + 0x90#64 + off = vq p + BitVec.ofNat 64 a := by
  rw [BitVec.add_assoc, h]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF3
/-!
# q850 Task B: the kind dispatch, `openv`'s end and `openvd`'s field `tl`

```
1fb8 cbz  w1, 0x2048          ; sealv: the field mt (VecF4)
1fbc mov  x22, xzr
1fc0 cmp  w1, #2
1fc4 b.ne 0x20cc              ; openv
1fc8 ldrb w9, [x10]           ; openvd: the field tl
1fcc cmp  w9, #0x3a
1fd0 b.ne 0x1e78
1fd4 ldrb w9, [x10, #1]!
1fd8 vdig0 (c = x9, A = x24); 1ff8 tl_loop; 2020 vdelim (c = x9)
203c str  w1, [sp, #68]
2040 stur x10, [x29, #-16]
2044 b    0x20d4
20cc str  w1, [sp, #68]       ; sealv, openv
20d0 mov  x24, xzr
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem fields_len : ∀ (n : Nat) (s : Bytes) (vs : List Nat) (r : Bytes),
    fields n s = some (vs, r) → vs.length = n
  | 0, s, vs, r, h => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, s, vs, r, h => by
    rw [fields] at h
    rcases hf : field maxLen s with _ | ⟨v, r1⟩
    · simp only [hf, Option.bind_eq_bind, Option.bind_none] at h; cases h
    · simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
      rcases hk : fields n r1 with _ | ⟨vs1, r2⟩
      · simp only [hk, Option.bind_none] at h; cases h
      · simp only [hk, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [fields_len n r1 vs1 r2 hk]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLBlue
/-!
# q850 Task B: the pieces of the two `list` parses (`vr_list1`, `vr_list2`, `vr_tail`)

* (`vr_enter` is proved as `vr_enter_pf` in VecR0.)
* `vastepR`: one register instruction under `VAt` (`x29` kept).
* (`vl_call` is proved as `vl_call_pf` in VecLR.)
* (`vr_free` is proved as `vr_free_pf` in VecLT, with `(hnl : NLo o)`.)
* (`vr_ret0` is proved as `vr_ret0_pf` in VecR0.)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem lk64 {p : DrvArgs} {Lx : Live} {X : Nat → Prop} {W W' : Bool → State}
    (hK : LKeep p Lx X W W') (b : Bool) (c : Nat) (hc : c + 8 ≤ 0xf0) (hX : ∀ i, i < 8 → ¬ X (c + i)) :
    (W' b).mem.read64 (vq p + BitVec.ofNat 64 c) = (W b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
  Q786.read64_congr (P := fun a => ∃ i, i < 8 ∧ a = vq p + BitVec.ofNat 64 (c + i))
    (fun a ⟨i, hi, e⟩ => e ▸ hK.fr b (c + i) (by omega) (hX i hi)) _
    (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- One register instruction under `VAt`. -/
theorem vastepR (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h29 : ∀ b, (Rf b).read 29#5 = (T b).regs.read 29#5)
    (h : VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c
        (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = vq p := fun b => (hW.r b).sp
  refine xstepR htl o i Rf (vq p) pc' ps hdec ho h4 hi hcov hbase hnl hW.xi hW.pc
    (fun b => by rw [hx b, ← hsp b]) hpub hfl ?_
  intro hX
  have e : (fun b => ({ T b with regs := Rf b, sp := vq p, pc := pc', pstate := ps b } : State)) =
      (fun b => ({ T b with regs := Rf b, pc := pc', pstate := ps b } : State)) :=
    funext fun b => by rw [← hsp b]
  rw [e] at hX ⊢
  refine h ⟨hX, fun b => rfl, fun b => ?_, ⟨hW.sv.m90, hW.sv.m98, hW.sv.ma0, hW.sv.ma8, hW.sv.mb0,
    hW.sv.mb8, hW.sv.mc0, hW.sv.mc8, hW.sv.md0, hW.sv.md8, hW.sv.me0, hW.sv.me8⟩, hW.slotv, hW.kindm,
    fun b => (h29 b).trans (hW.x29 b)⟩
  have r := hW.r b
  exact ⟨r.sp, hz.hH.frame env _ _ _ _ _ (T b) _ r.inv
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ (T b) _ r.einv ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩, r.lx, r.mf, r.pk, r.ek,
    fun x hx c hc => hz.hC.frame env _ _ (T b) _ (r.ck x hx c hc) (fun _ _ => ⟨rfl, rfl, rfl⟩),
    r.stdin, r.entries, r.fds, r.fd0, r.cle, r.osk⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLA
/-!
# q850 Task B: flat states under `XI` for `list` (`0x10038d0`-`0x1003a78`)

`lst U R sp pc ps m` is a state over a base `U` with registers, `sp`, `pc`, flags and memory given.
Under `XI S` with every register `x0`-`x18` and the flags secret:
* `lstepP`: an effect-free (DIT-covered) instruction (registers, `sp`, flags, `pc`);
* `lldbW`: `ldrb` with write-back (the caller gives the executor's equation);
* `lstr64`: a 64-bit store of a value known in both runs;
* `lstp`: `stp xa, xc, [sp, #oo]` (values known in both runs);
* `lldp`: `ldp xa, xc, [sp, #oo]` (values known in both runs).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok Q804.New

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem drv_regs {p : DrvArgs} (i : BitVec 5) : (drvSec p false).regs i ↔ i.toNat ≤ 18 := by
  simp [drvSec]

theorem pub_of {p : DrvArgs} {R : Bool → RegFile} (h : Pub R) :
    ∀ i : BitVec 5, ¬ (drvSec p false).regs i → (R false).read i = (R true).read i :=
  fun i hi => h i fun h' => hi ((drv_regs i).2 h')

/-- The registers outside `x0`-`x18` of a pair under `XI drvSec`. -/
theorem xpub {p : DrvArgs} {T : Bool → State} (hX : XI (drvSec p false) T) : Pub (fun b => (T b).regs) :=
  fun j hj => hX.low.1 j fun h => hj ((drv_regs j).1 h)

theorem pub_w {R : Bool → RegFile} (h : Pub R) (d : BitVec 5) (v : Bool → BitVec 64)
    (hv : d.toNat ≤ 18 ∨ v false = v true) : Pub (fun b => (R b).write d (v b)) := by
  intro j hj
  by_cases e : j = d
  · subst e; rw [rws, rws]
    rcases hv with h1 | h1
    · exact absurd h1 hj
    · exact h1
  · rw [rwn _ _ e, rwn _ _ e]; exact h j hj

theorem pub_w' {R : Bool → RegFile} (h : Pub R) (d : BitVec 5) (v : BitVec 64) :
    Pub (fun b => (R b).write d v) := pub_w h d (fun _ => v) (Or.inr rfl)

/-- One effect-free instruction on flat states. -/
theorem lstepP {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (sa sb pc' : BitVec 64) (psa psb : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) (hnl : NLo o)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) =
      lst (U b) (Rb b) sb pc' (psb b) (m b))
    (hpub : Pub Rb)
    (h : XI (drvSec p false) (fun b => lst (U b) (Rb b) sb pc' (psb b) (m b)) →
      TReach k St (fun b => lst (U b) (Rb b) sb pc' (psb b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) Q :=
  tstepA _ o i (fun b _ => lst (U b) (Rb b) sb pc' (psb b) (m b)) hdec rfl ho h4 hi hcov hbase hX.good
    (fun _ => rfl) (fun b => not_stop htl (hX.good b).2.1 hnl.1 hnl.2) hx
    (h (xi_congr (fun b => rfl) (xi_regs hX Rb sb pc' psb (pub_of hpub) (fun h => absurd trivial h))))

/-- `ldrb` with write-back on flat states. -/
theorem lldbW {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (d n : BitVec 5)
    (addr : AddrMode) (ea nb : BitVec 64) (c : BitVec 8)
    (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) addr)) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hnl : NLo o)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hx : ∀ b, execInstPure (.ldr .W32 .B8 false (.gpr d) addr)
        (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) =
      lst (U b) (((Ra b).write n nb).write d (zb8 c)) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b))
    (hal : ∀ b, checkAddrSPAligned (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = true)
    (hea : ∀ b, (evalAddrMode (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr).1 = ea)
    (hr : ∀ b, (m b).canRead ea 1 = true)
    (h : XI (drvSec p false) (fun b => lst (U b) (((Ra b).write n nb).write d (zb8 c)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => lst (U b) (((Ra b).write n nb).write d (zb8 c)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  have hP : Pub Ra := xpub hX
  refine tstep (BitVec.ofNat 64 (0x1001000 + o)) o _ [.memRead ea 1]
    (fun b _ => lst (U b) (((Ra b).write n nb).write d (zb8 c)) sa (BitVec.ofNat 64 (0x1001000 + (o + 4)))
      (ps b) (m b))
    hdec rfl ho h4 (by simp) hX.good (fun _ => rfl)
    (fun b => not_stop htl (hX.good b).2.1 hnl.1 hnl.2) hx (fun b => ?_) (clean_read _ _) ?_
  · have := eff_ldr (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b))
      (lst (U b) (((Ra b).write n nb).write d (zb8 c)) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b))
      .W32 .B8 (.gpr d) addr ea (hX.good b).2.2 (hal b) (hea b) (by simpa [lst] using hr b)
    simpa [MemWidth.bytes] using this
  · refine h (xi_congr (fun b => rfl) (xi_regs hX (fun b => ((Ra b).write n nb).write d (zb8 c)) sa
      (BitVec.ofNat 64 (0x1001000 + (o + 4))) ps (pub_of (R := fun b => ((Ra b).write n nb).write d (zb8 c))
      (pub_w (pub_w hP n (fun _ => nb) (Or.inr rfl)) d (fun _ => zb8 c) (Or.inr rfl)))
      (fun h => absurd trivial h)))

/-- A load (no write-back) on flat states. -/
theorem lldr {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (w : Width) (sz : MemWidth)
    (d : BitVec 5) (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr)) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hd : (d == 31#5) = false) (hdv : d.toNat ≤ 18 ∨ v false = v true) (hnl : NLo o)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hal : ∀ b, checkAddrSPAligned (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = true)
    (hea : ∀ b, evalAddrMode (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = (ea, none))
    (hr : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((m b).readSized sz false ea) = v b)
    (h : XI (drvSec p false) (fun b => lst (U b) ((Ra b).write d (v b)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => lst (U b) ((Ra b).write d (v b)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  have hP : Pub Ra := xpub hX
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + o)) o w sz d addr ea v hdec rfl ho h4 hd hX.good
    (fun _ => rfl) (fun b => not_stop htl (hX.good b).2.1 hnl.1 hnl.2) hal hea hr hv ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_congr (fun b => rfl) (xi_regs hX (fun b => (Ra b).write d (v b)) sa
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) ps (pub_of (R := fun b => (Ra b).write d (v b))
      (pub_w hP d v hdv)) (fun h => absurd trivial h)))

/-- A 64-bit store of a value known in both runs on flat states. -/
theorem lstr64 {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (rt : Reg) (addr : AddrMode)
    (ea v : BitVec 64) (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.str .X64 rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : NLo o)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hal : ∀ b, checkAddrSPAligned (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = true)
    (hea : ∀ b, evalAddrMode (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) addr = (ea, none))
    (hw : ∀ b, StoreOk (m b) ea 8)
    (hv : ∀ b, (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).readReg64 rt = v)
    (h : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).write64 ea v)) →
      TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).write64 ea v)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  refine xstepStr htl o .X64 rt addr ea (fun _ => v) hdec ho h4 hnl hX (fun _ => rfl) hal hea
    (fun b => (hw b).1) hv ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_congr (fun b => rfl) (xi_store64 hX ea (fun _ => v) _ hw (Or.inl rfl)))

/-- `stp xa, xc, [sp, #oo]` on flat states (values public). -/
theorem lstp {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (a c : BitVec 5) (oo : BitVec 64)
    (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp oo)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (ha' : (Ra false).read a = (Ra true).read a) (hc' : (Ra false).read c = (Ra true).read c)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hsa : sa.toNat % 16 = 0)
    (hw1 : ∀ b, StoreOk (m b) (sa + oo) 8) (hw2 : ∀ b, StoreOk (m b) (sa + oo + 8#64) 8)
    (h : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (sa + oo) ((Ra b).read a)).write64 (sa + oo + 8#64) ((Ra b).read c))) →
      TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (sa + oo) ((Ra b).read a)).write64 (sa + oo + 8#64) ((Ra b).read c))) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  have hqa : ∀ b, (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).spAligned = true :=
    fun b => by
      show ((sa &&& 0b1111#64) == 0#64) = true
      exact spAligned_of hsa
  refine tstep _ o _ [.memWrite (sa + oo) 8, .memWrite (sa + oo + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 (sa + oo) (s.regs.read a)).write64 (sa + oo + 8#64) (s.regs.read c),
      pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 })
    hdec rfl ho h4 (by simp) hX.good (fun _ => rfl)
    (fun b => not_stop htl (hX.good b).2.1 hnl.1 hnl.2)
    (fun b => by rw [exec_stp _ _ _ _ _ ha hc (hqa b) rfl (hw1 b).1 (hw2 b).1]; rfl)
    (fun b => eff_stp _ _ _ _ _ _ (hX.good b).2.2 (hqa b) rfl (hw1 b).1 (hw2 b).1)
    (clean_write2 _ _ _ _) ?_
  have hX1 := xi_store64 hX (sa + oo) (fun b => (Ra b).read a) (BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    hw1 (Or.inl ha')
  have hw2' : ∀ b, StoreOk ((m b).write64 (sa + oo) ((Ra b).read a)) (sa + oo + 8#64) 8 := fun b =>
    ⟨fun i hi => isRw_of_pv (write64_pv _ (hw1 b).1 _).1 (write64_pv _ (hw1 b).1 _).2 ((hw2 b).1 i hi),
      (hw2 b).2⟩
  have hX2 := xi_store64 hX1 (sa + oo + 8#64) (fun b => (Ra b).read c)
    (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hw2' (Or.inl hc')
  rw [pc_add4 _ o rfl] at hX2 ⊢
  exact h (xi_congr (fun b => rfl) hX2)

/-- `ldp xa, xc, [sp, #oo]` on flat states (values known in each run, public). -/
theorem lldp {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (a c : BitVec 5) (oo : BitVec 64)
    (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (v1 v2 : Bool → BitVec 64) (he1 : v1 false = v1 true) (he2 : v2 false = v2 true)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr a) (.gpr c) (.Offset .sp oo)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hsa : sa.toNat % 16 = 0)
    (hr1 : ∀ b, RwN (m b) (sa + oo) 8) (hr2 : ∀ b, RwN (m b) (sa + oo + 8#64) 8)
    (hv1 : ∀ b, (m b).read64 (sa + oo) = v1 b) (hv2 : ∀ b, (m b).read64 (sa + oo + 8#64) = v2 b)
    (h : XI (drvSec p false) (fun b => lst (U b) (((Ra b).write a (v1 b)).write c (v2 b)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => lst (U b) (((Ra b).write a (v1 b)).write c (v2 b)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  have hP : Pub Ra := xpub hX
  have hqa : ∀ b, checkAddrSPAligned (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b))
      (.Offset .sp oo) = true := fun b => by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    show ((sa &&& 0b1111#64) == 0#64) = true
    exact spAligned_of hsa
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + o)) o a c (.Offset .sp oo) (sa + oo) v1 v2 hdec rfl ho h4
    ha hc hX.good (fun _ => rfl) (fun b => not_stop htl (hX.good b).2.1 hnl.1 hnl.2) hqa
    (fun b => by simp [evalAddrMode, CpuState.readReg64, lst]) hr1 hr2 hv1 hv2 ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_congr (fun b => rfl) (xi_regs hX (fun b => ((Ra b).write a (v1 b)).write c (v2 b)) sa
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) ps
    (pub_of (R := fun b => ((Ra b).write a (v1 b)).write c (v2 b))
      (pub_w (pub_w hP a v1 (Or.inr he1)) c v2 (Or.inr he2))) (fun h => absurd trivial h)))

/-- `ldrb wd, [xn], #off` on flat states, the same address and byte in both runs. -/
theorem lldbP {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off a : BitVec 64)
    (c : BitVec 8) (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (ha : ∀ b, (Ra b).read n = a) (hc : ∀ b, (m b).read8 a = c) (hr : ∀ b, (m b).canRead a 1 = true)
    (h : XI (drvSec p false) (fun b => lst (U b) (((Ra b).write n (a + off)).write d (zb8 c)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => lst (U b) (((Ra b).write n (a + off)).write d (zb8 c)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q :=
  lldbW htl o d n (.PostIndex (.gpr n) off) a (a + off) c Ra sa ps m hdec ho h4 hnl hX
    (fun b => by
      rw [exec_ldrbPost _ _ _ _ hd hn (by simp only [lst]; rw [ha b]; exact hr b)]
      simp only [lst]; rw [ha b, hc b, pc_add4 _ o rfl])
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp [evalAddrMode, CpuState.readReg64, hn, lst, ha b]) hr h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLB
/-!
# q850 Task B: `LR`, the body's per-run state without `sp` (for `list`'s frame)

* `LR`: `VR` without the stack pointer; `lr_of_vr`, `vr_of_lr`.
* `lfv`: facts of the token's entry (live blocks, scratch, contexts, queue).
* `lr_mem` (GENERIC): `LR` survives a change of registers, `sp`, `pc`, flags, and of memory in
  the scratch stack or the body's blocks (permissions kept).
* `lr_call` (GENERIC): `LR` across an allocator call (`HeapCallPost` with a freed range inside
  the body's blocks, the allocator's invariant at the new blocks `Lx'`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {si : Nat} {s0 y : State} {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat}

theorem lr_of_vr {w : State} (h : VR H E C env p si s0 y Lx O' Q' bb nn tt c w) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c w :=
  ⟨h.inv, h.einv, h.lx, h.mf, h.pk, h.ek, h.ck, h.stdin, h.entries, h.fds, h.fd0, h.cle, h.osk⟩

theorem vr_of_lr {w : State} (h : LR H E C env p si s0 y Lx O' Q' bb nn tt c w) (hsp : w.sp = vq p) :
    VR H E C env p si s0 y Lx O' Q' bb nn tt c w :=
  ⟨hsp, h.inv, h.einv, h.lx, h.mf, h.pk, h.ek, h.ck, h.stdin, h.entries, h.fds, h.fd0, h.cle, h.osk⟩

/-- Facts of the token's entry. -/
theorem lfv (hz : VEnv k H E C env p s Y kind vs j) :
    (∀ a, InLive p.L a → ¬ env.others a ∧ ¬ InImage a) ∧
    (∀ a, DrvScratch p a → env.others a ∧ ¬ InImage a) ∧
    (∀ x ∈ p.ctxs, ∀ a, CtxObj x.q a → InLive p.L a) ∧
    (∀ a, InLive p.O a → InLive p.L a) := by
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s false) dH
  exact ⟨fun a ⟨e, he, ha⟩ => ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩,
    fun a ha => ⟨(dReg a (Or.inr ha)).1, env.others_offImage a (dReg a (Or.inr ha)).1⟩,
    fun x hx a ha => (ctxObj_live hz.hH (tokEntry_drvMem hz.he false) hx ha).1,
    fun a ⟨e, he, ha⟩ => ⟨e, dB.2.2.1 e he, ha⟩⟩

/-- GENERIC: `LR` survives a change of registers, `sp`, `pc`, flags and of memory in `F` (the scratch
stack or the body's blocks), permissions kept. -/
theorem lr_mem (hz : VEnv k H E C env p s Y kind vs j) {w w' : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive p.L a)
    {F : BitVec 64 → Prop} (hF : ∀ a, F a → DrvScratch p a ∨ InLive Lx a)
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hos : w'.os = w.os) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h).2
    · exact (hLx a h).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  refine ⟨?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, by rw [hos]; exact hr.stdin, by rw [hos]; exact hr.entries,
    fun fd h => by rw [hos]; exact hr.fds fd h, by rw [hos]; exact hr.fd0, hr.cle, by rw [hos]; exact hr.osk⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      by rw [hos], by rw [hos], by show w'.os.physMemAvail = w.os.physMemAvail; rw [hos], htp⟩
    rcases hF a ha with h | h
    · exact ho (hSc a h).1
    · exact hL (Q850.Seal.inLive_r h)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact (hLo a (hO' a ha)).1 (hSc a h).1
      · exact (hLx a h).2.2 (hO' a ha)
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨(hLx a h).2.2, (hLx a h).1, (hLx a h).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h).1
    · exact (hLx a h).2.2 (hCx x hx a ha)

/-- GENERIC: `LR` across an allocator call from a state whose stack below `sp` is scratch. -/
theorem lr_call (hz : VEnv k H E C env p s Y kind vs j) {w v : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w) (hO' : ∀ a, InLive O' a → InLive p.L a)
    (hsp : ∀ a, stackBelow p.stackLo w.sp a → DrvScratch p a)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive Lx a)
    (hp : HeapCallPost env (p.L ++ Lx) p.stackLo X X w v)
    {Lx' : Live} {bb' nn' tt' : Nat} (hi : H env (p.L ++ Lx') p.R bb' nn' tt' v)
    (hlx : ∀ e ∈ Lx', ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a)
    (hek : EnvKept w v) :
    LR H E C env p si s0 y Lx' O' Q' bb' nn' tt' c v := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  -- what the call leaves alone
  have nL : ∀ a, InLive p.L a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a := fun a ha h => by
    rcases h with h | h | h | h | h
    · exact h.1 (Q850.Seal.inLive_l ha)
    · exact (hLo a ha).2 (heapStatic_image h)
    · exact (hLo a ha).1 (hSc a (hsp a h)).1
    · exact (hLo a ha).2 (errno_image h)
    · exact (hLx a (hX a h)).2.2 ha
  have nE : ∀ a, ErrStatic a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a := fun a ha h => by
    have hi := errStatic_image ha
    rcases h with h | h | h | h | h
    · exact h.2.2 hi
    · exact (Q850.Seal.errS_facts ha).1 h
    · exact (hSc a (hsp a h)).2 hi
    · exact (Q850.Seal.errS_facts ha).2 h
    · exact (hLx a (hX a h)).2.1 hi
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.2.1 a ha
  have hfs : v.os.fs = w.os.fs := hp.2.2.2.2.1
  refine ⟨hi, ?_, hlx, ?_, ?_, envKept_trans hr.ek hek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.2.2.2.1.trans hr.osk.1, hp.2.2.2.2.2.2.1.trans hr.osk.2.1,
      hp.2.2.2.2.2.2.2.1.trans hr.osk.2.2.1, hp.2.2.2.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · refine hz.hE.frame env O' Q' w v hr.einv ⟨fun a ha => ?_, hek.1⟩
    rcases ha with ha | ha
    · exact hkp a (nE a ha)
    · exact hkp a (nL a (hO' a ha))
  · refine memFrame_mono (memFrame_trans hr.mf hp.2.1) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases h with h | h | h | h | h
      · exact Or.inl ⟨fun h' => h.1 (Q850.Seal.inLive_l h'), h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (hsp a h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl ⟨(hLx a (hX a h)).2.2, (hLx a (hX a h)).1, (hLx a (hX a h)).2.1⟩
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.2.2.1 a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.2.2.1 a (Or.inr ⟨Q850.Seal.inLive_l ha, fun hx => (hLx a (hX a hx)).2.2 ha⟩)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha =>
      hkp a (nL a (hCx x hx a ha))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLC
/-!
# q850 Task B: `list`'s digit loop under `XI` (`0x1003978`-`0x100399c`)

`ldcore`: VecDig's `dcore` (the six shared digit instructions) on flat states `lst` under `XI`.
`ldig`: the loop `0x1003978`-`0x100399c` (`x8` the byte, `x9` the digit, `x23 = 2^40`,
`x24 = 0x199999999999999a`, `x25 = 10`, `x28` the value, `x20` the cursor, post-indexed).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok Q804.New

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The six shared instructions of the digit loops. -/
theorem ldcore {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat)
    (c dg K M T A : BitVec 5) (off tgt : BitVec 64)
    (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (h0 : decode (word o) = some (.logicalImm .W32 .AND (.gpr dg) (.gpr c) 0x0000000f0000000f#64))
    (h1 : decode (word (o + 4)) = some (.addSubShift .W64 .SUB (.gpr c) (.gpr K) (.gpr dg) .LSL 0))
    (h2 : decode (word (o + 4 + 4)) = some (.dataProc3 .W64 .UMULH (.gpr c) (.gpr c) (.gpr M) .xzr))
    (h3 : decode (word (o + 4 + 4 + 4)) = some (.addSubShift .W64 .SUBS .xzr (.gpr A) (.gpr c) .LSL 0))
    (h4' : decode (word (o + 4 + 4 + 4 + 4)) = some (.bCond .HI off))
    (h5 : decode (word (o + 4 + 4 + 4 + 4 + 4)) =
      some (.dataProc3 .W64 .MADD (.gpr A) (.gpr A) (.gpr T) (.gpr dg)))
    (ho : o + 24 ≤ 0xe000) (h4 : o % 4 = 0)
    (n0 : NLo o) (n1 : NLo (o + 4)) (n2 : NLo (o + 4 + 4)) (n3 : NLo (o + 4 + 4 + 4))
    (n4 : NLo (o + 4 + 4 + 4 + 4)) (n5 : NLo (o + 4 + 4 + 4 + 4 + 4))
    (hc31 : (c == 31#5) = false) (hdg31 : (dg == 31#5) = false) (hK31 : (K == 31#5) = false)
    (hM31 : (M == 31#5) = false) (hT31 : (T == 31#5) = false) (hA31 : (A == 31#5) = false)
    (hc18 : c.toNat ≤ 18) (hdg18 : dg.toNat ≤ 18)
    (dc : dg ≠ c) (Kd : K ≠ dg) (Kc : K ≠ c) (Mc : M ≠ c) (Md : M ≠ dg) (Ac : A ≠ c) (Ad : A ≠ dg)
    (Tc : T ≠ c) (Td : T ≠ dg)
    (ch : BitVec 8) (hdig : isDig ch) (x : Nat) (hx : x ≤ maxLen)
    (hcv : ∀ b, (Ra b).read c = zb8 ch) (hKv : ∀ b, (Ra b).read K = 0x10000000000#64)
    (hMv : ∀ b, (Ra b).read M = 0x199999999999999a#64) (hTv : ∀ b, (Ra b).read T = 10#64)
    (hAv : ∀ b, (Ra b).read A = BitVec.ofNat 64 x)
    (hpub : Pub Ra)
    (htgt : BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4)) + off = tgt)
    (hW : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hF : maxLen < x * 10 + (ch.toNat - 48) → ∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ c → i ≠ dg → (Rf b).read i = (Ra b).read i) →
      XI (drvSec p false) (fun b => lst (U b) (Rf b) sa tgt (psf b) (m b)) →
      TReach k St (fun b => lst (U b) (Rf b) sa tgt (psf b) (m b)) Q)
    (hN : x * 10 + (ch.toNat - 48) ≤ maxLen → ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read A = BitVec.ofNat 64 (x * 10 + (ch.toNat - 48))) →
      (∀ b i, i ≠ c → i ≠ dg → i ≠ A → (Rn b).read i = (Ra b).read i) →
      Pub Rn →
      XI (drvSec p false) (fun b => lst (U b) (Rn b) sa (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4)))
        (psn b) (m b)) →
      TReach k St (fun b => lst (U b) (Rn b) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4))) (psn b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  have hd9 : ch.toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  have hxle : x ≤ 0x10000000000 := by rw [maxLen_eq] at hx; exact hx
  generalize hd : ch.toNat - 48 = d at hd9 hF hN
  -- and wdg, wc, #0xf
  let R1 : Bool → RegFile := fun b => (Ra b).write dg (BitVec.ofNat 64 d)
  have pR1 := vpub_write (R := Ra) hpub dg (BitVec.ofNat 64 d)
  refine lstepP htl o _ Ra R1 sa sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) ps ps m h0 (by omega) h4 (by simp) rfl (fun _ _ => rfl) n0 hW
    (fun b => by
      rw [exec_andwI _ _ _ _ hdg31 hc31]; simp only [lst]; rw [pc_add4 _ o rfl, hcv b, b_and _ hdig, hd])
    pR1 fun hW1 => ?_
  -- sub xc, xK, xdg
  let R2 : Bool → RegFile := fun b => (R1 b).write c (0x10000000000#64 - BitVec.ofNat 64 d)
  have pR2 := vpub_write (R := R1) pR1 c (0x10000000000#64 - BitVec.ofNat 64 d)
  refine lstepP htl (o + 4) _ R1 R2 sa sa (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4))) ps ps m h1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) n1
    hW1 (fun b => by
      rw [exec_subr _ _ _ _ hc31 hK31 hdg31]; simp only [lst]; rw [pc_add4 _ (o + 4) rfl]
      rw [show (R1 b).read K = 0x10000000000#64 by rw [rwn _ _ Kd]; exact hKv b,
        show (R1 b).read dg = BitVec.ofNat 64 d from rws _ _ _])
    pR2 fun hW2 => ?_
  -- umulh xc, xc, xM
  let q : Nat := (0x10000000000 - d) / 10
  let R3 : Bool → RegFile := fun b => (R2 b).write c (BitVec.ofNat 64 q)
  have pR3 := vpub_write (R := R2) pR2 c (BitVec.ofNat 64 q)
  refine lstepP htl (o + 4 + 4) _ R2 R3 sa sa (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4))) ps ps m h2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    n2 hW2 (fun b => by
      rw [exec_umulh _ _ _ _ hc31 hc31 hM31]; simp only [lst]; rw [pc_add4 _ (o + 4 + 4) rfl]
      rw [show (R2 b).read c = 0x10000000000#64 - BitVec.ofNat 64 d from rws _ _ _,
        show (R2 b).read M = 0x199999999999999a#64 by
          rw [rwn _ _ Mc, rwn _ _ Md]; exact hMv b]
      have : BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
          (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64) = BitVec.ofNat 64 q := by
        apply BitVec.eq_of_toNat_eq
        rw [sf_umulh d hd9, ofNat_toNat_lt (by omega)]
      rw [this])
    pR3 fun hW3 => ?_
  -- cmp xA, xc
  let ps4 : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)
  have eA3 : ∀ b, (R3 b).read A = BitVec.ofNat 64 x := fun b => by
    rw [rwn _ _ Ac, rwn _ _ Ac, rwn _ _ Ad]; exact hAv b
  refine lstepP htl (o + 4 + 4 + 4) _ R3 R3 sa sa (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4))) ps ps4 m h3 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) n3 hW3 (fun b => by
      rw [exec_cmpx _ _ _ hA31 hc31]; simp only [lst]; rw [pc_add4 _ (o + 4 + 4 + 4) rfl]
      rw [eA3 b, show (R3 b).read c = BitVec.ofNat 64 q from rws _ _ _])
    pR3 fun hW4 => ?_
  have hcond : ConditionHolds .HI (ps4 false) = decide (x * 10 + d > maxLen) := by
    show ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) = _
    rw [cond_hi', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega), maxLen_eq]
    exact decide_eq_decide.mpr (by omega)
  by_cases hov : x * 10 + d > maxLen
  · refine lstepP htl (o + 4 + 4 + 4 + 4) _ R3 R3 sa sa tgt ps4 ps4 m h4' (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) n4 hW4 (fun b => by
        have hT : ConditionHolds .HI (ps4 b) = true := by
          rw [show ps4 b = ps4 false from rfl, hcond]; exact decide_eq_true hov
        rw [exec_bcond]; simp only [lst, hT, if_true]; rw [htgt])
      pR3 (hF hov R3 ps4 (fun b i hc hd => by rw [rwn _ _ hc, rwn _ _ hc, rwn _ _ hd]))
  · have hxd : x * 10 + d ≤ maxLen := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by rw [maxLen_eq] at hxd; omega
    refine lstepP htl (o + 4 + 4 + 4 + 4) _ R3 R3 sa sa (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4))) ps4 ps4 m h4' (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) n4 hW4 (fun b => by
        have hT : ConditionHolds .HI (ps4 b) = false := by
          rw [show ps4 b = ps4 false from rfl, hcond]; exact decide_eq_false hov
        rw [exec_bcond]; simp only [lst, hT, Bool.false_eq_true, if_false]
        rw [pc_add4 _ (o + 4 + 4 + 4 + 4) rfl])
      pR3 fun hW5 => ?_
    -- madd xA, xA, xT, xdg
    let R6 : Bool → RegFile := fun b => (R3 b).write A (BitVec.ofNat 64 (x * 10 + d))
    have pR6 := vpub_write (R := R3) pR3 A (BitVec.ofNat 64 (x * 10 + d))
    refine lstepP htl (o + 4 + 4 + 4 + 4 + 4) _ R3 R6 sa sa (BitVec.ofNat 64 (0x1001000 + (o + 4 + 4 + 4 + 4 + 4 + 4))) ps4 ps4 m h5 (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) n5 hW5 (fun b => by
        rw [exec_madd' _ _ _ _ _ hA31 hA31 hT31 hdg31]; simp only [lst]
        rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4) rfl, eA3 b,
          show (R3 b).read dg = BitVec.ofNat 64 d by rw [rwn _ _ dc, rwn _ _ dc]; exact rws _ _ _,
          show (R3 b).read T = 10#64 by rw [rwn _ _ Tc, rwn _ _ Tc, rwn _ _ Td]; exact hTv b,
          madd_val x d hxd'])
      pR6 fun hW6 => hN hxd R6 ps4 (fun b => rws _ _ _) (fun b i hic hid hiA => by
        rw [rwn _ _ hiA, rwn _ _ hic, rwn _ _ hic, rwn _ _ hid]) pR6 hW6


/-- `list`'s digit loop (`0x1003978`-`0x100399c`): overflow to `0x1003a40`, or the end of the digits
at `0x10039a0`. -/
theorem ldig {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (sa : BitVec 64) (m : Bool → Memory)
    (hmem : ∀ b j, j ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true) :
    ∀ (n q x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState), (tokStr p).length - q ≤ n →
    isDig (tb p q) → q < (tokStr p).length → x ≤ maxLen →
    (∀ b, (Ra b).read 28#5 = BitVec.ofNat 64 x) →
    (∀ b, (Ra b).read 20#5 = tokAddr p + BitVec.ofNat 64 (q + 1)) →
    (∀ b, (Ra b).read 8#5 = zb8 (tb p q)) →
    (∀ b, (Ra b).read 23#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 24#5 = 0x199999999999999a#64) →
    (∀ b, (Ra b).read 25#5 = 10#64) →
    Pub Ra →
    XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + 0x2978)) (ps b) (m b)) →
    (∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      (∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 20#5 → r ≠ 28#5 → (Rf b).read r = (Ra b).read r) →
      XI (drvSec p false) (fun b => lst (U b) (Rf b) sa 0x1003a40#64 (psf b) (m b)) →
      TReach k St (fun b => lst (U b) (Rf b) sa 0x1003a40#64 (psf b) (m b)) Q) →
    (∀ x' j, digits maxLen x true ((tokStr p).drop q) = some (x', true, (tokStr p).drop j) →
      q < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read 28#5 = BitVec.ofNat 64 x') →
      (∀ b, (Rn b).read 20#5 = tokAddr p + BitVec.ofNat 64 (j + 1)) →
      (∀ b, (Rn b).read 8#5 = zb8 (tb p j)) →
      (∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 20#5 → r ≠ 28#5 → (Rn b).read r = (Ra b).read r) →
      Pub Rn →
      XI (drvSec p false) (fun b => lst (U b) (Rn b) sa (BitVec.ofNat 64 (0x1001000 + 0x29a0)) (psn b) (m b)) →
      TReach k St (fun b => lst (U b) (Rn b) sa (BitVec.ofNat 64 (0x1001000 + 0x29a0)) (psn b) (m b)) Q) →
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + 0x2978)) (ps b) (m b)) Q := by
  intro n
  induction n with
  | zero => intro q x Ra ps hn _ hlt; exact absurd hlt (by omega)
  | succ n ih =>
  intro q x Ra ps hn hdig hlt hx h28 h20 h8 h23 h24 h25 hpub hX hF hD
  have hdg : digit? (tb p q) = some ((tb p q).toNat - 48) := digit?_of hdig
  have hdrop := tok_drop_cons hlt
  refine ldcore htl 0x2978 8#5 9#5 23#5 24#5 25#5 28#5 0xb8#64 0x1003a40#64 Ra sa ps m
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide))
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (tb p q) hdig x hx h8 h23 h24 h25 h28 hpub (by decide) hX (fun _ Rf psf hfr => hF Rf psf (fun b r n8 n9 _ _ => hfr b r n8 n9)) ?_
  intro hxd Rn psn hA hfr pRn hX1
  generalize hdd : (tb p q).toNat - 48 = d at hxd hA hdg
  have hq1 : q + 1 ≤ (tokStr p).length := hlt
  have e20 : ∀ b, (Rn b).read 20#5 = tokAddr p + BitVec.ofNat 64 (q + 1) := fun b => by
    rw [hfr b 20#5 (by decide) (by decide) (by decide)]; exact h20 b
  -- ldrb w8, [x20], #1
  let c := tb p (q + 1)
  refine lldbP htl (0x2978 + 4 + 4 + 4 + 4 + 4 + 4) 8#5 20#5 1#64 (tokAddr p + BitVec.ofNat 64 (q + 1)) c Rn sa psn m rfl
    (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl hX1 e20
    (fun b => (hmem b (q + 1) hq1).1) (fun b => (hmem b (q + 1) hq1).2) fun hX2 => ?_
  let R7 : Bool → RegFile := fun b => ((Rn b).write 20#5 (tokAddr p + BitVec.ofNat 64 (q + 1) + 1#64)).write 8#5 (zb8 c)
  have pR7 : Pub R7 := pub_w' (pub_w' pRn 20#5 _) 8#5 _
  -- sub w9, w8, #0x30
  let R9 : Bool → RegFile := fun b => (R7 b).write 9#5 (subwI (zb8 c) 0x30#12)
  have pR9 : Pub R9 := pub_w' pR7 9#5 _
  refine lstepP htl (0x2978 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUB (.gpr 9#5) (.gpr 8#5) 0x030#12 false) R7 R9 sa sa
    (BitVec.ofNat 64 (0x1001000 + (0x2978 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4))) psn psn m rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX2
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ (0x2978 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl, show (R7 b).read 8#5 = zb8 c from rws _ _ _]) pR9 fun hX3 => ?_
  -- cmp w9, #0xa
  let ps5 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12
  refine lstepP htl (0x2978 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x00a#12 false) R9 R9 sa sa
    (BitVec.ofNat 64 (0x1001000 + (0x2978 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4))) psn ps5 m rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [lst]
      rw [pc_add4 _ (0x2978 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) rfl, show (R9 b).read 9#5 = subwI (zb8 c) 0x30#12 from rws _ _ _])
    pR9 fun hX4 => ?_
  have fr9 : ∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 20#5 → r ≠ 28#5 → (R9 b).read r = (Ra b).read r :=
    fun b r n8 n9 n20 n28 => by
      rw [rwn _ _ n9, rwn _ _ n8, rwn _ _ n20]; exact hfr b r n8 n9 n28
  have e28 : ∀ b, (R9 b).read 28#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hA b
  have e20' : ∀ b, (R9 b).read 20#5 = tokAddr p + BitVec.ofNat 64 (q + 1 + 1) := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rws, addr_succ]
  have e8 : ∀ b, (R9 b).read 8#5 = zb8 c := fun b => by
    rw [rwn _ _ (by decide)]; exact rws _ _ _
  have hov : ¬ x * 10 + d > maxLen := by omega
  have hstep : digits maxLen x true ((tokStr p).drop q) =
      digits maxLen (x * 10 + d) true ((tokStr p).drop (q + 1)) := by
    rw [hdrop, digits_cons_dig hdg hov]
  by_cases hdc : isDig c
  · refine lstepP htl (0x2978 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffdc#64)
      R9 R9 sa sa (BitVec.ofNat 64 (0x1001000 + 0x2978)) ps5 ps5 m rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = true := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = true
          rw [b_cc]; exact decide_eq_true hdc
        rw [exec_bcond]; simp only [lst, hT, if_true]
        rfl) pR9 fun hX5 => ?_
    have hlt' : q + 1 < (tokStr p).length := tb_lt_of_nz hq1 (isDig_nz hdc)
    refine ih (q + 1) (x * 10 + d) R9 ps5 (by omega) hdc hlt' (by omega) e28 e20' e8
      (fun b => by rw [fr9 b 23#5 (by decide) (by decide) (by decide) (by decide)]; exact h23 b)
      (fun b => by rw [fr9 b 24#5 (by decide) (by decide) (by decide) (by decide)]; exact h24 b)
      (fun b => by rw [fr9 b 25#5 (by decide) (by decide) (by decide) (by decide)]; exact h25 b)
      pR9 hX5 (fun Rf psf hfr hX => hF Rf psf
        (fun b r n8 n9 n20 n28 => (hfr b r n8 n9 n20 n28).trans (fr9 b r n8 n9 n20 n28)) hX) ?_
    intro x' j hr hij hjl hnd hx' Rn' psn' a28 a20 a8 afr pRn' hX7
    exact hD x' j (hstep.trans hr) (by omega) hjl hnd hx' Rn' psn' a28 a20 a8
      (fun b r n8 n9 n20 n28 => (afr b r n8 n9 n20 n28).trans (fr9 b r n8 n9 n20 n28)) pRn' hX7
  · refine lstepP htl (0x2978 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.bCond .CC 0xffffffffffffffdc#64)
      R9 R9 sa sa (BitVec.ofNat 64 (0x1001000 + 0x29a0)) ps5 ps5 m rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
      (fun b => by
        have hT : ConditionHolds .CC (ps5 b) = false := by
          show ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = false
          rw [b_cc]; exact decide_eq_false hdc
        rw [exec_bcond]; simp only [lst, hT, Bool.false_eq_true, if_false]
        rfl) pR9 fun hX5 => ?_
    have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (q + 1)) =
        some (x * 10 + d, true, (tokStr p).drop (q + 1)) := by
      rcases Nat.lt_or_ge (q + 1) (tokStr p).length with hl | hl
      · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
      · rw [List.drop_eq_nil_of_le hl, digits_nil']
    exact hD (x * 10 + d) (q + 1) (hstep.trans hend) (by omega) hq1 hdc (by omega) R9 ps5 e28 e20' e8 fr9
      pR9 hX5

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLS
/-!
# q850 Task B: the specification side of `list` (capacities, credits, `listRest`/`lstoreRest`)

* `caps_succ`, `caps_one`, `lcap_succ`, `lcap_ge`, `caps_prefix`: `capsUpTo`'s doubling.
* `gr_phys`, `gr_bytes`, `gr_count`, `gr_size`: the credits of `growReqs 8 k` through `capsUpTo k`.
* `lcred_grow`: at a growth (`cnt = 0` or `lcap cnt = cnt`, `cnt < M`), the credits of
  `LCred p M` cover the live array and the new one; `lcred_mono`.
* `list_start`, `lr_step_c`, `lr_step_e`: `list`/`lstore` along the machine's loop.
-/

open ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q796

namespace Q850.Vec

theorem go_ne (k c f : Nat) : capsUpTo.go k c f ≠ [] := by
  cases f <;> simp only [capsUpTo.go] <;> (try split) <;> simp

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => simp [List.getLast?_cons_cons]

theorem go_succ (k : Nat) (hk : 0 < k) : ∀ f c, 0 < c → k ≤ c * 2 ^ f →
    capsUpTo.go (k + 1) c (f + 1) =
      if (capsUpTo.go k c f).getLast? = some k then capsUpTo.go k c f ++ [2 * k]
      else capsUpTo.go k c f := by
  intro f
  induction f with
  | zero =>
    intro c hc hkc
    simp only [Nat.pow_zero, Nat.mul_one] at hkc
    simp only [capsUpTo.go]
    by_cases e : c = k
    · subst e; simp
    · have : k + 1 ≤ c := by omega
      simp [this, e, Ne.symm e]
  | succ f ih =>
    intro c hc hkc
    simp only [capsUpTo.go] at ih ⊢
    by_cases h1 : k ≤ c
    · by_cases e : c = k
      · subst e
        have h2 : ¬ c + 1 ≤ c := by omega
        have h3 : c + 1 ≤ 2 * c := by omega
        simp [h2, h3]
      · have : k + 1 ≤ c := by omega
        simp [h1, this, e, Ne.symm e]
    · have h2 : ¬ k + 1 ≤ c := by omega
      simp only [h1, h2, if_false]
      have hk2 : k ≤ 2 * c * 2 ^ f := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ f) 2, ← Nat.mul_assoc, Nat.mul_comm c 2] at hkc; exact hkc
      have := ih (2 * c) (by omega) hk2
      rw [this, getLast?_cons_ne c (go_ne k (2 * c) f)]
      split <;> simp

theorem caps_zero : capsUpTo 0 = [] := by simp [capsUpTo]

theorem caps_one : capsUpTo 1 = [4] := by decide

theorem caps_ne {k : Nat} (hk : 0 < k) : capsUpTo k ≠ [] := by
  unfold capsUpTo; rw [if_neg (by omega)]; exact go_ne _ _ _

theorem caps_last {k : Nat} (hk : 0 < k) : (capsUpTo k).getLast? = some (lcap k) := by
  unfold lcap
  cases h : (capsUpTo k).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) (caps_ne hk)
  | some x => rfl

theorem caps_succ {k : Nat} (hk : 0 < k) :
    capsUpTo (k + 1) = if lcap k = k then capsUpTo k ++ [2 * k] else capsUpTo k := by
  have e1 : capsUpTo (k + 1) = capsUpTo.go (k + 1) 4 (k + 1 + 1) := by
    unfold capsUpTo; rw [if_neg (by omega)]
  have e2 : capsUpTo k = capsUpTo.go k 4 (k + 1) := by
    unfold capsUpTo; rw [if_neg (by omega)]
  have hp : k ≤ 4 * 2 ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k); rw [Nat.pow_succ]; omega
  rw [e1, go_succ k hk (k + 1) 4 (by omega) hp, ← e2, caps_last hk]
  simp

theorem lcap_zero : lcap 0 = 0 := by simp [lcap, caps_zero]

theorem lcap_one : lcap 1 = 4 := by simp [lcap, caps_one]

theorem lcap_succ {k : Nat} (hk : 0 < k) : lcap (k + 1) = if lcap k = k then 2 * k else lcap k := by
  show ((capsUpTo (k + 1)).getLast?).getD 0 = _
  rw [caps_succ hk]
  by_cases e : lcap k = k
  · rw [if_pos e, if_pos e]; simp
  · rw [if_neg e, if_neg e]; rfl

theorem lcap_ge : ∀ k, 0 < k → k ≤ lcap k ∧ (lcap k = 4 ∨ lcap k = k ∨ 2 * k ≤ lcap k * 2) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [lcap_one]; omega
    · rw [lcap_succ hk]
      have := ih hk
      split <;> omega

theorem lcap_le {k : Nat} (hk : 0 < k) : k ≤ lcap k := (lcap_ge k hk).1

theorem caps_prefix {k k' : Nat} (h : k ≤ k') : capsUpTo k <+: capsUpTo k' := by
  induction k' with
  | zero => rw [Nat.le_zero.1 h]; exact List.prefix_refl _
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k' + 1) with h1 | h1
    · have := ih (by omega)
      rcases Nat.eq_zero_or_pos k' with rfl | hk
      · rw [Nat.le_zero.1 (by omega : k ≤ 0), caps_zero]; exact List.nil_prefix
      · rw [caps_succ hk]
        split
        · exact this.trans (List.prefix_append _ _)
        · exact this
    · rw [show k = k' + 1 by omega]; exact List.prefix_refl _

theorem lcap_mem {k : Nat} (hk : 0 < k) : lcap k ∈ capsUpTo k := by
  have := caps_last hk
  exact List.mem_of_getLast? this

/-! ## Credits -/

theorem gr_phys (k : Nat) :
    reqsPhys (growReqs 8 k) = ((capsUpTo k).map fun c => mallocPhysCost (8 * c)).sum := by
  unfold reqsPhys growReqs
  rw [List.map_map]
  generalize capsUpTo k = l
  suffices ∀ n, ((l.zipIdx n).map ((fun r : Req => mallocPhysCost r.size) ∘ fun x => ⟨8 * x.1, x.2 ≠ 0⟩)).sum
      = (l.map fun c => mallocPhysCost (8 * c)).sum from this 0
  induction l with
  | nil => intro n; rfl
  | cons a l ih => intro n; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]; rfl

theorem gr_bytes (k : Nat) :
    reqsBytes (growReqs 8 k) = ((capsUpTo k).map fun c => mapByteCost (8 * c)).sum := by
  unfold reqsBytes growReqs
  rw [List.map_map]
  generalize capsUpTo k = l
  suffices ∀ n, ((l.zipIdx n).map ((fun r : Req => mapByteCost r.size) ∘ fun x => ⟨8 * x.1, x.2 ≠ 0⟩)).sum
      = (l.map fun c => mapByteCost (8 * c)).sum from this 0
  induction l with
  | nil => intro n; rfl
  | cons a l ih => intro n; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]; rfl

theorem zsum : ∀ (l : List Nat) (n : Nat),
    ((l.zipIdx n).map fun x => 2 + if x.2 = 0 then 0 else 4).sum + (if n = 0 ∧ l ≠ [] then 4 else 0) =
      6 * l.length := by
  intro l
  induction l with
  | nil => intro n; simp
  | cons a l ih =>
    intro n
    have := ih (n + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    by_cases e : n = 0 <;> simp [e] at this ⊢ <;> omega

theorem gr_count (k : Nat) : reqsCount (growReqs 8 k) + (if capsUpTo k = [] then 0 else 4) =
    6 * (capsUpTo k).length := by
  have e : reqsCount (growReqs 8 k) = (((capsUpTo k).zipIdx 0).map fun x => 2 + if x.2 = 0 then 0 else 4).sum := by
    unfold reqsCount growReqs; rw [List.map_map]; congr 1; apply List.map_congr_left; intro x _
    by_cases h : x.2 = 0 <;> simp [mapCountCost, h]
  have := zsum (capsUpTo k) 0
  rw [e]; by_cases h : capsUpTo k = [] <;> simp [h] at this ⊢ <;> omega

theorem zall (P : Nat → Prop) : ∀ (l : List Nat) (n : Nat),
    (∀ x ∈ l.zipIdx n, P x.1) ↔ ∀ c ∈ l, P c := by
  intro l
  induction l with
  | nil => intro n; simp
  | cons a l ih => intro n; simp only [List.zipIdx_cons, List.mem_cons, forall_eq_or_imp, ih (n + 1)]

theorem gr_size {k R : Nat} : (∀ r ∈ growReqs 8 k, r.size ≤ R) ↔ ∀ c ∈ capsUpTo k, 8 * c ≤ R := by
  unfold growReqs
  constructor
  · intro h c hc
    exact (zall (fun c => 8 * c ≤ R) _ 0).1 (fun x hx => h _ (List.mem_map.2 ⟨x, hx, rfl⟩)) c hc
  · intro h r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact (zall (fun c => 8 * c ≤ R) _ 0).2 h x hx

theorem mem_le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h; simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem sum_map_prefix {l l' : List Nat} (f : Nat → Nat) (h : l <+: l') :
    (l.map f).sum ≤ (l'.map f).sum := by
  obtain ⟨t, rfl⟩ := h
  simp

/-- Growing the list array: the credits cover the live array and the new one. -/
theorem lcred_grow {p : DrvArgs} {M bb nn tt cnt : Nat} (h : LCred p M bb nn tt) (hc : cnt < M)
    (hg : cnt = 0 ∨ lcap cnt = cnt) (a : BitVec 64) :
    capsUpTo (cnt + 1) = capsUpTo cnt ++ [lcap (cnt + 1)] ∧
    lcap (cnt + 1) = (if cnt = 0 then 4 else 2 * cnt) ∧ 8 * lcap (cnt + 1) ≤ p.R ∧
    Q850.Seal.costP (lblk a cnt) + mallocPhysCost (8 * lcap (cnt + 1)) ≤ bb ∧
    Q850.Seal.costC (lblk a cnt) + mapCountCost (8 * lcap (cnt + 1)) + (if cnt = 0 then 0 else 4) ≤ nn ∧
    Q850.Seal.costB (lblk a cnt) + mapByteCost (8 * lcap (cnt + 1)) ≤ tt := by
  have hcaps : capsUpTo (cnt + 1) = capsUpTo cnt ++ [lcap (cnt + 1)] ∧
      lcap (cnt + 1) = (if cnt = 0 then 4 else 2 * cnt) := by
    rcases Nat.eq_zero_or_pos cnt with rfl | hp
    · exact ⟨by rw [caps_one, caps_zero, lcap_one]; rfl, by rw [lcap_one]; rfl⟩
    · have e : lcap cnt = cnt := by omega
      refine ⟨by rw [caps_succ hp, if_pos e, lcap_succ hp, if_pos e], by rw [lcap_succ hp, if_pos e,
        if_neg (by omega)]⟩
  refine ⟨hcaps.1, hcaps.2, ?_⟩
  have hpre := caps_prefix (show cnt + 1 ≤ M by omega)
  rw [hcaps.1] at hpre
  obtain ⟨hP, hC, hB, hS⟩ := h
  have hmem : lcap (cnt + 1) ∈ capsUpTo M := hpre.subset (by simp)
  refine ⟨gr_size.1 hS _ hmem, ?_, ?_, ?_⟩
  · rw [gr_phys] at hP
    have := sum_map_prefix (fun c => mallocPhysCost (8 * c)) hpre
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at this
    unfold lblk Q850.Seal.costP
    rcases Nat.eq_zero_or_pos cnt with rfl | hp
    · simp [caps_zero, lblk] at this ⊢; omega
    · rw [if_neg (by omega)]
      have hl : lcap cnt ∈ capsUpTo cnt := lcap_mem hp
      have := mem_le_sum (List.mem_map_of_mem (f := fun c => mallocPhysCost (8 * c)) hl)
      simp; omega
  · unfold lblk Q850.Seal.costC
    have hlen := hpre.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have h1 := gr_count M
    rw [if_neg (caps_ne (by omega))] at h1
    rcases Nat.eq_zero_or_pos cnt with rfl | hp
    · simp [mapCountCost]; omega
    · have : 1 ≤ (capsUpTo cnt).length := by
        cases h : capsUpTo cnt with
        | nil => exact absurd h (caps_ne hp)
        | cons _ _ => simp
      rw [if_neg (by omega)]; simp [mapCountCost, show cnt ≠ 0 by omega]; omega
  · rw [gr_bytes] at hB
    have := sum_map_prefix (fun c => mapByteCost (8 * c)) hpre
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at this
    unfold lblk Q850.Seal.costB
    rcases Nat.eq_zero_or_pos cnt with rfl | hp
    · simp [caps_zero, lblk] at this ⊢; omega
    · rw [if_neg (by omega)]
      have hl : lcap cnt ∈ capsUpTo cnt := lcap_mem hp
      have := mem_le_sum (List.mem_map_of_mem (f := fun c => mapByteCost (8 * c)) hl)
      simp; omega

theorem lcred_mono {p : DrvArgs} {M M' bb nn tt : Nat} (h : LCred p M bb nn tt) (hM : M' ≤ M) :
    LCred p M' bb nn tt := by
  have hpre := caps_prefix hM
  obtain ⟨hP, hC, hB, hS⟩ := h
  refine ⟨?_, ?_, ?_, gr_size.2 fun c hc => gr_size.1 hS c (hpre.subset hc)⟩
  · rw [gr_phys] at hP ⊢; exact Nat.le_trans (sum_map_prefix _ hpre) hP
  · have hl := hpre.length_le
    have c1 := gr_count M'
    have c2 := gr_count M
    by_cases e : capsUpTo M' = []
    · rw [if_pos e, e] at c1; simp at c1; omega
    · have e2 : capsUpTo M ≠ [] := fun h => e (List.eq_nil_of_prefix_nil (h ▸ hpre))
      rw [if_neg e] at c1; rw [if_neg e2] at c2; omega
  · rw [gr_bytes] at hB ⊢; exact Nat.le_trans (sum_map_prefix _ hpre) hB

/-! ## `list` along the loop -/

theorem asc_colon : ascii ':' = 0x3a#8 := by decide
theorem asc_comma : ascii ',' = 0x2c#8 := by decide
theorem asc_dash : ascii '-' = 0x2d#8 := by decide

/-- `list`'s start after `:` and not `-`. -/
theorem list_start {p : DrvArgs} {jc : Nat} (hjc : jc < (tokStr p).length) (h1 : tb p jc = 0x3a#8)
    (h2 : tb p (jc + 1) ≠ 0x2d#8) :
    list ((tokStr p).drop jc) = listRest ((tokStr p).length - jc) ((tokStr p).drop (jc + 1)) ∧
    lstore ((tokStr p).drop jc) = lstoreRest ((tokStr p).length - jc) ((tokStr p).drop (jc + 1)) := by
  rw [tok_drop_cons hjc, h1]
  rcases Nat.lt_or_ge (jc + 1) (tokStr p).length with hl | hl
  · have e := tok_drop_cons hl
    have hlen : ((tokStr p).drop (jc + 1 + 1)).length + 1 + 1 = (tokStr p).length - jc := by
      simp; omega
    rw [e]
    have h2' : ¬ tb p (jc + 1) = ascii '-' := by rw [asc_dash]; exact h2
    refine ⟨?_, ?_⟩
    · simp only [list, asc_colon, if_true, h2', if_false, List.length_cons]
      rw [← hlen]
    · simp only [lstore, asc_colon, true_and, ne_eq, h2', not_false_eq_true, if_true, List.length_cons]
      rw [← hlen]
  · rw [List.drop_eq_nil_of_le hl, show (tokStr p).length - jc = 0 + 1 by omega]
    refine ⟨?_, ?_⟩
    · simp [list, listRest, num, digits]
    · simp [lstore, lstoreRest, num, digits]

/-- One element of the list: the digits `[i, j)` with value `v`, then the delimiter at `j`. -/
theorem list_step {p : DrvArgs} {F i j v : Nat}
    (hd : digits maxLen 0 false ((tokStr p).drop i) = some (v, true, (tokStr p).drop j))
    (hjl : j ≤ (tokStr p).length) (hdl : tb p j = 0#8 ∨ tb p j = 0x2c#8 ∨ tb p j = 0x3a#8) :
    (tb p j = 0x2c#8 → listRest (F + 1) ((tokStr p).drop i) =
        (listRest F ((tokStr p).drop (j + 1))).map (fun r => (v :: r.1, r.2)) ∧
      lstoreRest (F + 1) ((tokStr p).drop i) = lstoreRest F ((tokStr p).drop (j + 1)) + 1) ∧
    (tb p j ≠ 0x2c#8 → listRest (F + 1) ((tokStr p).drop i) = some ([v], (tokStr p).drop j) ∧
      lstoreRest (F + 1) ((tokStr p).drop i) = 1) := by
  rcases Nat.lt_or_ge j (tokStr p).length with hl | hl
  · have hnz := tb_nz hl
    have e := tok_drop_cons hl
    have hdl' : tb p j = 0x2c#8 ∨ tb p j = 0x3a#8 := by
      rcases hdl with h | h
      · exact absurd h hnz
      · exact h
    have hnum : num maxLen ((tokStr p).drop i) = some (v, tb p j :: (tokStr p).drop (j + 1)) := by
      unfold num; rw [hd, e]
      simp only [asc_colon, asc_comma]
      rw [if_pos (by rcases hdl' with h | h <;> simp [h])]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [listRest, lstoreRest, hnum, asc_comma, hc, if_true]
      exact ⟨trivial, trivial⟩
    · have hc' : ¬ tb p j = ascii ',' := by rw [asc_comma]; exact hc
      simp only [listRest, lstoreRest, hnum, hc', if_false, e]
      exact ⟨trivial, trivial⟩
  · have hj : j = (tokStr p).length := by omega
    subst hj
    have hnum : num maxLen ((tokStr p).drop i) = some (v, []) := by
      unfold num; rw [hd, List.drop_length]
    have hne : tb p (tokStr p).length ≠ 0x2c#8 := by rw [tb_len]; decide
    refine ⟨fun hc => absurd hc hne, fun _ => ?_⟩
    simp only [listRest, lstoreRest, hnum, List.drop_length]
    exact ⟨trivial, trivial⟩


end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLD
/-!
# q850 Task B: `list`'s frame, its protected bytes and its epilogue

`list` runs with `sp = spL p = vq p - 0x70` and saves `x29, x30, x28, …, x19` at `spL + 0x10 …`.
* `LSv`: the saved words (the caller's `x29`, the return address, `x28`…`x19`).
* `LP`: the bytes `list` must leave alone: `do_vec`'s frame outside the three cells, the body's
  blocks `Lx`, `main`'s loop-index slot; `lp_facts`.
* `lr_rw`: scratch bytes are read-write under `LR`.
* `lepi`: the epilogue `0x1003a4c`-`0x1003a68` back to the caller (`VAt` at `o + 4`, `LKeep`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vq_facts (hz : VEnv k H E C env p s Y kind vs j) :
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat + mainFrameSize ≤ 2 ^ 48 ∧
    (vq p).toNat = p.sp.toNat - 0xf0 ∧ (spL p).toNat = p.sp.toNat - 0x160 := by
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, hlo, -, -⟩ := stack_facts hd
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq := vq_toNat (p := p) (by simp only [drvStackNeed] at hlo; omega)
  refine ⟨hlo, h48, hq, ?_⟩
  unfold spL; rw [BitVec.toNat_sub, hq]; simp only [drvStackNeed] at hlo; simp; omega

/-- What the protected bytes are. -/
theorem lp_facts (hz : VEnv k H E C env p s Y kind vs j) {Lx : Live} {ca cn : Nat} {a : BitVec 64}
    (h : LP p Lx ca cn a) :
    (env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ (spL p).toNat + 0x70 ≤ a.toNat ∧
      a.toNat < p.sp.toNat + 0x100) ∨ InLive Lx a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨hLo, hSc, -, -⟩ := lfv hz
  rcases h with ⟨c, hc, -, rfl⟩ | h | h
  · have hsc : DrvScratch p (vq p + BitVec.ofNat 64 c) := by
      have := scr_vq (p := p) hlo c 0 (by omega); simpa using this
    have hn : (vq p + BitVec.ofNat 64 c).toNat = (vq p).toNat + c := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, drvStackNeed] at *; omega
    refine Or.inl ⟨(hSc _ hsc).1, (hSc _ hsc).2, fun hl => (hLo _ hl).1 (hSc _ hsc).1, ?_, ?_⟩ <;>
      rw [hn] <;> simp only [mainFrameSize, drvStackNeed] at * <;> omega
  · exact Or.inr h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hd
    have hml := slot_mainLocals h48 h
    have ho : env.others a := (hreg a (Or.inl (locals_frame h48 hml))).1
    refine Or.inl ⟨ho, env.others_offImage a ho, fun hl => (hLo _ hl).1 ho, ?_, ?_⟩ <;>
      unfold slot InRange at h <;> rw [BitVec.toNat_add] at h <;>
      simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at * <;> omega

/-- Scratch bytes are read-write under `LR`. -/
theorem lr_rw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} (ha : DrvScratch p a) :
    IsRw w.mem a ∧ ¬ InImage a := by
  have ho := ((lfv hz).2.1 a ha).1
  have h1 := hr.pk a (Or.inl ho)
  have h2 := hz.hF.w.pv b a
  have h3 := (stack_facts (tokEntry_drvMem hz.he b)).1 a ha
  exact ⟨isRw_of_pv (h1.1.trans h2.1) (h1.2.trans h2.2) h3.1, h3.2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLE
/-!
# q850 Task B: `list`'s frame helpers and epilogue (`lepi`)

* `scr_spL`, `rw_spL`, `so_spL`, `spL_al`: `list`'s frame is scratch, read-write, aligned.
* `lepi`: `0x1003a4c`-`0x1003a68` (six `ldp`, `add sp, sp, #0x70`, `ret`) from a flat state with
  `LR`, the saved words `LSv` and the protected bytes `LP` as at the call, to `VAt` at the call's
  `o + 4` with `LKeep` and `x0` kept.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem spL_toNat_add (hz : VEnv k H E C env p s Y kind vs j) (off : Nat) (h : off < 0x100) :
    (spL p + BitVec.ofNat 64 off).toNat = (spL p).toNat + off := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at *; omega

theorem scr_spL (hz : VEnv k H E C env p s Y kind vs j) (off i : Nat) (h : off + i < 0x70) :
    DrvScratch p (spL p + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold DrvScratch stackBelow
  rw [spL_toNat_add hz _ (by omega)]
  simp only [drvStackNeed] at hlo; omega

theorem rw_spL (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) (off : Nat) (h : off + 8 ≤ 0x70) :
    StoreOk w.mem (spL p + BitVec.ofNat 64 off) 8 :=
  storeOk_of_off (fun i hi => (lr_rw hz hr (scr_spL hz off i (by omega))).1)
    (fun i hi => (lr_rw hz hr (scr_spL hz off i (by omega))).2)

theorem rw_spL8 (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) (off : Nat) (h : off + 16 ≤ 0x70) :
    StoreOk w.mem (spL p + BitVec.ofNat 64 off + 8#64) 8 := by
  rw [q_add8]; exact rw_spL hz hr (off + 8) (by omega)

theorem spL_al (hz : VEnv k H E C env p s Y kind vs j) : (spL p).toNat % 16 = 0 := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  have hal := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  rw [hs]; simp only [drvStackNeed] at hlo; omega

theorem spL_add (p : DrvArgs) : spL p + BitVec.setWidth 64 (0x070#12) = vq p := by
  have e : BitVec.setWidth 64 (0x070#12) = 0x70#64 := by decide
  unfold spL; rw [e, BitVec.sub_add_cancel]

theorem lRegs_cs (W : State) (o : Nat) (R : RegFile) (i : BitVec 5) (h1 : 19 ≤ i.toNat) (h2 : i.toNat ≤ 29) :
    (lRegs W o R).read i = W.regs.read i := by
  have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨
      i = 27#5 ∨ i = 28#5 ∨ i = 29#5 := by bv_omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lRegs, rd_write]

theorem lRegs_0 (W : State) (o : Nat) (R : RegFile) : (lRegs W o R).read 0#5 = R.read 0#5 := by
  simp [lRegs, rd_write]

/-- **`list`'s epilogue** (`0x1003a4c`-`0x1003a68`) back to the call at offset `o`. -/
theorem lepi (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80) (hoN : NLo (o + 4))
    {Lx Lx' : Live} {bb nn tt bb' nn' tt' : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    {U : Bool → State} {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory}
    (hX : XI (drvSec p false)
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a4c)) (ps b) (m b)))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx' p.O p.Q bb' nn' tt' 0
      (lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a4c)) (ps b) (m b)))
    (hk : ∀ b a, LP p Lx ca cn a → (m b).read8 a = (W b).mem.read8 a)
    (hsv : ∀ b, LSv p o (W b) (m b))
    (h : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) Lx'
        p.O p.Q bb' nn' tt' 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = (R b).read 0#5) →
      (∀ b, (W' b).mem = m b) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a4c)) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hal := spL_al hz
  have pW := xpub hW.xi
  have e : ∀ (i : BitVec 5), 18 < i.toNat → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => pW i (by omega)
  have hrw : ∀ b (off : Nat), off + 8 ≤ 0x70 → RwN (m b) (spL p + BitVec.ofNat 64 off) 8 :=
    fun b off h => (rw_spL hz (hr b) off h).1
  have hrw8 : ∀ b (off : Nat), off + 16 ≤ 0x70 → RwN (m b) (spL p + BitVec.ofNat 64 off + 8#64) 8 :=
    fun b off h => (rw_spL8 hz (hr b) off h).1
  refine lldp htl 0x2a4c 20#5 19#5 0x60#64 R (spL p) ps m (fun b => (W b).regs.read 20#5)
    (fun b => (W b).regs.read 19#5) (e _ (by decide)) (e _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX hal (fun b => hrw b 0x60 (by omega))
    (fun b => hrw8 b 0x60 (by omega)) (fun b => (hsv b).s60) (fun b => (hsv b).s68) fun hX1 => ?_
  refine lldp htl (0x2a4c + 4) 22#5 21#5 0x50#64 _ (spL p) ps m (fun b => (W b).regs.read 22#5)
    (fun b => (W b).regs.read 21#5) (e _ (by decide)) (e _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX1 hal (fun b => hrw b 0x50 (by omega))
    (fun b => hrw8 b 0x50 (by omega)) (fun b => (hsv b).s50) (fun b => (hsv b).s58) fun hX2 => ?_
  refine lldp htl (0x2a4c + 4 + 4) 24#5 23#5 0x40#64 _ (spL p) ps m (fun b => (W b).regs.read 24#5)
    (fun b => (W b).regs.read 23#5) (e _ (by decide)) (e _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX2 hal (fun b => hrw b 0x40 (by omega))
    (fun b => hrw8 b 0x40 (by omega)) (fun b => (hsv b).s40) (fun b => (hsv b).s48) fun hX3 => ?_
  refine lldp htl (0x2a4c + 4 + 4 + 4) 26#5 25#5 0x30#64 _ (spL p) ps m (fun b => (W b).regs.read 26#5)
    (fun b => (W b).regs.read 25#5) (e _ (by decide)) (e _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX3 hal (fun b => hrw b 0x30 (by omega))
    (fun b => hrw8 b 0x30 (by omega)) (fun b => (hsv b).s30) (fun b => (hsv b).s38) fun hX4 => ?_
  refine lldp htl (0x2a4c + 4 + 4 + 4 + 4) 28#5 27#5 0x20#64 _ (spL p) ps m
    (fun b => (W b).regs.read 28#5) (fun b => (W b).regs.read 27#5) (e _ (by decide)) (e _ (by decide))
    rfl (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl hX4 hal
    (fun b => hrw b 0x20 (by omega)) (fun b => hrw8 b 0x20 (by omega)) (fun b => (hsv b).s20)
    (fun b => (hsv b).s28) fun hX5 => ?_
  refine lldp htl (0x2a4c + 4 + 4 + 4 + 4 + 4) 29#5 30#5 0x10#64 _ (spL p) ps m
    (fun b => (W b).regs.read 29#5) (fun _ => BitVec.ofNat 64 (0x1001000 + o + 4)) (e _ (by decide)) rfl
    rfl (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl hX5 hal
    (fun b => hrw b 0x10 (by omega)) (fun b => hrw8 b 0x10 (by omega)) (fun b => (hsv b).s10)
    (fun b => (hsv b).s18) fun hX6 => ?_
  -- add sp, sp, #0x70
  let Rf : Bool → RegFile := fun b => lRegs (W b) o (R b)
  have pRf : Pub Rf := xpub hX6
  refine lstepP htl (0x2a4c + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W64 .ADD .sp .sp 0x070#12 false) Rf Rf
    (spL p) (vq p) (BitVec.ofNat 64 (0x1001000 + (0x2a4c + 4 + 4 + 4 + 4 + 4 + 4 + 4))) ps ps m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX6
    (fun b => by
      rw [exec_addsp]; simp only [lst]; rw [spL_add, pc_add4 _ _ rfl]) pRf fun hX7 => ?_
  -- ret
  have h30 : ∀ b, (Rf b).read 30#5 = BitVec.ofNat 64 (0x1001000 + o + 4) := fun b => rws _ _ _
  refine lstepP htl (0x2a4c + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.ret (.gpr 30#5)) Rf Rf (vq p) (vq p)
    (BitVec.ofNat 64 (0x1001000 + o + 4)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX7
    (fun b => by rw [exec_ret]; simp only [lst]; rw [h30 b]) pRf fun hX8 => ?_
  -- the caller's pair
  have hcl : ∀ c, c < 0xf0 → 0x80 ≤ c → ¬ (0x80 ≤ c ∧ c < 0x88) → ¬ lcells ca cn c := fun c h1 h2 h3 h4 => by
    unfold lcells at h4; omega
  have hfr : ∀ b (c : Nat), c < 0xf0 → ¬ lcells ca cn c →
      (m b).read8 (vq p + BitVec.ofNat 64 c) = (W b).mem.read8 (vq p + BitVec.ofNat 64 c) :=
    fun b c h1 h2 => hk b _ (Or.inl ⟨c, h1, h2, rfl⟩)
  have hfr64 : ∀ b (c : Nat), c + 8 ≤ 0xf0 → (∀ i, i < 8 → ¬ lcells ca cn (c + i)) →
      (m b).read64 (vq p + BitVec.ofNat 64 c) = (W b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
    fun b c h1 h2 => read64_congr (P := fun a => ∃ i, i < 8 ∧ a = vq p + BitVec.ofNat 64 (c + i))
      (fun a ⟨i, hi, ea⟩ => ea ▸ hfr b (c + i) (by omega) (h2 i hi)) _
      (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
  refine h _ ⟨hX8, fun b => rfl, fun b => vr_of_lr (lr_mem hz (hr b) (fun a h => (lfv hz).2.2.2 a h)
      (F := fun _ => False) (fun _ h => h.elim) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl rfl) rfl,
    vsaved_frame hW.sv fun b c h1 h2 => hfr64 b c h2 (fun i hi hl => by unfold lcells at hl; omega),
    fun b => ?_, fun b => ?_, fun b => by
      show (Rf b).read 29#5 = _; rw [lRegs_cs _ _ _ _ (by decide) (by decide)]; exact hW.x29 b⟩
    ⟨fun b i h1 h2 => lRegs_cs _ _ _ _ h1 h2, fun b c h1 h2 => hfr b c h1 h2,
      fun b a ha => hk b a (Or.inr (Or.inl ha))⟩ (fun b => lRegs_0 _ _ _) (fun b => rfl)
  · show (m b).read64 _ = _
    rw [← hW.slotv b]
    obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
    simp only [mainFrameSize] at h48
    have hs1 : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by rw [BitVec.toNat_add]; simp; omega
    exact read64_congr (P := slot p) (fun a ha => hk b a (Or.inr (Or.inr ha))) _ (fun i hi => by
      have hs2 : (p.sp + 0x70#64 + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
        rw [BitVec.toNat_add, hs1]; simp; omega
      unfold slot InRange; rw [hs1, hs2]; omega)
  · show (m b).read32 _ = _
    rw [← hW.kindm b]
    exact read32_congr (P := fun a => ∃ i, i < 4 ∧ a = vq p + BitVec.ofNat 64 (68 + i))
      (fun a ⟨i, hi, ea⟩ => ea ▸ hfr b (68 + i) (by omega) (by unfold lcells; omega)) _
      (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLF
/-!
# q850 Task B: helpers for `list`'s prologue

* `sq_ctx`: the slot's context object lies in the live blocks.
* `tok_memL`: the token's bytes under `LR` (the token is in `argv`, off the body's frame).
* `exec_ccmp`, `cset_colon_nul`: `ccmp w8, #0, #4, ne` and the `cset` after it.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem sq_ctx (hz : VEnv k H E C env p s Y kind vs j) (si : Nat) (a : BitVec 64)
    (h : CtxObj (Q850.Seal.sq p si) a) : InLive p.L a := by
  unfold Q850.Seal.sq at h
  split at h
  · rename_i y hy
    have hm : y ∈ p.ctxs := by
      unfold DrvArgs.ctxs
      exact List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? hy, rfl⟩
    exact (lfv hz).2.2.1 y hm a h
  · exact absurd h.1 (by decide)

/-- The token's bytes under `LR`. -/
theorem tok_memL (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w)
    (i : Nat) (hi : i ≤ (tokStr p).length) :
    w.mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
    w.mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := by
  have hd := tokEntry_drvMem hz.he b
  have hia := tokEntry_drvAt hz.he b
  obtain ⟨ht, -, hm⟩ := tok_cstrAt hd hia.2.2.2.2.2.2.2.2.2.2.1 hia.2.2.2.2.2.2.2.2.2.2.2
  have hR : ROk p (slotS p) := by
    intro a ha
    rcases ha with ha | ha
    · exact rOk_slot (tokEntry_drvMem hz.he false) a ha
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -⟩ :=
        tokEntry_drvMem hz.he false
      exact ⟨fun hm => hdisj a (Or.inr ha) hm, env.others_offImage a (hreg a (Or.inr ha)).1⟩
  have hcY := tok_at hz.he hR hz.hF.w b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hargv, hdisj, -⟩ := hd
  obtain ⟨hLo, -, -, hOL⟩ := lfv hz
  have hc : CStrAt w.mem (tokAddr p) (tokStr p) := by
    refine cstrAt_frame hr.mf hcY (fun j hj hb => ?_)
    have ha : ArgvMem p (tokAddr p + BitVec.ofNat 64 j) := by
      apply hm; unfold InRange
      rw [toNat_add_ofNat _ _ (by have := ht.1; omega)]; omega
    have ho := hargv _ ha
    have hni := env.others_offImage _ ho
    rcases hb with h | h | h | h | h | h | h
    · exact h.2.1 ho
    · exact hni (heapStatic_image h)
    · exact hdisj _ (Or.inr h) ha
    · exact hni (errno_image h)
    · exact hni (errStatic_image h)
    · exact (hLo _ (hOL _ h)).1 ho
    · exact (hLo _ (sq_ctx hz si _ h)).1 ho
  refine ⟨?_, canRead_of 1 _ (fun j hj => by
    have : j = 0 := by omega
    subst this
    simpa using hc.2.2.2 i hi)⟩
  have := cstr_byte hc i hi
  unfold tb
  rw [List.getD_eq_getElem?_getD, this]
  rfl

theorem exec_ccmp (s : State) :
    execInstPure (.condCompareImm .W32 true (.gpr 8#5) 0x00#5 0x4#4 .NE) s
      = { s with pstate := ccmpPS s.pstate (s.readReg .W32 (.gpr 8#5)), pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds .NE s.pstate = true
  · simp only [execInstPure, execCondCompare, hc, if_true, ccmpPS]
    have e : (0x00#5 : BitVec 5).zeroExtend 64 = 0#64 := rfl
    rw [e]; split <;> rename_i h <;> simp [h, CpuState.setPState, CpuState.advancePC]
  · simp only [execInstPure, execCondCompare, hc, ccmpPS, Bool.false_eq_true, if_false]; rfl

/-- `cmp w8, #':'; ccmp w8, #0, #4, ne; cset w0, eq` on a byte. -/
theorem cset_colon_nul : ∀ c : BitVec 8,
    (if ConditionHolds .NE (ccmpPS (flagsWI .SUBS (zb8 c) 0x3a#12) (((zb8 c).truncate 32).zeroExtend 64)) = true then 0#64 else 1#64)
      = if c = 0x3a#8 ∨ c = 0#8 then 1#64 else 0#64 :=
  byte_all (by decide +kernel)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLG
/-!
# q850 Task B: stores into `list`'s frame

* `rd_spL`: a 64-bit read past a 64-bit write 8 bytes away (any base).
* `lw64`: `LR` survives a 64-bit store into `list`'s frame `spL p + c` (`c + 8 ≤ 0x70`).
* `lp_off`: the protected bytes `LP` lie off `list`'s frame.
* `lstpL`: `stp` into `list`'s frame, carrying `LR` and the protected bytes.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem rd_spL (m : Memory) (x v : BitVec 64) (c1 c2 : Nat)
    (h : (c1 + 8 ≤ c2 ∨ c2 + 8 ≤ c1) ∧ c1 < 256 ∧ c2 < 256) :
    (m.write64 (x + BitVec.ofNat 64 c2) v).read64 (x + BitVec.ofNat 64 c1) =
      m.read64 (x + BitVec.ofNat 64 c1) := by
  refine read64_write64_apart _ _ _ _ fun i hi => ?_
  unfold Off
  have e : x + BitVec.ofNat 64 c1 + BitVec.ofNat 64 i - (x + BitVec.ofNat 64 c2) =
      BitVec.ofNat 64 (c1 + i) - BitVec.ofNat 64 c2 := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
  rcases h with ⟨h | h, h1, h2⟩ <;> omega

theorem lp_off (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c' : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c' w) {ca cn : Nat} {a : BitVec 64}
    (ha : LP p Lx ca cn a) (c i : Nat) (h : c + i < 0x70) : a ≠ spL p + BitVec.ofNat 64 c + BitVec.ofNat 64 i := by
  rintro rfl
  have hs := scr_spL hz c i h
  rcases lp_facts hz ha with ⟨-, -, -, h1, -⟩ | ⟨e, he, hin⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, spL_toNat_add hz _ (by omega)] at h1; omega
  · exact (hr.lx e he _ hin).2.1 ((lfv hz).2.1 _ hs).1

/-- `LR` across a 64-bit store into `list`'s frame. -/
theorem lw64 (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c' : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c' w) (c : Nat) (hc : c + 8 ≤ 0x70)
    (v : BitVec 64) (hm : w'.mem = w.mem.write64 (spL p + BitVec.ofNat 64 c) v)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hos : w'.os = w.os) :
    LR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c' w' := by
  have hrw := (rw_spL hz hr c hc).1
  refine lr_mem hz hr (lfv hz).2.2.2 (F := fun a => ∃ i, i < 8 ∧ a = spL p + BitVec.ofNat 64 c + BitVec.ofNat 64 i)
    (fun a ⟨i, hi, e⟩ => Or.inl (e ▸ scr_spL hz c i (by omega))) (fun a ha => ?_) (fun a => ?_) htp hos
  · have hoff : Off a (spL p + BitVec.ofNat 64 c) 8 := off_of_ne fun i hi e => ha ⟨i, hi, e⟩
    rw [hm]
    exact ⟨(write64_pv v hrw a).1, (write64_pv v hrw a).2, read8_write64_off _ _ _ _ hoff⟩
  · rw [hm]; exact write64_pv v hrw a

/-- A protected byte across a 64-bit store into `list`'s frame. -/
theorem lkw64 (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c' : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c' w) {ca cn : Nat} {a : BitVec 64}
    (ha : LP p Lx ca cn a) (m : Memory) (c : Nat) (hc : c + 8 ≤ 0x70) (v : BitVec 64) :
    (m.write64 (spL p + BitVec.ofNat 64 c) v).read8 a = m.read8 a :=
  read8_write64_off _ _ _ _ (off_of_ne fun i hi => lp_off hz hr ha c i (by omega))

/-- `stp xa, xc, [sp, #cc]` in `list`'s frame, carrying `LR` and the protected bytes. -/
theorem lstpL (hz : VEnv k H E C env p s Y kind vs j) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (a c : BitVec 5) (cc : Nat) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    {Lx : Live} {bb nn tt : Nat} {ca cn : Nat} {W : Bool → State}
    (hdec : decode (word o) = some (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp (BitVec.ofNat 64 cc))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (ha' : (Ra false).read a = (Ra true).read a) (hc' : (Ra false).read c = (Ra true).read c)
    (hcc : cc + 16 ≤ 0x70)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) (spL p) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
      (lst (U b) (Ra b) (spL p) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hk : ∀ b a, LP p Lx ca cn a → (m b).read8 a = (W b).mem.read8 a)
    (h : XI (drvSec p false) (fun b => lst (U b) (Ra b) (spL p) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (spL p + BitVec.ofNat 64 cc) ((Ra b).read a)).write64
          (spL p + BitVec.ofNat 64 (cc + 8)) ((Ra b).read c))) →
      (∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
        (lst (U b) (Ra b) (spL p) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
          (((m b).write64 (spL p + BitVec.ofNat 64 cc) ((Ra b).read a)).write64
            (spL p + BitVec.ofNat 64 (cc + 8)) ((Ra b).read c)))) →
      (∀ b a', LP p Lx ca cn a' → (((m b).write64 (spL p + BitVec.ofNat 64 cc) ((Ra b).read a)).write64
            (spL p + BitVec.ofNat 64 (cc + 8)) ((Ra b).read c)).read8 a' = (W b).mem.read8 a') →
      TReach k St (fun b => lst (U b) (Ra b) (spL p) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        (((m b).write64 (spL p + BitVec.ofNat 64 cc) ((Ra b).read a)).write64
          (spL p + BitVec.ofNat 64 (cc + 8)) ((Ra b).read c))) Q) :
    TReach k St (fun b => lst (U b) (Ra b) (spL p) (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  have e8 := q_add8 (spL p) cc
  refine lstp htl o a c (BitVec.ofNat 64 cc) Ra (spL p) ps m hdec ho h4 hnl ha hc ha' hc' hX (spL_al hz)
    (fun b => rw_spL hz (hr b) cc (by omega)) (fun b => by rw [e8]; exact rw_spL hz (hr b) (cc + 8) (by omega))
    fun hX1 => ?_
  simp only [e8] at hX1 ⊢
  refine h hX1 (fun b => ?_) (fun b a' ha' => ?_)
  · refine lw64 hz (w := lst (U b) (Ra b) (spL p) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
      ((m b).write64 (spL p + BitVec.ofNat 64 cc) ((Ra b).read a))) ?_ (cc + 8) (by omega) _ rfl rfl rfl
    exact lw64 hz (hr b) cc (by omega) _ rfl rfl rfl
  · rw [lkw64 hz (hr b) ha' _ (cc + 8) (by omega), lkw64 hz (hr b) ha' _ cc (by omega)]; exact hk b a' ha'

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLH
/-!
# q850 Task B: `list`'s zero return and small steps

* `lrT`: `LR` across a step that keeps memory.
* `lldbO`: `ldrb wd, [xn, #off]` on flat states (same byte in both runs).
* `lzero`: `0x1003a48` (`mov w0, wzr`) and the epilogue, back to the caller with `x0 = 0`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem lrT (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {U : State} {R R' : RegFile} {sp sp' pc pc' : BitVec 64}
    {ps ps' : PState} {m : Memory}
    (hr : LR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c (lst U R sp pc ps m)) :
    LR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c (lst U R' sp' pc' ps' m) :=
  lr_mem hz hr (lfv hz).2.2.2 (F := fun _ => False) (fun _ h => h.elim) (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl⟩) rfl rfl

/-- `ldrb wd, [xn, #off]` on flat states. -/
theorem lldbO {U : Bool → State} (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off a : BitVec 64)
    (c : BitVec 8) (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (ha : ∀ b, (Ra b).read n = a) (hc : ∀ b, (m b).read8 (a + off) = c)
    (hr : ∀ b, (m b).canRead (a + off) 1 = true)
    (h : XI (drvSec p false) (fun b => lst (U b) ((Ra b).write d (zb8 c)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => lst (U b) ((Ra b).write d (zb8 c)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q :=
  lldr htl o .W32 .B8 d (.Offset (.gpr n) off) (a + off) (fun _ => zb8 c) Ra sa ps m hdec ho h4 hd
    (Or.inr rfl) hnl hX (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp [evalAddrMode, CpuState.readReg64, hn, lst, ha b]) hr
    (fun b => by simp only [ldVal, Mem.readSized, lst]; rw [hc b]; exact zx_ldb _) h

/-- **`list` returns 0** from `0x1003a48`. -/
theorem lzero (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80) (hoN : NLo (o + 4))
    {Lx Lx' : Live} {bb nn tt bb' nn' tt' : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    {U : Bool → State} {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory}
    (hX : XI (drvSec p false)
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a48)) (ps b) (m b)))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx' p.O p.Q bb' nn' tt' 0
      (lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a48)) (ps b) (m b)))
    (hk : ∀ b a, LP p Lx ca cn a → (m b).read8 a = (W b).mem.read8 a)
    (hsv : ∀ b, LSv p o (W b) (m b))
    (h : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) Lx'
        p.O p.Q bb' nn' tt' 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 0#64) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a48)) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  refine lstepP htl 0x2a48 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R
    (fun b => (R b).write 0#5 0#64) (spL p) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a4c)) ps ps m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX
    (fun b => by rw [Q786.exec_movwzr _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2a48 rfl])
    (pub_w' (xpub hX) 0#5 0#64) fun hX1 => ?_
  exact lepi hz hca hoN hW hX1 (fun b => lrT hz (hr b)) hk hsv
    fun W' hV hK h0 _ => h W' hV hK fun b => (h0 b).trans (rws _ _ _)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLI
/-!
# q850 Task B: `list`'s prologue (`bl` at the caller, `0x10038d0`-`0x10038fc`)

`lpro`: from the caller's `bl list` (`VAt` at offset `o`) through the frame set-up and the test of
the first byte: not `':'` → `0x1003a48` (`lzero`, the caller's `hf`); `':'` → `0x1003900` with `LR`,
the protected bytes, the saved words `LSv`, `x0`-`x2` the cells, `x8` the cursor.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The saved words after `list`'s six `stp`. -/
theorem lsv_mk (W : State) (o : Nat) (m : Memory)
    (v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64)
    (h29 : v29 = W.regs.read 29#5) (h30 : v30 = BitVec.ofNat 64 (0x1001000 + o + 4))
    (h28 : v28 = W.regs.read 28#5) (h27 : v27 = W.regs.read 27#5)
    (h26 : v26 = W.regs.read 26#5) (h25 : v25 = W.regs.read 25#5)
    (h24 : v24 = W.regs.read 24#5) (h23 : v23 = W.regs.read 23#5)
    (h22 : v22 = W.regs.read 22#5) (h21 : v21 = W.regs.read 21#5)
    (h20 : v20 = W.regs.read 20#5) (h19 : v19 = W.regs.read 19#5) :
    LSv p o W ((((((((((((m.write64 (spL p + BitVec.ofNat 64 0x10) v29).write64
      (spL p + BitVec.ofNat 64 (0x10 + 8)) v30).write64 (spL p + BitVec.ofNat 64 0x20) v28).write64
      (spL p + BitVec.ofNat 64 (0x20 + 8)) v27).write64 (spL p + BitVec.ofNat 64 0x30) v26).write64
      (spL p + BitVec.ofNat 64 (0x30 + 8)) v25).write64 (spL p + BitVec.ofNat 64 0x40) v24).write64
      (spL p + BitVec.ofNat 64 (0x40 + 8)) v23).write64 (spL p + BitVec.ofNat 64 0x50) v22).write64
      (spL p + BitVec.ofNat 64 (0x50 + 8)) v21).write64 (spL p + BitVec.ofNat 64 0x60) v20).write64
      (spL p + BitVec.ofNat 64 (0x60 + 8)) v19) := by
  subst h29 h30 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19
  constructor <;> (try rw [q_add8]) <;>
    repeat (first | rw [read64_write64_same] | rw [rd_spL _ _ _ _ _ (by decide)])

theorem lpro (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat} {off : BitVec 64}
    (hdec : decode (word o) = some (.bl off)) (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0)
    (hoff : BitVec.ofNat 64 (0x1001000 + o) + off = 0x10038d0#64) (hnl : NLo o) (hoN : NLo (o + 4))
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80)
    {Lx : Live} {bb nn tt jc : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    (hx0 : ∀ b, (W b).regs.read 0#5 = vq p + 0x80#64)
    (hcur : ∀ b, (W b).mem.read64 (vq p + 0x80#64) = tokAddr p + BitVec.ofNat 64 jc)
    (hjc : jc ≤ (tokStr p).length)
    (hc : tb p jc = 0x3a#8 → ∀ (R : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory),
      XI (drvSec p false)
        (fun b => lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2900)) (ps b) (m b)) →
      (∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
        (lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2900)) (ps b) (m b))) →
      (∀ b a, LP p Lx ca cn a → (m b).read8 a = (W b).mem.read8 a) →
      (∀ b, LSv p o (W b) (m b)) →
      (∀ b (r : BitVec 5), r.toNat ≤ 2 → (R b).read r = (W b).regs.read r) →
      (∀ b, (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 jc) →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2900)) (ps b) (m b))
        (Q810D.TokGoalX H E C env p s))
    (hf : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) Lx
        p.O p.Q bb nn tt 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 0#64) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have pW := xpub hW.xi
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  have e0 : W = fun b => lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate
      (W b).mem := funext fun b => by rw [← hW.pc b, ← (hW.r b).sp]; rfl
  have hr0 : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
      (lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate (W b).mem) := fun b => by
    rw [show lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate (W b).mem = W b from
      congrFun e0.symm b]
    exact lr_of_vr (hW.r b)
  rw [e0]
  -- bl list
  let R1 : Bool → RegFile := fun b => (W b).regs.write 30#5 (BitVec.ofNat 64 (0x1001000 + (o + 4)))
  have pR1 : Pub R1 := pub_w' pW 30#5 _
  refine lstepP htl o (.bl off) (fun b => (W b).regs) R1 (vq p) (vq p)
    (BitVec.ofNat 64 (0x1001000 + 0x28d0)) (fun b => (W b).pstate) (fun b => (W b).pstate)
    (fun b => (W b).mem) hdec (by omega) h4 (by simp) rfl (fun _ _ => rfl) hnl
    (by rw [← e0]; exact hW.xi)
    (fun b => by rw [exec_bl]; simp only [lst]; rw [hoff, pc_add4 _ o rfl]) pR1 fun hX1 => ?_
  -- sub sp, sp, #0x70
  refine lstepP htl 0x28d0 (.addSubImm .W64 .SUB .sp .sp 0x070#12 false) R1 R1 (vq p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x28d4)) (fun b => (W b).pstate) (fun b => (W b).pstate)
    (fun b => (W b).mem) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nlo_ok (by decide) (by decide)) hX1
    (fun b => by
      rw [exec_subsp]; simp only [lst]
      rw [show BitVec.setWidth 64 (0x070#12) = 0x70#64 by decide, pc_add4 _ 0x28d0 rfl]; rfl) pR1 fun hX2 => ?_
  -- ldr x8, [x0]
  have hrw80 : ∀ b, RwN (W b).mem (vq p + BitVec.ofNat 64 0x80) 8 := fun b i hi =>
    (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo 0x80 i (by omega))).1
  refine lldr htl 0x28d4 .W64 .X64 8#5 (.Offset (.gpr 0#5) 0#64) (vq p + BitVec.ofNat 64 0x80)
    (fun _ => tokAddr p + BitVec.ofNat 64 jc) R1 (spL p) (fun b => (W b).pstate) (fun b => (W b).mem)
    rfl (by decide) (by decide) rfl (Or.inr rfl) (nlo_ok (by decide) (by decide)) hX2
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((0 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false, lst]
      show ((R1 b).read 0#5 + 0#64, none) = _
      rw [rwn _ _ (by decide), hx0 b, BitVec.add_zero])
    (fun b => canRead_rw (hrw80 b))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hcur b) fun hX3 => ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (tokAddr p + BitVec.ofNat 64 jc)
  have pR2 : Pub R2 := pub_w' pR1 8#5 _
  -- stp x29, x30, [sp, #0x10]
  refine lstpL (ca := ca) (cn := cn) hz htl 0x28d8 29#5 30#5 0x10 R2 (fun b => (W b).pstate) (fun b => (W b).mem) rfl
    (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl (pR2 _ (by decide)) (pR2 _ (by decide))
    (by decide) hX3 (fun b => lrT hz (hr0 b)) (fun _ _ _ => rfl) fun hX4 hr4 hk4 => ?_
  -- add x29, sp, #0x10
  let R3 : Bool → RegFile := fun b => (R2 b).write 29#5 (spL p + BitVec.setWidth 64 (0x010#12))
  have pR3 : Pub R3 := pub_w' pR2 29#5 _
  refine lstepP htl 0x28dc (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x010#12 false) R2 R3 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x28e0)) (fun b => (W b).pstate) (fun b => (W b).pstate) _ rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
    (fun b => by rw [exec_addspr _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x28dc rfl]) pR3 fun hX5 => ?_
  -- stp x28, x27, [sp, #0x20]
  refine lstpL hz htl 0x28e0 28#5 27#5 0x20 R3 (fun b => (W b).pstate) _ rfl
    (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl (pR3 _ (by decide)) (pR3 _ (by decide))
    (by decide) hX5 (fun b => lrT hz (hr4 b)) hk4 fun hX6 hr6 hk6 => ?_
  -- ldrb w9, [x8]
  have htm := fun b => tok_memL hz (hr6 b) jc hjc
  refine lldbO htl 0x28e4 9#5 8#5 0#64 (tokAddr p + BitVec.ofNat 64 jc) (tb p jc) R3 (spL p)
    (fun b => (W b).pstate) _ rfl (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl hX6
    (fun b => by rw [rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by rw [BitVec.add_zero]; exact (htm b).1) (fun b => by rw [BitVec.add_zero]; exact (htm b).2)
    fun hX7 => ?_
  let R4 : Bool → RegFile := fun b => (R3 b).write 9#5 (zb8 (tb p jc))
  have pR4 : Pub R4 := pub_w' pR3 9#5 _
  -- stp x26, x25, [sp, #0x30]
  refine lstpL hz htl 0x28e8 26#5 25#5 0x30 R4 (fun b => (W b).pstate) _ rfl
    (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl (pR4 _ (by decide)) (pR4 _ (by decide))
    (by decide) hX7 (fun b => lrT hz (hr6 b)) hk6 fun hX8 hr8 hk8 => ?_
  -- stp x24, x23, [sp, #0x40]
  refine lstpL hz htl 0x28ec 24#5 23#5 0x40 R4 (fun b => (W b).pstate) _ rfl
    (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl (pR4 _ (by decide)) (pR4 _ (by decide))
    (by decide) hX8 hr8 hk8 fun hX9 hr9 hk9 => ?_
  -- cmp w9, #0x3a
  let ps1 : Bool → PState := fun _ => flagsWI .SUBS (zb8 (tb p jc)) 0x03a#12
  refine lstepP htl 0x28f0 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false) R4 R4 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x28f4)) (fun b => (W b).pstate) ps1 _ rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX9
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x28f0 rfl, show (R4 b).read 9#5 = zb8 (tb p jc) from rws _ _ _]) pR4 fun hX10 => ?_
  -- stp x22, x21, [sp, #0x50]
  refine lstpL hz htl 0x28f4 22#5 21#5 0x50 R4 ps1 _ rfl
    (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl (pR4 _ (by decide)) (pR4 _ (by decide))
    (by decide) hX10 (fun b => lrT hz (hr9 b)) hk9 fun hX11 hr11 hk11 => ?_
  -- stp x20, x19, [sp, #0x60]
  refine lstpL hz htl 0x28f8 20#5 19#5 0x60 R4 ps1 _ rfl
    (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl (pR4 _ (by decide)) (pR4 _ (by decide))
    (by decide) hX11 hr11 hk11 fun hX12 hr12 hk12 => ?_
  -- b.ne 0x1003a48
  by_cases hcol : tb p jc = 0x3a#8
  · refine lstepP htl 0x28fc (.bCond .NE 0x000000000000014c#64) R4 R4 (spL p) (spL p)
      (BitVec.ofNat 64 (0x1001000 + 0x2900)) ps1 ps1 _ rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX12
      (fun b => by
        have hT : ConditionHolds .NE (ps1 b) = false := by
          show ConditionHolds .NE (flagsWI .SUBS (zb8 (tb p jc)) 0x03a#12) = false
          rw [Q796.b_ne3a]; exact decide_eq_false (fun h => h hcol)
        rw [exec_bcond]; simp only [lst, hT, Bool.false_eq_true, if_false]; rfl) pR4 fun hX13 => ?_
    refine hc hcol R4 ps1 _ hX13 (fun b => lrT hz (hr12 b)) hk12
      (fun b => lsv_mk (W b) o (W b).mem _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write]; rfl)
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write]))
      (fun b r hr => ?_) (fun b => ?_)
    · have n9 : r ≠ 9#5 := fun e => by subst e; simp at hr
      have n29 : r ≠ 29#5 := fun e => by subst e; simp at hr
      have n8 : r ≠ 8#5 := fun e => by subst e; simp at hr
      have n30 : r ≠ 30#5 := fun e => by subst e; simp at hr
      show (R4 b).read r = _
      rw [rwn _ _ n9, rwn _ _ n29, rwn _ _ n8, rwn _ _ n30]
    · show (R4 b).read 8#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  · refine lstepP htl 0x28fc (.bCond .NE 0x000000000000014c#64) R4 R4 (spL p) (spL p)
      (BitVec.ofNat 64 (0x1001000 + 0x2a48)) ps1 ps1 _ rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX12
      (fun b => by
        have hT : ConditionHolds .NE (ps1 b) = true := by
          show ConditionHolds .NE (flagsWI .SUBS (zb8 (tb p jc)) 0x03a#12) = true
          rw [Q796.b_ne3a]; exact decide_eq_true hcol
        rw [exec_bcond]; simp only [lst, hT, if_true]; rfl) pR4 fun hX13 => ?_
    exact lzero hz hca hoN hW hX13 (fun b => lrT hz (hr12 b)) hk12
      (fun b => lsv_mk (W b) o (W b).mem _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write]; rfl)
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])
        (by simp [R4, R3, R2, R1, rd_write]) (by simp [R4, R3, R2, R1, rd_write])) hf

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLJ
/-!
# q850 Task B: `list`'s stores into `do_vec`'s cells; the `:-` spec

* `lwC`, `lkC`, `lsvC`: a 64-bit store into `do_vec`'s frame cell `vq + c` keeps `LR`, the protected
  bytes (when `c` is one of `list`'s cells) and `list`'s saved words.
* `lstrC`: `str rt, [xn]` with `xn = vq + c` on flat states, carrying the three.
* `list_dash`: `list` after `:-`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vq_spL (p : DrvArgs) (c : Nat) : vq p + BitVec.ofNat 64 c = spL p + BitVec.ofNat 64 (0x70 + c) := by
  unfold spL; rw [BitVec.ofNat_add]; bv_omega

theorem rd_vqC (m : Memory) (v : BitVec 64) (c1 c : Nat) (hc1 : c1 + 8 ≤ 0x70) (hc : c + 8 ≤ 0x90) :
    (m.write64 (vq p + BitVec.ofNat 64 c) v).read64 (spL p + BitVec.ofNat 64 c1) =
      m.read64 (spL p + BitVec.ofNat 64 c1) := by
  rw [vq_spL, rd_spL _ _ _ _ _ (by omega)]

theorem lsvC {o : Nat} {W : State} {m : Memory} (h : LSv p o W m) (c : Nat) (hc : c + 8 ≤ 0x90)
    (v : BitVec 64) : LSv p o W (m.write64 (vq p + BitVec.ofNat 64 c) v) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rd_vqC _ _ 0x10 c (by omega) hc]; exact a1
  · rw [q_add8, rd_vqC _ _ (0x10 + 8) c (by omega) hc, ← q_add8]; exact a2
  · rw [rd_vqC _ _ 0x20 c (by omega) hc]; exact a3
  · rw [q_add8, rd_vqC _ _ (0x20 + 8) c (by omega) hc, ← q_add8]; exact a4
  · rw [rd_vqC _ _ 0x30 c (by omega) hc]; exact a5
  · rw [q_add8, rd_vqC _ _ (0x30 + 8) c (by omega) hc, ← q_add8]; exact a6
  · rw [rd_vqC _ _ 0x40 c (by omega) hc]; exact a7
  · rw [q_add8, rd_vqC _ _ (0x40 + 8) c (by omega) hc, ← q_add8]; exact a8
  · rw [rd_vqC _ _ 0x50 c (by omega) hc]; exact a9
  · rw [q_add8, rd_vqC _ _ (0x50 + 8) c (by omega) hc, ← q_add8]; exact a10
  · rw [rd_vqC _ _ 0x60 c (by omega) hc]; exact a11
  · rw [q_add8, rd_vqC _ _ (0x60 + 8) c (by omega) hc, ← q_add8]; exact a12

/-- `LR` across a 64-bit store into `do_vec`'s frame. -/
theorem lwC (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c' : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c' w) (c : Nat) (hc : c + 8 ≤ 0xf0)
    (v : BitVec 64) (hm : w'.mem = w.mem.write64 (vq p + BitVec.ofNat 64 c) v)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hos : w'.os = w.os) :
    LR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c' w' := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have hrw : RwN w.mem (vq p + BitVec.ofNat 64 c) 8 := fun i hi => (lr_rw hz hr (scr_vq hlo c i (by omega))).1
  refine lr_mem hz hr (lfv hz).2.2.2 (F := fun a => ∃ i, i < 8 ∧ a = vq p + BitVec.ofNat 64 c + BitVec.ofNat 64 i)
    (fun a ⟨i, hi, e⟩ => Or.inl (e ▸ scr_vq hlo c i (by omega))) (fun a ha => ?_) (fun a => ?_) htp hos
  · have hoff : Off a (vq p + BitVec.ofNat 64 c) 8 := off_of_ne fun i hi e => ha ⟨i, hi, e⟩
    rw [hm]
    exact ⟨(write64_pv v hrw a).1, (write64_pv v hrw a).2, read8_write64_off _ _ _ _ hoff⟩
  · rw [hm]; exact write64_pv v hrw a

/-- A protected byte across a 64-bit store into one of `list`'s cells. -/
theorem lkC (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c' : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c' w) {ca cn : Nat} {a : BitVec 64}
    (ha : LP p Lx ca cn a) (m : Memory) (c : Nat) (hc : c + 8 ≤ 0xf0)
    (hcl : ∀ i, i < 8 → lcells ca cn (c + i)) (v : BitVec 64) :
    (m.write64 (vq p + BitVec.ofNat 64 c) v).read8 a = m.read8 a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  refine read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ?_)
  have hn : (vq p + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = (vq p).toNat + c + i := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at *
    omega
  subst e
  rcases ha with ⟨c2, hc2, hnl, e2⟩ | ⟨e', he', hin⟩ | h
  · have hn2 : (vq p + BitVec.ofNat 64 c2).toNat = (vq p).toNat + c2 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at *; omega
    have := congrArg BitVec.toNat e2
    rw [hn, hn2] at this
    exact hnl (by have := hcl i hi; rwa [show c2 = c + i by omega])
  · exact (hr.lx e' he' _ hin).2.1 ((lfv hz).2.1 _ (scr_vq hlo c i (by omega))).1
  · unfold slot InRange at h; rw [hn] at h; rw [BitVec.toNat_add] at h
    simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at *; omega

/-- `str rt, [xn]` into one of `list`'s cells (`xn = vq + c`). -/
theorem lstrC (hz : VEnv k H E C env p s Y kind vs j) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (rt : Reg) (n : BitVec 5) (c : Nat) (v : BitVec 64) (Ra : Bool → RegFile) (sa : BitVec 64)
    (ps : Bool → PState) (m : Bool → Memory) {Lx : Live} {bb nn tt : Nat} {ca cn o' : Nat}
    {W : Bool → State}
    (hdec : decode (word o) = some (.str .X64 rt (.Offset (.gpr n) 0#64)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hn : (n == 31#5) = false)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hrn : ∀ b, (Ra b).read n = vq p + BitVec.ofNat 64 c)
    (hv : ∀ b, (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)).readReg64 rt = v)
    (hc : c + 8 ≤ 0x90) (hcl : ∀ i, i < 8 → lcells ca cn (c + i))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
      (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (hk : ∀ b a, LP p Lx ca cn a → (m b).read8 a = (W b).mem.read8 a)
    (hsv : ∀ b, LSv p o' (W b) (m b))
    (h : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).write64 (vq p + BitVec.ofNat 64 c) v)) →
      (∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
        (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
          ((m b).write64 (vq p + BitVec.ofNat 64 c) v))) →
      (∀ b a, LP p Lx ca cn a → ((m b).write64 (vq p + BitVec.ofNat 64 c) v).read8 a = (W b).mem.read8 a) →
      (∀ b, LSv p o' (W b) ((m b).write64 (vq p + BitVec.ofNat 64 c) v)) →
      TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b)
        ((m b).write64 (vq p + BitVec.ofNat 64 c) v)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  refine lstr64 htl o rt (.Offset (.gpr n) 0#64) (vq p + BitVec.ofNat 64 c) v Ra sa ps m hdec ho h4 hnl hX
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp [evalAddrMode, CpuState.readReg64, hn, lst, hrn b])
    (fun b => storeOk_of_off (fun i hi => (lr_rw hz (hr b) (scr_vq hlo c i (by omega))).1)
      (fun i hi => (lr_rw hz (hr b) (scr_vq hlo c i (by omega))).2)) hv fun hX1 => ?_
  exact h hX1 (fun b => lwC hz (hr b) c (by omega) v rfl rfl rfl)
    (fun b a ha => (lkC hz (hr b) ha _ c (by omega) hcl v).trans (hk b a ha))
    (fun b => lsvC (hsv b) c hc v)

/-- `list` after `:-`. -/
theorem list_dash {jc : Nat} (hjc : jc < (tokStr p).length) (h1 : tb p jc = 0x3a#8)
    (h2 : tb p (jc + 1) = 0x2d#8) :
    ((tb p (jc + 2) = 0x3a#8 ∨ tb p (jc + 2) = 0#8) →
      list ((tokStr p).drop jc) = some ([], (tokStr p).drop (jc + 2)) ∧ jc + 2 ≤ (tokStr p).length) ∧
    (¬ (tb p (jc + 2) = 0x3a#8 ∨ tb p (jc + 2) = 0#8) → list ((tokStr p).drop jc) = none) := by
  have hl1 : jc + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (by rw [h2]; decide)
  rw [tok_drop_cons hjc, tok_drop_cons hl1, h1, h2]
  rcases Nat.lt_or_ge (jc + 1 + 1) (tokStr p).length with hl | hl
  · rw [tok_drop_cons hl]
    have hnz := tb_nz hl
    refine ⟨fun h => ⟨?_, by omega⟩, fun h => ?_⟩
    · have h' : tb p (jc + 1 + 1) = 0x3a#8 := by rcases h with h | h; exact h; exact absurd h hnz
      simp [list, asc_colon, asc_dash, h']
    · have h' : ¬ tb p (jc + 1 + 1) = 0x3a#8 := fun e => h (Or.inl e)
      simp [list, asc_colon, asc_dash, h']
  · rw [List.drop_eq_nil_of_le hl]
    have hj : jc + 2 = (tokStr p).length := by omega
    refine ⟨fun _ => ⟨by simp [list, asc_colon, asc_dash], by omega⟩,
      fun h => absurd (Or.inr (by rw [hj]; exact tb_len p)) h⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLK
/-!
# q850 Task B: `list` after the `:` (`0x1003900`-`0x1003930`)

`lcol`: `mov x20, x8; ldrb w9, [x20, #1]!; cmp w9, #'-'; b.ne`:
* `-`: the cells get `0`, the cursor `jc + 2`, `0`; `w0 = 1` iff the next byte is `:` or the end;
  the epilogue; the caller's `hs` (empty list) or `hf`;
* otherwise: on to `0x1003934` (`x20 = tok + jc + 1`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem exec_csetw (s : State) :
    execInstPure (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) s
      = { s with regs := s.regs.write 0#5 (cselv s.pstate), pc := s.pc + 4#64 } := by
  unfold cselv
  by_cases hc : ConditionHolds .NE s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hc] <;> decide

theorem cselv_colon_nul (c : BitVec 8) :
    cselv (ccmpPS (flagsWI .SUBS (zb8 c) 0x3a#12) (((zb8 c).truncate 32).zeroExtend 64))
      = if c = 0x3a#8 ∨ c = 0#8 then 1#64 else 0#64 := cset_colon_nul c

theorem b_ne2d : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x2d#12) = decide (c ≠ 0x2d#8) :=
  byte_all (by decide +kernel)

theorem rdw8 (U : State) (R : RegFile) (sp pc : BitVec 64) (ps : PState) (m : Memory) (c : BitVec 8)
    (h : R.read 8#5 = zb8 c) :
    (lst U R sp pc ps m).readReg .W32 (.gpr 8#5) = ((zb8 c).truncate 32).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, lst, h]

theorem addr_add2 (A : BitVec 64) (i : Nat) :
    A + BitVec.ofNat 64 i + (0x002#12).zeroExtend 64 = A + BitVec.ofNat 64 (i + 2) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem addr_add2' (A : BitVec 64) (i : Nat) :
    A + BitVec.ofNat 64 i + 2#64 = A + BitVec.ofNat 64 (i + 2) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem tok_memLs (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {U : State} {R : RegFile} {sp pc : BitVec 64} {ps : PState}
    {m : Memory} (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c (lst U R sp pc ps m))
    (i : Nat) (hi : i ≤ (tokStr p).length) :
    m.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧ m.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true :=
  tok_memL hz hr i hi

theorem lcol (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80 ∧ (ca + 8 ≤ cn ∨ cn + 8 ≤ ca))
    (hoN : NLo (o + 4))
    {Lx : Live} {bb nn tt jc : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    (hx0 : ∀ b, (W b).regs.read 0#5 = vq p + 0x80#64)
    (hx1 : ∀ b, (W b).regs.read 1#5 = vq p + BitVec.ofNat 64 ca)
    (hx2 : ∀ b, (W b).regs.read 2#5 = vq p + BitVec.ofNat 64 cn)
    (hjc : jc ≤ (tokStr p).length) (hcol : tb p jc = 0x3a#8)
    {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory}
    (hX : XI (drvSec p false)
      (fun b => lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2900)) (ps b) (m b)))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
      (lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2900)) (ps b) (m b)))
    (hk : ∀ b a, LP p Lx ca cn a → (m b).read8 a = (W b).mem.read8 a)
    (hsv : ∀ b, LSv p o (W b) (m b))
    (hR : ∀ b (r : BitVec 5), r.toNat ≤ 2 → (R b).read r = (W b).regs.read r)
    (h8 : ∀ b, (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 jc)
    (hs : ∀ (jc' : Nat) (xs : List Nat) (a : BitVec 64) (W' : Bool → State),
      list ((tokStr p).drop jc) = some (xs, (tokStr p).drop jc') →
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4))
        (Lx ++ lblk a xs.length) p.O p.Q (bb - Q850.Seal.costP (lblk a xs.length))
        (nn - Q850.Seal.costC (lblk a xs.length)) (tt - Q850.Seal.costB (lblk a xs.length)) 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 1#64) →
      (∀ b, (W' b).mem.read64 (vq p + 0x80#64) = tokAddr p + BitVec.ofNat 64 jc') →
      (∀ b, (W' b).mem.read64 (vq p + BitVec.ofNat 64 ca) = a) →
      (∀ b, (W' b).mem.read64 (vq p + BitVec.ofNat 64 cn) = BitVec.ofNat 64 xs.length) →
      (∀ b, LArr (W' b).mem a xs) → (xs = [] → a = 0#64) → jc' ≤ (tokStr p).length →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s))
    (hf : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) Lx
        p.O p.Q bb nn tt 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 0#64) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s))
    (hnd : tb p (jc + 1) ≠ 0x2d#8 → ∀ (R' : Bool → RegFile) (ps' : Bool → PState) (m' : Bool → Memory),
      XI (drvSec p false)
        (fun b => lst (W b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2934)) (ps' b) (m' b)) →
      (∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
        (lst (W b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2934)) (ps' b) (m' b))) →
      (∀ b a, LP p Lx ca cn a → (m' b).read8 a = (W b).mem.read8 a) →
      (∀ b, LSv p o (W b) (m' b)) →
      (∀ b (r : BitVec 5), r.toNat ≤ 2 → (R' b).read r = (W b).regs.read r) →
      (∀ b, (R' b).read 20#5 = tokAddr p + BitVec.ofNat 64 (jc + 1)) →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (W b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2934)) (ps' b) (m' b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2900)) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hlt : jc < (tokStr p).length := tb_lt_of_nz hjc (by rw [hcol]; decide)
  -- mov x20, x8
  let R5 : Bool → RegFile := fun b => (R b).write 20#5 (tokAddr p + BitVec.ofNat 64 jc)
  have pR5 : Pub R5 := pub_w' (xpub hX) 20#5 _
  refine lstepP htl 0x2900 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 8#5) .LSL 0) R R5 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2904)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; simp only [lst]; rw [h8 b, pc_add4 _ 0x2900 rfl]) pR5
    fun hX1 => ?_
  -- ldrb w9, [x20, #1]!
  have htm1 := fun b => tok_memLs hz (hr b) (jc + 1) (by omega)
  have e20 : ∀ b, (R5 b).read 20#5 = tokAddr p + BitVec.ofNat 64 jc := fun b => rws _ _ _
  refine lldbW htl 0x2904 9#5 20#5 (.PreIndex (.gpr 20#5) 1#64)
    (tokAddr p + BitVec.ofNat 64 (jc + 1)) (tokAddr p + BitVec.ofNat 64 (jc + 1)) (tb p (jc + 1)) R5 (spL p)
    ps m rfl (by decide) (by decide) (nlo_ok (by decide) (by decide)) hX1
    (fun b => by
      rw [Q796.exec_ldrbPre _ _ _ _ rfl rfl (by simp only [lst]; rw [e20 b, addr_succ]; exact (htm1 b).2)]
      simp only [lst]
      rw [e20 b, addr_succ, (htm1 b).1, pc_add4 _ 0x2904 rfl])
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, lst]; rw [if_neg (by decide), e20 b, addr_succ])
    (fun b => (htm1 b).2) fun hX2 => ?_
  let R6 : Bool → RegFile := fun b =>
    ((R5 b).write 20#5 (tokAddr p + BitVec.ofNat 64 (jc + 1))).write 9#5 (zb8 (tb p (jc + 1)))
  have pR6 : Pub R6 := pub_w' (pub_w' pR5 20#5 _) 9#5 _
  -- cmp w9, #'-'
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 (tb p (jc + 1))) 0x02d#12
  refine lstepP htl 0x2908 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x02d#12 false) R6 R6 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x290c)) ps psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX2
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x2908 rfl, show (R6 b).read 9#5 = zb8 (tb p (jc + 1)) from rws _ _ _]) pR6 fun hX3 => ?_
  have hR6 : ∀ b (r : BitVec 5), r.toNat ≤ 2 → (R6 b).read r = (W b).regs.read r := fun b r hr2 => by
    have n9 : r ≠ 9#5 := fun e => by subst e; simp at hr2
    have n20 : r ≠ 20#5 := fun e => by subst e; simp at hr2
    show (R6 b).read r = _
    rw [rwn _ _ n9, rwn _ _ n20, rwn _ _ n20]; exact hR b r hr2
  by_cases hd' : tb p (jc + 1) ≠ 0x2d#8
  · have hd := hd'
    refine lstepP htl 0x290c (.bCond .NE 0x0000000000000028#64) R6 R6 (spL p) (spL p)
      (BitVec.ofNat 64 (0x1001000 + 0x2934)) psA psA m rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
      (fun b => by
        have hT : ConditionHolds .NE (psA b) = true := by
          show ConditionHolds .NE (flagsWI .SUBS (zb8 (tb p (jc + 1))) 0x02d#12) = true
          rw [b_ne2d]; exact decide_eq_true hd
        rw [exec_bcond]; simp only [lst, hT, if_true]; rfl) pR6 fun hX4 => ?_
    refine hnd hd R6 psA m hX4 (fun b => lrT hz (hr b)) hk hsv hR6 fun b => ?_
    show (R6 b).read 20#5 = _
    rw [rwn _ _ (by decide)]; exact rws _ _ _
  have hd : tb p (jc + 1) = 0x2d#8 := Decidable.of_not_not hd'
  refine lstepP htl 0x290c (.bCond .NE 0x0000000000000028#64) R6 R6 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2910)) psA psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
    (fun b => by
      have hT : ConditionHolds .NE (psA b) = false := by
        show ConditionHolds .NE (flagsWI .SUBS (zb8 (tb p (jc + 1))) 0x02d#12) = false
        rw [b_ne2d]; exact decide_eq_false (fun h => h hd)
      rw [exec_bcond]; simp only [lst, hT, Bool.false_eq_true, if_false]; rfl) pR6 fun hX4 => ?_
  have hl1 : jc + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (by rw [hd]; decide)
  have e8 : ∀ b, (R6 b).read 8#5 = tokAddr p + BitVec.ofNat 64 jc := fun b => by
    show (R6 b).read 8#5 = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact h8 b
  -- add x9, x8, #2
  let R7 : Bool → RegFile := fun b => (R6 b).write 9#5 (tokAddr p + BitVec.ofNat 64 (jc + 2))
  have pR7 : Pub R7 := pub_w' pR6 9#5 _
  refine lstepP htl 0x2910 (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 8#5) 0x002#12 false) R6 R7 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2914)) psA psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [lst]; rw [e8 b, addr_add2, pc_add4 _ 0x2910 rfl]) pR7
    fun hX5 => ?_
  have hR7 : ∀ b (r : BitVec 5), r.toNat ≤ 2 → (R7 b).read r = (W b).regs.read r := fun b r hr2 => by
    have n9 : r ≠ 9#5 := fun e => by subst e; simp at hr2
    show (R7 b).read r = _
    rw [rwn _ _ n9]; exact hR6 b r hr2
  have e78 : ∀ b, (R7 b).read 8#5 = tokAddr p + BitVec.ofNat 64 jc := fun b => by
    show (R7 b).read 8#5 = _
    rw [rwn _ _ (by decide)]; exact e8 b
  -- str xzr, [x1]
  refine lstrC (ca := ca) (cn := cn) hz htl 0x2914 .xzr 1#5 ca 0#64 R7 (spL p) psA m rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl hX5
    (fun b => (hR7 b 1#5 (by decide)).trans (hx1 b)) (fun b => by simp [CpuState.readReg64])
    (by omega) (fun i hi => by unfold lcells; omega) (fun b => lrT hz (hr b)) hk hsv
    fun hX6 hr6 hk6 hsv6 => ?_
  -- str x9, [x0]
  refine lstrC (ca := ca) (cn := cn) hz htl 0x2918 (.gpr 9#5) 0#5 0x80 (tokAddr p + BitVec.ofNat 64 (jc + 2))
    R7 (spL p) psA _ rfl (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl hX6
    (fun b => (hR7 b 0#5 (by decide)).trans (hx0 b))
    (fun b => by simp only [CpuState.readReg64, lst]; exact rws _ _ _)
    (by omega) (fun i hi => by unfold lcells; omega) hr6 hk6 hsv6 fun hX7 hr7 hk7 hsv7 => ?_
  -- str xzr, [x2]
  refine lstrC (ca := ca) (cn := cn) hz htl 0x291c .xzr 2#5 cn 0#64 R7 (spL p) psA _ rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl hX7
    (fun b => (hR7 b 2#5 (by decide)).trans (hx2 b)) (fun b => by simp [CpuState.readReg64])
    (by omega) (fun i hi => by unfold lcells; omega) hr7 hk7 hsv7 fun hX8 hr8 hk8 hsv8 => ?_
  -- ldrb w8, [x8, #2]
  have htm2 := fun b => tok_memLs hz (hr8 b) (jc + 2) (by omega)
  refine lldbO htl 0x2920 8#5 8#5 2#64 (tokAddr p + BitVec.ofNat 64 jc) (tb p (jc + 2)) R7 (spL p) psA _
    rfl (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl hX8 e78
    (fun b => by rw [addr_add2']; exact (htm2 b).1) (fun b => by rw [addr_add2']; exact (htm2 b).2)
    fun hX9 => ?_
  let R8 : Bool → RegFile := fun b => (R7 b).write 8#5 (zb8 (tb p (jc + 2)))
  have pR8 : Pub R8 := pub_w' pR7 8#5 _
  -- cmp w8, #':'
  let psB : Bool → PState := fun _ => flagsWI .SUBS (zb8 (tb p (jc + 2))) 0x03a#12
  refine lstepP htl 0x2924 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x03a#12 false) R8 R8 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2928)) psA psB _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX9
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x2924 rfl, show (R8 b).read 8#5 = zb8 (tb p (jc + 2)) from rws _ _ _]) pR8 fun hX10 => ?_
  -- ccmp w8, #0, #4, ne
  let psC : Bool → PState := fun _ =>
    ccmpPS (flagsWI .SUBS (zb8 (tb p (jc + 2))) 0x03a#12) (((zb8 (tb p (jc + 2))).truncate 32).zeroExtend 64)
  refine lstepP htl 0x2928 (.condCompareImm .W32 true (.gpr 8#5) 0x00#5 0x4#4 .NE) R8 R8 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x292c)) psB psC _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX10
    (fun b => by
      rw [exec_ccmp, rdw8 _ _ _ _ _ _ _ (rws _ _ _)]; simp only [lst]
      rw [pc_add4 _ 0x2928 rfl]) pR8 fun hX11 => ?_
  -- cset w0, eq  (csinc w0, wzr, wzr, ne)
  let v0 : BitVec 64 := if tb p (jc + 2) = 0x3a#8 ∨ tb p (jc + 2) = 0#8 then 1#64 else 0#64
  let R9 : Bool → RegFile := fun b => (R8 b).write 0#5 v0
  have pR9 : Pub R9 := pub_w' pR8 0#5 _
  refine lstepP htl 0x292c (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) R8 R9 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2930)) psC psC _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX11
    (fun b => by
      rw [exec_csetw]; simp only [lst]
      rw [show cselv (psC b) = v0 from cselv_colon_nul _, pc_add4 _ 0x292c rfl]) pR9 fun hX12 => ?_
  -- b 0x1003a4c
  refine lstepP htl 0x2930 (.b 0x000000000000011c#64) R9 R9 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a4c)) psC psC _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX12
    (fun b => by rw [Q786.exec_b]; simp only [lst]; rfl) pR9 fun hX13 => ?_
  refine lepi hz ⟨hca.1, hca.2.1, hca.2.2.1, hca.2.2.2.1⟩ hoN hW hX13 (fun b => lrT hz (hr8 b)) hk8 hsv8
    fun W' hV hK h0 hm => ?_
  have h0' : ∀ b, (W' b).regs.read 0#5 = v0 := fun b => (h0 b).trans (rws _ _ _)
  by_cases hok : tb p (jc + 2) = 0x3a#8 ∨ tb p (jc + 2) = 0#8
  · obtain ⟨hl, hle⟩ := (list_dash hlt hcol hd).1 hok
    have e : lblk (0#64) ([] : List Nat).length = [] := by simp [lblk]
    refine hs (jc + 2) [] 0#64 W' hl ?_ hK (fun b => by rw [h0' b]; simp [v0, hok]) (fun b => ?_)
      (fun b => ?_) (fun b => ?_) (fun b i h => absurd h (by simp)) (fun _ => rfl) hle
    · rw [e]; simpa [Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB] using hV
    · rw [hm b, rd_spL _ _ _ 0x80 cn (by omega), read64_write64_same]
    · rw [hm b, rd_spL _ _ _ ca cn (by omega), rd_spL _ _ _ ca 0x80 (by omega), read64_write64_same]
    · rw [hm b, read64_write64_same]; rfl
  · exact hf W' hV hK fun b => by rw [h0' b]; simp [v0, hok]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLL
/-!
# q850 Task B: `list`'s loop head invariant `LH` and the constants (`0x1003934`-`0x1003960`)

`LH … xs a i F R ps m`: at `0x1003964` with the entries `xs` stored in the array `a` (none: `a = 0`),
the cursor `x20 = tok + i`, the remaining fuel `F`; the allocator at `Lx ++ lblk a |xs|`.
`lconst`: from `lcol`'s continuation (not `-`) to `LH` with `xs = []`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem lblk_nil (a : BitVec 64) : lblk a ([] : List Nat).length = [] := by simp [lblk]

/-- The constants, `0x1003934`-`0x1003960`, to `LH` with no entry. -/
theorem lconst (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    {Lx : Live} {bb nn tt jc : Nat} {W : Bool → State}
    (hjc : jc ≤ (tokStr p).length) (hcol : tb p jc = 0x3a#8) (hnd : tb p (jc + 1) ≠ 0x2d#8)
    (hcr : LCred p (lstore ((tokStr p).drop jc)) bb nn tt)
    {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory}
    (hX : XI (drvSec p false)
      (fun b => lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2934)) (ps b) (m b)))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O p.Q bb nn tt 0
      (lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2934)) (ps b) (m b)))
    (hk : ∀ b a, LP p Lx ca cn a → (m b).read8 a = (W b).mem.read8 a)
    (hsv : ∀ b, LSv p o (W b) (m b))
    (hR : ∀ b (r : BitVec 5), r.toNat ≤ 2 → (R b).read r = (W b).regs.read r)
    (h20 : ∀ b, (R b).read 20#5 = tokAddr p + BitVec.ofNat 64 (jc + 1))
    (h : ∀ (R' : Bool → RegFile),
      LH H E C env p s Y vs o ca cn Lx bb nn tt jc W W [] 0#64 (jc + 1) ((tokStr p).length - jc) R' ps m →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (W b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2964)) (ps b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (W b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2934)) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hlt : jc < (tokStr p).length := tb_lt_of_nz hjc (by rw [hcol]; decide)
  have pR := xpub hX
  -- the final register file, written in the program's order
  let R1 : Bool → RegFile := fun b => (R b).write 13#5 1#64
  let R2 : Bool → RegFile := fun b => (R1 b).write 24#5 0x9999999999999999#64
  let R3 : Bool → RegFile := fun b => (R2 b).write 21#5 0#64
  let R4 : Bool → RegFile := fun b => (R3 b).write 13#5 0x0000100000000001#64
  let R5 : Bool → RegFile := fun b => (R4 b).write 10#5 0#64
  let R6 : Bool → RegFile := fun b => (R5 b).write 22#5 0#64
  let R7 : Bool → RegFile := fun b => (R6 b).write 23#5 0x10000000000#64
  let R8 : Bool → RegFile := fun b => (R7 b).write 24#5 0x199999999999999a#64
  let R9 : Bool → RegFile := fun b => (R8 b).write 25#5 10#64
  let R10 : Bool → RegFile := fun b => (R9 b).write 12#5 1#64
  let R11 : Bool → RegFile := fun b => (R10 b).write 13#5 0x0400100000000001#64
  let R12 : Bool → RegFile := fun b => (R11 b).write 14#5 4#64
  refine lstepP htl 0x2934 (.moveWide .W64 .MOVZ (.gpr 13#5) 0x0001#16 0) R R1 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2938)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2934 rfl]; rfl)
    (pub_w' pR _ _) fun hX1 => ?_
  refine lstepP htl 0x2938 (.logicalImm .W64 .ORR (.gpr 24#5) .xzr 0x9999999999999999#64) R1 R2 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x293c)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX1
    (fun b => by rw [exec_orrI _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2938 rfl])
    (pub_w' (pub_w' pR _ _) _ _) fun hX2 => ?_
  have pR2 : Pub R2 := pub_w' (pub_w' pR _ _) _ _
  refine lstepP htl 0x293c (.logicalShift .W64 .ORR (.gpr 21#5) .xzr .xzr .LSL 0) R2 R3 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2940)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX2
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x293c rfl])
    (pub_w' pR2 _ _) fun hX3 => ?_
  have pR3 : Pub R3 := pub_w' pR2 _ _
  refine lstepP htl 0x2940 (.moveWide .W64 .MOVK (.gpr 13#5) 0x1000#16 32) R3 R4 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2944)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x2940 rfl, show (R3 b).read 13#5 = 1#64 from by
          show (R3 b).read 13#5 = _; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _]
      rfl)
    (pub_w' pR3 _ _) fun hX4 => ?_
  have pR4 : Pub R4 := pub_w' pR3 _ _
  refine lstepP htl 0x2944 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr .xzr .LSL 0) R4 R5 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2948)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2944 rfl])
    (pub_w' pR4 _ _) fun hX5 => ?_
  have pR5 : Pub R5 := pub_w' pR4 _ _
  refine lstepP htl 0x2948 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr .xzr .LSL 0) R5 R6 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x294c)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX5
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2948 rfl])
    (pub_w' pR5 _ _) fun hX6 => ?_
  have pR6 : Pub R6 := pub_w' pR5 _ _
  refine lstepP htl 0x294c (.moveWide .W64 .MOVZ (.gpr 23#5) 0x0100#16 32) R6 R7 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2950)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX6
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x294c rfl]; rfl)
    (pub_w' pR6 _ _) fun hX7 => ?_
  have pR7 : Pub R7 := pub_w' pR6 _ _
  refine lstepP htl 0x2950 (.logicalImm .W64 .EOR (.gpr 24#5) (.gpr 24#5) 0x8000000000000003#64) R7 R8
    (spL p) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2954)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX7
    (fun b => by
      rw [exec_eorI _ _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x2950 rfl, show (R7 b).read 24#5 = 0x9999999999999999#64 from by
        show (R7 b).read 24#5 = _
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
          rwn _ _ (by decide)]; exact rws _ _ _]
      rfl)
    (pub_w' pR7 _ _) fun hX8 => ?_
  have pR8 : Pub R8 := pub_w' pR7 _ _
  refine lstepP htl 0x2954 (.moveWide .W32 .MOVZ (.gpr 25#5) 0x000a#16 0) R8 R9 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2958)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX8
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2954 rfl]; rfl)
    (pub_w' pR8 _ _) fun hX9 => ?_
  have pR9 : Pub R9 := pub_w' pR8 _ _
  refine lstepP htl 0x2958 (.moveWide .W32 .MOVZ (.gpr 12#5) 0x0001#16 0) R9 R10 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x295c)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX9
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2958 rfl]; rfl)
    (pub_w' pR9 _ _) fun hX10 => ?_
  have pR10 : Pub R10 := pub_w' pR9 _ _
  refine lstepP htl 0x295c (.moveWide .W64 .MOVK (.gpr 13#5) 0x0400#16 48) R10 R11 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2960)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX10
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x295c rfl, show (R10 b).read 13#5 = 0x0000100000000001#64 from by
        show (R10 b).read 13#5 = _
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
          rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _]
      rfl)
    (pub_w' pR10 _ _) fun hX11 => ?_
  have pR11 : Pub R11 := pub_w' pR10 _ _
  refine lstepP htl 0x2960 (.moveWide .W32 .MOVZ (.gpr 14#5) 0x0004#16 0) R11 R12 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2964)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX11
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2960 rfl]; rfl)
    (pub_w' pR11 _ _) fun hX12 => ?_
  obtain ⟨hl1, hl2⟩ := list_start hlt hcol hnd
  refine h R12 ⟨hX12, fun b => ?_, hk, hsv, fun b i hi => absurd hi (by simp), fun _ => rfl,
    fun b r hr2 => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, ?_, ?_, by omega, by omega, hcr⟩
  · rw [lblk_nil]
    simpa [Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB] using lrT hz (hr b)
  · have hne : ∀ d : BitVec 5, 10 ≤ d.toNat → r ≠ d := fun d hd e => by subst e; omega
    show (R12 b).read r = _
    simp only [R12, R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1]
    rw [rwn _ _ (hne _ (by decide)), rwn _ _ (hne _ (by decide)), rwn _ _ (hne _ (by decide)),
      rwn _ _ (hne _ (by decide)), rwn _ _ (hne _ (by decide)), rwn _ _ (hne _ (by decide)),
      rwn _ _ (hne _ (by decide)), rwn _ _ (hne _ (by decide)), rwn _ _ (hne _ (by decide)),
      rwn _ _ (hne _ (by decide)), rwn _ _ (hne _ (by decide)), rwn _ _ (hne _ (by decide))]
    exact hR b r hr2
  · show (R12 b).read 10#5 = _; simp [R12, R11, R10, R9, R8, R7, R6, R5, rd_write]
  · show (R12 b).read 12#5 = _; simp [R12, R11, R10, rd_write]
  · show (R12 b).read 13#5 = _; simp [R12, R11, rd_write]
  · show (R12 b).read 14#5 = _; simp [R12, rd_write]
  · show (R12 b).read 20#5 = _
    simp only [R12, R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact h20 b
  · show (R12 b).read 21#5 = _; simp [R12, R11, R10, R9, R8, R7, R6, R5, R4, R3, rd_write, lcap_zero]
  · show (R12 b).read 22#5 = _; simp [R12, R11, R10, R9, R8, R7, R6, rd_write]
  · show (R12 b).read 23#5 = _; simp [R12, R11, R10, R9, R8, R7, rd_write]
  · show (R12 b).read 24#5 = _; simp [R12, R11, R10, R9, R8, rd_write]
  · show (R12 b).read 25#5 = _; simp [R12, R11, R10, R9, rd_write]
  · rw [hl1]; cases listRest ((tokStr p).length - jc) ((tokStr p).drop (jc + 1)) <;> simp
  · rw [hl2]; simp

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLM
/-!
# q850 Task B: libc `free` under `XI`; `list`'s failure exit (`0x1003a40`-`0x1003a48`)

* `xfree`, `xfree_null` (GENERIC): libc `free(ptr)` of a live block / `free(NULL)` under `XI S`
  (as `Q804.New.gr_xrealloc`).
* `lblk_disj`, `lkeepC`, `lp_keepC`, `lsv_keepC`: what an allocator call from `list`'s frame keeps.
* `lfail`: `mov x0, x10; bl free; mov w0, wzr` and the epilogue, to the caller's failure
  continuation, the array's credits given back.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

section
variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- **GENERIC** libc `free(ptr)` of the live block at index `idx` under `XI`. -/
theorem xfree (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt idx : Nat) (lo : BitVec 64)
    (e : BitVec 64 × Nat)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = freeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites freeAddr)
    (hne : r ≠ freeAddr)
    (hblk : blockAt L idx = some e) (h0 : ∀ b, (T b).regs.read 0#5 = e.1)
    (hfree : ∀ a, InRange e.1 e.2 a → ¬ S.mem a)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (InRange e.1 e.2) (InRange e.1 e.2) (T b) (U b) ∧
        H env (L.eraseIdx idx) R (bb + freePhysRefund e.2) (nn + mapCountCost e.2)
          (tt + mapByteCost e.2) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := lfArgs S L R bb nn tt idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hH.free env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · exact ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), hstk b, hstko b⟩,
      ⟨e, hblk, h0 b, fun a ha hs => hfree a ha hs⟩⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e', -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
  obtain ⟨e', he', hp, hi⟩ := (hpost b).2.2
  have : e' = e := by
    have := hblk.symm.trans he'
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hi⟩

/-- **GENERIC** libc `free(NULL)` under `XI`. -/
theorem xfree_null (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = freeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites freeAddr)
    (hne : r ≠ freeAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = 0#64)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        H env L R bb nn tt (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := lfArgs S L R bb nn tt 0 lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hH.free_null env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · exact ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), hstk b, hstko b⟩, h0 b⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)

end

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The blocks `Lx` and `L2` are disjoint. -/
theorem lblk_disj (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ L2) O' Q' bb nn tt c w) {a : BitVec 64}
    (ha : InLive Lx a) : ∀ e ∈ L2, ¬ InRange e.1 e.2 a := by
  have hl := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  rw [List.pairwise_append, List.pairwise_append] at hl
  obtain ⟨f, hf, hfa⟩ := ha
  intro e he hea
  exact hl.2.1.2.2 f hf e he a hfa hea

/-- What an allocator call from `list`'s frame keeps. -/
theorem lkeepC (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ L2) O' Q' bb nn tt c w) (hsp : w.sp = spL p)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive L2 a)
    (hp : HeapCallPost env (p.L ++ (Lx ++ L2)) p.stackLo X X w w') {a : BitVec 64}
    (ha : (env.others a ∧ ¬ InImage a ∧ (spL p).toNat ≤ a.toNat) ∨
      (InLive Lx a ∧ ∀ e ∈ L2, ¬ InRange e.1 e.2 a)) :
    w'.mem.read8 a = w.mem.read8 a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  simp only [drvStackNeed] at hlo
  refine (hp.2.1 a fun h => ?_).2.2
  rcases ha with ⟨ho, hi, hge⟩ | ⟨hL, hn⟩
  · rcases h with h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · have := h.2; rw [hsp] at this; omega
    · exact hi (errno_image h)
    · obtain ⟨e, he, hea⟩ := hX a h
      exact (hr.lx e (List.mem_append_right _ he) a hea).2.1 ho
  · obtain ⟨f, hf, hfa⟩ := hL
    have hlx := hr.lx f (List.mem_append_left _ hf) a hfa
    rcases h with h | h | h | h | h
    · exact h.1 (Q850.Seal.inLive_r (Q850.Seal.inLive_l ⟨f, hf, hfa⟩))
    · exact hlx.2.2 (heapStatic_image h)
    · have h2 : DrvScratch p a := by
        unfold DrvScratch stackBelow; have := h.2; rw [hsp] at this
        exact ⟨h.1, by omega⟩
      exact hlx.2.1 ((lfv hz).2.1 a h2).1
    · exact hlx.2.2 (errno_image h)
    · obtain ⟨e, he, hea⟩ := hX a h
      exact hn e he hea

theorem lp_keepC (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ L2) O' Q' bb nn tt c w) (hsp : w.sp = spL p)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive L2 a)
    (hp : HeapCallPost env (p.L ++ (Lx ++ L2)) p.stackLo X X w w') {ca cn : Nat} {a : BitVec 64}
    (ha : LP p Lx ca cn a) : w'.mem.read8 a = w.mem.read8 a := by
  refine lkeepC hz hr hsp hX hp ?_
  rcases lp_facts hz ha with ⟨h1, h2, -, h4, -⟩ | h
  · exact Or.inl ⟨h1, h2, by omega⟩
  · exact Or.inr ⟨h, lblk_disj hz hr h⟩

/-- `LSv` survives a memory change keeping `[spL, spL + 0x70)`. -/
theorem lsv_congr (hz : VEnv k H E C env p s Y kind vs j) {o : Nat} {W : State} {m m' : Memory}
    (h : LSv p o W m)
    (hk : ∀ a, (spL p).toNat ≤ a.toNat → a.toNat < (spL p).toNat + 0x70 → m'.read8 a = m.read8 a) :
    LSv p o W m' := by
  have r : ∀ c, c + 8 ≤ 0x70 → m'.read64 (spL p + BitVec.ofNat 64 c) = m.read64 (spL p + BitVec.ofNat 64 c) :=
    fun c hc => Q786.read64_congr (P := fun a => (spL p).toNat ≤ a.toNat ∧ a.toNat < (spL p).toNat + 0x70)
      (fun a ha => hk a ha.1 ha.2) _ fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, spL_toNat_add hz _ (by omega)]; omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r 0x10 (by omega)]; exact a1
  · rw [q_add8, r _ (by omega), ← q_add8]; exact a2
  · rw [r 0x20 (by omega)]; exact a3
  · rw [q_add8, r _ (by omega), ← q_add8]; exact a4
  · rw [r 0x30 (by omega)]; exact a5
  · rw [q_add8, r _ (by omega), ← q_add8]; exact a6
  · rw [r 0x40 (by omega)]; exact a7
  · rw [q_add8, r _ (by omega), ← q_add8]; exact a8
  · rw [r 0x50 (by omega)]; exact a9
  · rw [q_add8, r _ (by omega), ← q_add8]; exact a10
  · rw [r 0x60 (by omega)]; exact a11
  · rw [q_add8, r _ (by omega), ← q_add8]; exact a12

theorem lsv_keepC (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ L2) O' Q' bb nn tt c w) (hsp : w.sp = spL p)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive L2 a)
    (hp : HeapCallPost env (p.L ++ (Lx ++ L2)) p.stackLo X X w w') {o : Nat} {W : State}
    (h : LSv p o W w.mem) : LSv p o W w'.mem := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  simp only [drvStackNeed] at hlo
  refine lsv_congr hz h fun a h1 h2 => lkeepC hz hr hsp hX hp (Or.inl ?_)
  have hsc : DrvScratch p a := by unfold DrvScratch stackBelow; omega
  exact ⟨((lfv hz).2.1 a hsc).1, ((lfv hz).2.1 a hsc).2, h1⟩

theorem scr_below (hz : VEnv k H E C env p s Y kind vs j) {a : BitVec 64}
    (h : stackBelow p.stackLo (spL p) a) : DrvScratch p a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  simp only [drvStackNeed] at hlo
  unfold DrvScratch stackBelow at *; omega

theorem lblk_cost (a : BitVec 64) (K : Nat) (hK : K ≠ 0) :
    lblk a K = [(a, 8 * lcap K)] ∧ Q850.Seal.costP (lblk a K) = freePhysRefund (8 * lcap K) ∧
    Q850.Seal.costC (lblk a K) = mapCountCost (8 * lcap K) ∧
    Q850.Seal.costB (lblk a K) = mapByteCost (8 * lcap K) := by
  simp [lblk, hK, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, freePhysRefund]

/-- `list`'s failure exit from `0x1003a40`: `free(x10)` (the array, or `NULL`), `w0 = 0`, the
epilogue, the caller's `hf` with the array's credits given back. -/
theorem lfail (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80) (hoN : NLo (o + 4))
    {Lx : Live} {bb nn tt : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    {a : BitVec 64} {K : Nat}
    (hcb : Q850.Seal.costP (lblk a K) ≤ bb ∧ Q850.Seal.costC (lblk a K) ≤ nn ∧
      Q850.Seal.costB (lblk a K) ≤ tt)
    {U : Bool → State} {R : Bool → RegFile} {ps : Bool → PState} {m : Bool → Memory}
    (hX : XI (drvSec p false)
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a40)) (ps b) (m b)))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ lblk a K) p.O p.Q
      (bb - Q850.Seal.costP (lblk a K)) (nn - Q850.Seal.costC (lblk a K))
      (tt - Q850.Seal.costB (lblk a K)) 0
      (lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a40)) (ps b) (m b)))
    (hk : ∀ b x, LP p Lx ca cn x → (m b).read8 x = (W b).mem.read8 x)
    (hsv : ∀ b, LSv p o (W b) (m b))
    (h10 : ∀ b, (R b).read 10#5 = a) (ha0 : K = 0 → a = 0#64)
    (hf : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) Lx
        p.O p.Q bb nn tt 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 0#64) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a40)) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  -- mov x0, x10
  let R1 : Bool → RegFile := fun b => (R b).write 0#5 a
  have pR1 : Pub R1 := pub_w' (xpub hX) 0#5 a
  refine lstepP htl 0x2a40 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 10#5) .LSL 0) R R1 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a44)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; simp only [lst]; rw [h10 b, pc_add4 _ 0x2a40 rfl]) pR1
    fun hX1 => ?_
  -- bl free
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (0x2a44 + 4))
  let R2 : Bool → RegFile := fun b => (R1 b).write 30#5 r
  have pR2 : Pub R2 := pub_w' pR1 30#5 r
  refine lstepP htl 0x2a44 (.bl 0x78d4#64) R1 R2 (spL p) (spL p) freeAddr ps ps m rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX1
    (fun b => by rw [exec_bl]; simp only [lst]; rw [pc_add4 _ 0x2a44 rfl]; rfl) pR2 fun hX2 => ?_
  have hT : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ lblk a K) p.O p.Q
      (bb - Q850.Seal.costP (lblk a K)) (nn - Q850.Seal.costC (lblk a K))
      (tt - Q850.Seal.costB (lblk a K)) 0 (lst (U b) (R2 b) (spL p) freeAddr (ps b) (m b)) :=
    fun b => lrT hz (hr b)
  have hr0 : ∀ b, (R2 b).read 0#5 = a := fun b => by
    show ((R1 b).write 30#5 r).read 0#5 = a; rw [rwn _ _ (by decide)]; exact rws _ _ _
  have hsecL : ∀ L2 : Live, ∀ x, (drvSec p false).mem x → InLive (p.L ++ L2) x ∨ env.others x :=
    fun L2 x hx => by
      rcases hx with ⟨y, hy, hq⟩ | h
      · exact Or.inl (Q850.Seal.inLive_l (hCx y hy x hq))
      · exact Or.inr (hSc x h).1
  have hstk : ∀ b, StackOk p.stackLo heapStackNeed (lst (U b) (R2 b) (spL p) freeAddr (ps b) (m b)) :=
    fun b => by
      refine ⟨?_, ?_, fun x hx => lr_rw hz (hT b) (scr_below hz hx)⟩
      · show _ ≤ (spL p).toNat
        simp only [heapStackNeed, drvStackNeed] at *; omega
      · show (spL p).toNat ≤ _
        simp only [mainFrameSize] at *; omega
  have hrne : r ≠ freeAddr := by decide
  have hrs : r ∈ returnSites freeAddr := by decide
  -- after the call: `lzero`
  have fin : ∀ (U' : Bool → State), XI (drvSec p false) U' →
      (∀ b, HeapCallPost env (p.L ++ (Lx ++ lblk a K)) p.stackLo (InRange a (8 * lcap K))
        (InRange a (8 * lcap K)) (lst (U b) (R2 b) (spL p) freeAddr (ps b) (m b)) (U' b) ∧
        H env (p.L ++ Lx) p.R bb nn tt (U' b)) →
      (∀ b, EnvKept (lst (U b) (R2 b) (spL p) freeAddr (ps b) (m b)) (U' b)) →
      TReach k (fun b => TokStop (s b)) U' (Q810D.TokGoalX H E C env p s) := by
    intro U' hXU hp hek
    have hab := fun b => (hp b).1.1
    have e1 : U' = fun b => lst (U' b) (U' b).regs (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a48))
        (U' b).pstate (U' b).mem := funext fun b => by
      have h1 : (U' b).sp = spL p := (hab b).2.2.1
      have h2 : (U' b).pc = BitVec.ofNat 64 (0x1001000 + 0x2a48) := by
        rw [(hab b).2.1]; show ((R1 b).write 30#5 r).read 30#5 = _; rw [rws]
      rw [← h1, ← h2]; rfl
    have hXb : ∀ x, InRange a (8 * lcap K) x → InLive (lblk a K) x := fun x hx => by
      by_cases hK : K = 0
      · subst hK; simp [lcap_zero, InRange] at hx; omega
      · exact ⟨(a, 8 * lcap K), by simp [lblk, hK], hx⟩
    rw [e1]
    refine lzero hz hca hoN hW (by rw [← e1]; exact hXU) (fun b => ?_) (fun b x hx => ?_)
      (fun b => ?_) hf
    · rw [← congrFun e1 b]
      exact lr_call hz (hT b) hO' (fun x hx => scr_below hz hx)
        (fun x hx => Q850.Seal.inLive_r (hXb x hx)) (hp b).1 (hp b).2
        (fun e he => (hT b).lx e (List.mem_append_left _ he)) (hek b)
    · exact (lp_keepC hz (hT b) rfl (hXb) (hp b).1 hx).trans (hk b x hx)
    · exact lsv_keepC hz (hT b) rfl (hXb) (hp b).1 (hsv b)
  by_cases hK : K = 0
  · have ha : a = 0#64 := ha0 hK
    subst hK
    have hL : lblk a 0 = [] := by simp [lblk]
    have hc0 : Q850.Seal.costP (lblk a 0) = 0 ∧ Q850.Seal.costC (lblk a 0) = 0 ∧
        Q850.Seal.costB (lblk a 0) = 0 := by simp [hL, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB]
    refine xfree_null hz.hH htl env (p.L ++ (Lx ++ lblk a 0)) p.R (bb - Q850.Seal.costP (lblk a 0))
      (nn - Q850.Seal.costC (lblk a 0)) (tt - Q850.Seal.costB (lblk a 0)) p.stackLo hX2
      (afterClosed_drvSec p) (fun _ => rfl) (fun _ => spL_al hz) r (fun b => rws _ _ _) hrs hrne
      (fun b => (hr0 b).trans ha) (fun b => (hT b).inv) (hsecL _) hstk
      (fun b x hx => (hSc x (scr_below hz hx)).1) (fun x hx => Or.inr (scr_below hz hx)) ?_
    intro U' hXU hp hek
    refine fin U' hXU (fun b => ⟨?_, ?_⟩) (fun b => (hek b).1)
    · refine gr_post_mono (hp b).1 fun x hx => hx.elim
    · have := (hp b).2
      rw [hL, List.append_nil] at this
      simpa [Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB] using this
  · obtain ⟨hL, hcP, hcC, hcB⟩ := lblk_cost a K hK
    refine xfree hz.hH htl env (p.L ++ (Lx ++ lblk a K)) p.R (bb - Q850.Seal.costP (lblk a K))
      (nn - Q850.Seal.costC (lblk a K)) (tt - Q850.Seal.costB (lblk a K)) (p.L ++ Lx).length p.stackLo
      (a, 8 * lcap K) hX2 (afterClosed_drvSec p) (fun _ => rfl) (fun _ => spL_al hz) r
      (fun b => rws _ _ _) hrs hrne (by rw [hL, ← List.append_assoc]; simp [blockAt]) hr0
      (fun x hx hs' => ?_) (fun b => (hT b).inv) (hsecL _) hstk
      (fun b x hx => (hSc x (scr_below hz hx)).1) (fun x hx => Or.inr (scr_below hz hx)) ?_
    · have hb := (hr false).lx (a, 8 * lcap K) (by rw [hL]; simp) x hx
      rcases hs' with ⟨y, hy, hq⟩ | h
      · exact hb.1 (hCx y hy x hq)
      · exact hb.2.1 (hSc x h).1
    intro U' hXU hp hek
    refine fin U' hXU (fun b => ⟨(hp b).1, ?_⟩) (fun b => (hek b).1)
    have h2 := (hp b).2
    rw [hL, ← List.append_assoc, show p.L ++ Lx ++ [(a, 8 * lcap K)] = p.L ++ Lx ++ [(a, 8 * lcap K)] ++ []
      from (List.append_nil _).symm, eraseIdx_mid, List.append_nil] at h2
    refine hz.hH.mono env _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
    all_goals rw [hL] at hcb; simp [Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, freePhysRefund] at hcb ⊢
    all_goals omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLN
/-!
# q850 Task B: one number of `list`'s loop (`0x1003964`-`0x10039b0`)

* `lcred_cost`: the credits `LCred … M` cover the array block of any `K ≤ M` entries.
* `dig_any`: `digits` from a digit does not depend on the `any` flag.
* `lnum`: from the loop head `LH` (`0x1003964`): `ldrb w8, [x20], #1`, the first-digit test, the digit
  loop `ldig`, the delimiter tests; every failure through `lfail` to the caller's `hf`; success at
  `0x10039b4` with `x28 = v`, `x20 = tok + j + 1`, the byte at `j` a delimiter.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem lcred_cost {M bb nn tt K : Nat} (h : LCred p M bb nn tt) (hK : K ≤ M) (a : BitVec 64) :
    Q850.Seal.costP (lblk a K) ≤ bb ∧ Q850.Seal.costC (lblk a K) ≤ nn ∧
      Q850.Seal.costB (lblk a K) ≤ tt := by
  by_cases h0 : K = 0
  · subst h0; simp [lblk, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB]
  have hK0 : 0 < K := Nat.pos_of_ne_zero h0
  have hmem : lcap K ∈ capsUpTo M := (caps_prefix hK).subset (lcap_mem hK0)
  obtain ⟨h1, h2, h3, -⟩ := h
  simp only [lblk, h0, if_false, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [gr_phys] at h1
    exact Nat.le_trans (mem_le_sum (List.mem_map_of_mem (f := fun c => mallocPhysCost (8 * c)) hmem)) h1
  · have hc := gr_count M
    have hne : capsUpTo M ≠ [] := List.ne_nil_of_mem hmem
    have hl : 1 ≤ (capsUpTo M).length := List.length_pos_iff.2 hne
    rw [if_neg hne] at hc
    simp only [mapCountCost]; omega
  · rw [gr_bytes] at h3
    exact Nat.le_trans (mem_le_sum (List.mem_map_of_mem (f := fun c => mapByteCost (8 * c)) hmem)) h3

theorem dig_any {i : Nat} (hi : i < (tokStr p).length) (hd : isDig (tb p i)) :
    digits maxLen 0 false ((tokStr p).drop i) = digits maxLen 0 true ((tokStr p).drop i) := by
  rw [tok_drop_cons hi]
  simp only [digits, digit?_of hd]

/-- One number of `list`'s loop, from the loop head. -/
theorem lnum (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80) (hoN : NLo (o + 4))
    {Lx : Live} {bb nn tt jc : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    {U : Bool → State} {xs : List Nat} {a : BitVec 64} {i F : Nat} {R : Bool → RegFile} {ps : Bool → PState}
    {m : Bool → Memory}
    (hL : LH H E C env p s Y vs o ca cn Lx bb nn tt jc W U xs a i F R ps m)
    (hf : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) Lx
        p.O p.Q bb nn tt 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 0#64) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s))
    (hc : ∀ (v j' : Nat) (R' : Bool → RegFile) (ps' : Bool → PState),
      digits maxLen 0 false ((tokStr p).drop i) = some (v, true, (tokStr p).drop j') →
      i < j' → j' ≤ (tokStr p).length → Dl (tb p j') → v ≤ maxLen →
      XI (drvSec p false)
        (fun b => lst (U b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29b4)) (ps' b) (m b)) →
      (∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 20#5 → r ≠ 28#5 → (R' b).read r = (R b).read r) →
      (∀ b, (R' b).read 28#5 = BitVec.ofNat 64 v) →
      (∀ b, (R' b).read 20#5 = tokAddr p + BitVec.ofNat 64 (j' + 1)) →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (U b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29b4)) (ps' b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2964)) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hcb := lcred_cost hL.cred (K := xs.length) (by rw [hL.st]; omega) a
  have hmem : ∀ b j', j' ≤ (tokStr p).length →
      (m b).read8 (tokAddr p + BitVec.ofNat 64 j') = tb p j' ∧
      (m b).canRead (tokAddr p + BitVec.ofNat 64 j') 1 = true := fun b j' hj => tok_memLs hz (hL.lr b) j' hj
  -- the failure exit, from any register file keeping `x10`
  have fail : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), (∀ b, (Rf b).read 10#5 = a) →
      XI (drvSec p false)
        (fun b => lst (U b) (Rf b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a40)) (psf b) (m b)) →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (U b) (Rf b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a40)) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf h10 hXf =>
    lfail hz hca hoN hW hcb hXf (fun b => lrT hz (hL.lr b)) hL.hk hL.sv h10
      (fun h => hL.a0 (List.length_eq_zero_iff.1 h)) hf
  -- ldrb w8, [x20], #1
  let c := tb p i
  refine lldbP htl 0x2964 8#5 20#5 1#64 (tokAddr p + BitVec.ofNat 64 i) c R (spL p) ps m rfl (by decide)
    (by decide) (nlo_ok (by decide) (by decide)) rfl rfl hL.xi hL.x20 (fun b => (hmem b i hL.ile).1)
    (fun b => (hmem b i hL.ile).2) fun hX1 => ?_
  let R1 : Bool → RegFile := fun b =>
    ((R b).write 20#5 (tokAddr p + BitVec.ofNat 64 i + 1#64)).write 8#5 (zb8 c)
  have pR1 : Pub R1 := xpub hX1
  -- sub w9, w8, #0x3a
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (subwI (zb8 c) 0x3a#12)
  have pR2 : Pub R2 := pub_w' pR1 9#5 _
  refine lstepP htl 0x2968 (.addSubImm .W32 .SUB (.gpr 9#5) (.gpr 8#5) 0x03a#12 false) R1 R2 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x296c)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX1
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x2968 rfl, show (R1 b).read 8#5 = zb8 c from rws _ _ _]) pR2 fun hX2 => ?_
  -- cmn w9, #0xa
  let psA : Bool → PState := fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12
  refine lstepP htl 0x296c (.addSubImm .W32 .ADDS .xzr (.gpr 9#5) 0x00a#12 false) R2 R2 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2970)) ps psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX2
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x296c rfl, show (R2 b).read 9#5 = subwI (zb8 c) 0x3a#12 from rws _ _ _]) pR2
    fun hX3 => ?_
  have e10 : ∀ b, (R2 b).read 10#5 = a := fun b => by
    show (R2 b).read 10#5 = a
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hL.x10 b
  -- b.lo 0x1003a40
  by_cases hnd : ¬ isDig c
  · have hT : ConditionHolds .CC (psA false) = true := by
      show ConditionHolds .CC (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = true
      rw [Q850.Seal.b_ccA]; exact decide_eq_true hnd
    exact lstepP htl 0x2970 (.bCond .CC 0xd0#64) R2 R2 (spL p) (spL p)
      (BitVec.ofNat 64 (0x1001000 + 0x2a40)) psA psA m rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
      (fun b => by rw [exec_bcond]; simp only [lst, show psA b = psA false from rfl, hT, if_true]; rfl)
      pR2 (fail R2 psA e10)
  have hdig : isDig c := Decidable.of_not_not hnd
  have hT : ConditionHolds .CC (psA false) = false := by
    show ConditionHolds .CC (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = false
    rw [Q850.Seal.b_ccA]; exact decide_eq_false hnd
  refine lstepP htl 0x2970 (.bCond .CC 0xd0#64) R2 R2 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2974)) psA psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
    (fun b => by
      rw [exec_bcond]; simp only [lst, show psA b = psA false from rfl, hT, Bool.false_eq_true, if_false]
      rfl)
    pR2 fun hX4 => ?_
  -- mov x28, xzr
  let R3 : Bool → RegFile := fun b => (R2 b).write 28#5 0#64
  have pR3 : Pub R3 := pub_w' pR2 28#5 _
  refine lstepP htl 0x2974 (.logicalShift .W64 .ORR (.gpr 28#5) .xzr .xzr .LSL 0) R2 R3 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2978)) psA psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2974 rfl]) pR3 fun hX5 => ?_
  have fr3 : ∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 20#5 → r ≠ 28#5 → (R3 b).read r = (R b).read r :=
    fun b r n8 n9 n20 n28 => by
      show (R3 b).read r = _
      rw [rwn _ _ n28, rwn _ _ n9, rwn _ _ n8, rwn _ _ n20]
  have hlt : i < (tokStr p).length := tb_lt_of_nz hL.ile (isDig_nz hdig)
  refine ldig htl (spL p) m hmem ((tokStr p).length - i) i 0 R3 psA (Nat.le_refl _) hdig hlt
    (by rw [maxLen_eq]; omega) (fun b => rws _ _ _)
    (fun b => by
      show (R3 b).read 20#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws, addr_succ])
    (fun b => by show (R3 b).read 8#5 = _; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => (fr3 b 23#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x23 b))
    (fun b => (fr3 b 24#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x24 b))
    (fun b => (fr3 b 25#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x25 b))
    pR3 hX5 (fun Rf psf hfr hXf => fail Rf psf (fun b => by
      rw [hfr b 10#5 (by decide) (by decide) (by decide) (by decide)]; exact e10 b ▸ rfl)
      (by exact hXf)) ?_
  intro v j' hdj hij hjl hnd' hv Rn psn h28 h20 h8 hfr pRn hX6
  let d := tb p j'
  have frn : ∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 20#5 → r ≠ 28#5 → (Rn b).read r = (R b).read r :=
    fun b r n8 n9 n20 n28 => (hfr b r n8 n9 n20 n28).trans (fr3 b r n8 n9 n20 n28)
  have en10 : ∀ b, (Rn b).read 10#5 = a := fun b =>
    (frn b 10#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x10 b)
  -- cmp w8, #':'
  let psB : Bool → PState := fun _ => flagsWI .SUBS (zb8 d) 0x3a#12
  refine lstepP htl 0x29a0 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x03a#12 false) Rn Rn (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29a4)) psn psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX6
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x29a0 rfl, h8 b]) pRn
    fun hX7 => ?_
  -- b.hi 0x1003a40
  by_cases h58 : 58 < d.toNat
  · have hT : ConditionHolds .HI (psB false) = true := by
      show ConditionHolds .HI (flagsWI .SUBS (zb8 d) 0x3a#12) = true
      rw [b_hi3a]; exact decide_eq_true h58
    exact lstepP htl 0x29a4 (.bCond .HI 0x9c#64) Rn Rn (spL p) (spL p)
      (BitVec.ofNat 64 (0x1001000 + 0x2a40)) psB psB m rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX7
      (fun b => by rw [exec_bcond]; simp only [lst, show psB b = psB false from rfl, hT, if_true]; rfl)
      pRn (fail Rn psB en10)
  have hT : ConditionHolds .HI (psB false) = false := by
    show ConditionHolds .HI (flagsWI .SUBS (zb8 d) 0x3a#12) = false
    rw [b_hi3a]; exact decide_eq_false h58
  refine lstepP htl 0x29a4 (.bCond .HI 0x9c#64) Rn Rn (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29a8)) psB psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX7
    (fun b => by
      rw [exec_bcond]; simp only [lst, show psB b = psB false from rfl, hT, Bool.false_eq_true, if_false]
      rfl)
    pRn fun hX8 => ?_
  -- lsl x8, x12, x8
  let sh : BitVec 64 := shift64 1#64 .LSL (zb8 d).toNat
  let R4 : Bool → RegFile := fun b => (Rn b).write 8#5 sh
  have pR4 : Pub R4 := pub_w' pRn 8#5 _
  have e12 : ∀ b, (Rn b).read 12#5 = 1#64 := fun b =>
    (frn b 12#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x12 b)
  refine lstepP htl 0x29a8 (.dataProc2 .W64 .LSLV (.gpr 8#5) (.gpr 12#5) (.gpr 8#5)) Rn R4 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29ac)) psB psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX8
    (fun b => by
      rw [exec_lslv _ _ _ _ rfl rfl rfl]; simp only [lst]; rw [pc_add4 _ 0x29a8 rfl, e12 b, h8 b]) pR4
    fun hX9 => ?_
  -- tst x8, x13
  let am : BitVec 64 := sh &&& 0x0400100000000001#64
  let psC : Bool → PState := fun _ => { n := am.msb, z := am == 0#64, c := false, v := false }
  have e13 : ∀ b, (R4 b).read 13#5 = 0x0400100000000001#64 := fun b => by
    show (R4 b).read 13#5 = _
    rw [rwn _ _ (by decide)]
    exact (frn b 13#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x13 b)
  refine lstepP htl 0x29ac (.logicalShift .W64 .ANDS .xzr (.gpr 8#5) (.gpr 13#5) .LSL 0) R4 R4 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29b0)) psB psC m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX9
    (fun b => by
      rw [exec_tstr _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29ac rfl, e13 b, show (R4 b).read 8#5 = sh from rws _ _ _]) pR4 fun hX10 => ?_
  have en10' : ∀ b, (R4 b).read 10#5 = a := fun b => by
    show (R4 b).read 10#5 = a; rw [rwn _ _ (by decide)]; exact en10 b
  -- b.eq 0x1003a40
  have hzc : ConditionHolds .EQ (psC false) = decide (¬ Dl d) := by
    rw [cond_eq_z]; exact b_delim d (by omega)
  by_cases hdl : ¬ Dl d
  · have hT : ConditionHolds .EQ (psC false) = true := by rw [hzc]; exact decide_eq_true hdl
    exact lstepP htl 0x29b0 (.bCond .EQ 0x90#64) R4 R4 (spL p) (spL p)
      (BitVec.ofNat 64 (0x1001000 + 0x2a40)) psC psC m rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX10
      (fun b => by rw [exec_bcond]; simp only [lst, show psC b = psC false from rfl, hT, if_true]; rfl)
      pR4 (fail R4 psC en10')
  have hT2 : ConditionHolds .EQ (psC false) = false := by rw [hzc]; exact decide_eq_false hdl
  refine lstepP htl 0x29b0 (.bCond .EQ 0x90#64) R4 R4 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29b4)) psC psC m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX10
    (fun b => by
      rw [exec_bcond]; simp only [lst, show psC b = psC false from rfl, hT2, Bool.false_eq_true, if_false]
      rfl)
    pR4 fun hX11 => ?_
  refine hc v j' R4 psC ((dig_any hlt hdig).trans hdj) hij hjl (Decidable.of_not_not hdl) hv hX11
    (fun b r n8 n9 n20 n28 => by
      show (R4 b).read r = _; rw [rwn _ _ n8]; exact frn b r n8 n9 n20 n28)
    (fun b => by show (R4 b).read 28#5 = _; rw [rwn _ _ (by decide)]; exact h28 b)
    (fun b => by show (R4 b).read 20#5 = _; rw [rwn _ _ (by decide)]; exact h20 b)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLO
/-!
# q850 Task B: helpers for `list`'s array growth; the state `LS` at `0x1003a10`

* `exec_lsl3`, `rd64_eq`, `larr_move` (an array moved byte for byte), `lcap_bnd` (`lcap n < 2^48` from a
  live block), `lsv_congr'` (`LSv` needs only `[spL + 0x10, spL + 0x70)`).
* `LS`: the state at `0x1003a10` (`str x28, [x10, x22, lsl #3]`): the array `a` with room for
  `xs.length + 1` entries, `x28 = v` (the number), `x20 = tok + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem exec_lsl3 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 3), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem rd64_eq {m m' : Memory} {x x' : BitVec 64}
    (h : ∀ k, k < 8 → m'.read8 (x' + BitVec.ofNat 64 k) = m.read8 (x + BitVec.ofNat 64 k)) :
    m'.read64 x' = m.read64 x := by
  unfold Mem.read64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    h 6 (by omega), h 7 (by omega)]

theorem larr_move {m m' : Memory} {a u : BitVec 64} {xs : List Nat}
    (h : ∀ j, j < 8 * xs.length → m'.read8 (u + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j))
    (hA : LArr m a xs) : LArr m' u xs := by
  intro i hi
  rw [← hA i hi]
  refine rd64_eq fun k hk => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

/-- `LSv` needs only the bytes `[spL + 0x10, spL + 0x70)`. -/
theorem lsv_congr' {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
    {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
    (hz : VEnv k H E C env p s Y kind vs j) {o : Nat} {W : State} {m m' : Memory}
    (h : LSv p o W m)
    (hk : ∀ a, (spL p).toNat + 0x10 ≤ a.toNat → a.toNat < (spL p).toNat + 0x70 → m'.read8 a = m.read8 a) :
    LSv p o W m' := by
  have r : ∀ c, 0x10 ≤ c → c + 8 ≤ 0x70 →
      m'.read64 (spL p + BitVec.ofNat 64 c) = m.read64 (spL p + BitVec.ofNat 64 c) :=
    fun c hc0 hc => Q786.read64_congr
      (P := fun a => (spL p).toNat + 0x10 ≤ a.toNat ∧ a.toNat < (spL p).toNat + 0x70)
      (fun a ha => hk a ha.1 ha.2) _ fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, spL_toNat_add hz _ (by omega)]; omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r 0x10 (by omega) (by omega)]; exact a1
  · rw [q_add8, r _ (by omega) (by omega), ← q_add8]; exact a2
  · rw [r 0x20 (by omega) (by omega)]; exact a3
  · rw [q_add8, r _ (by omega) (by omega), ← q_add8]; exact a4
  · rw [r 0x30 (by omega) (by omega)]; exact a5
  · rw [q_add8, r _ (by omega) (by omega), ← q_add8]; exact a6
  · rw [r 0x40 (by omega) (by omega)]; exact a7
  · rw [q_add8, r _ (by omega) (by omega), ← q_add8]; exact a8
  · rw [r 0x50 (by omega) (by omega)]; exact a9
  · rw [q_add8, r _ (by omega) (by omega), ← q_add8]; exact a10
  · rw [r 0x60 (by omega) (by omega)]; exact a11
  · rw [q_add8, r _ (by omega) (by omega), ← q_add8]; exact a12

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The array's capacity is below `2^48` (the block is live). -/
theorem lcap_bnd (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {a : BitVec 64} {n : Nat}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ lblk a n) O' Q' bb nn tt c w) :
    n ≤ lcap n ∧ a.toNat + 8 * lcap n ≤ 2 ^ 48 ∨ n = 0 := by
  by_cases h0 : n = 0
  · exact Or.inr h0
  refine Or.inl ⟨lcap_le (Nat.pos_of_ne_zero h0), ?_⟩
  have := ((hz.hH.live env _ _ _ _ _ w hr.inv).2 (a, 8 * lcap n) (by simp [lblk, h0])).1
  exact this

/-- The array block's bytes, from `LR`: read-write, not `others`, not in the image. -/
theorem lblk_rw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {a : BitVec 64} {n : Nat}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ lblk a n) O' Q' bb nn tt c w) (hn : n ≠ 0)
    {x : BitVec 64} (hx : InRange a (8 * lcap n) x) :
    IsRw w.mem x ∧ ¬ env.others x ∧ ¬ InImage x ∧ ¬ InLive p.L x ∧ ∀ e ∈ Lx, ¬ InRange e.1 e.2 x := by
  have hm : (a, 8 * lcap n) ∈ p.L ++ (Lx ++ lblk a n) := by simp [lblk, hn]
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have h1 := (hl.2 _ hm).2 x hx
  have h2 := hr.lx (a, 8 * lcap n) (by simp [lblk, hn]) x hx
  refine ⟨h1.1, h1.2.1, h1.2.2, h2.1, fun e he hex => ?_⟩
  have hp := hl.1
  rw [List.pairwise_append, List.pairwise_append] at hp
  exact hp.2.1.2.2 e he (a, 8 * lcap n) (by simp [lblk, hn]) x hex hx

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLO2
/-!
# q850 Task B: after `list`'s `realloc` (`0x10039e8`-`0x1003a0c`), to `LS`

`lgrow_post`: from the return of `realloc` (the new array `u ≠ 0`, `LR` at `Lx ++ lblk u (n + 1)`,
the protected bytes and the saved words kept, the entries copied): `cbz x0` (not taken), the
registers put back (`x10 = u`, `x0`-`x2` from `x27`, `x26`, `x19`, the constants `x12`-`x14`), to `LS`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem lgrow_post (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    {Lx : Live} {bb nn tt : Nat} {W : Bool → State} {xs : List Nat} {u : BitVec 64} {c v : Nat}
    {T U' : Bool → State}
    (h30 : ∀ b, (T b).regs.read 30#5 = BitVec.ofNat 64 (0x1001000 + 0x29e8))
    (h19 : ∀ b, (T b).regs.read 19#5 = (W b).regs.read 2#5)
    (h26 : ∀ b, (T b).regs.read 26#5 = (W b).regs.read 1#5)
    (h27 : ∀ b, (T b).regs.read 27#5 = (W b).regs.read 0#5)
    (h20 : ∀ b, (T b).regs.read 20#5 = tokAddr p + BitVec.ofNat 64 c)
    (h21 : ∀ b, (T b).regs.read 21#5 = BitVec.ofNat 64 (lcap (xs.length + 1)))
    (h22 : ∀ b, (T b).regs.read 22#5 = BitVec.ofNat 64 xs.length)
    (h23 : ∀ b, (T b).regs.read 23#5 = 0x10000000000#64)
    (h24 : ∀ b, (T b).regs.read 24#5 = 0x199999999999999a#64)
    (h25 : ∀ b, (T b).regs.read 25#5 = 10#64)
    (h28 : ∀ b, (T b).regs.read 28#5 = BitVec.ofNat 64 v)
    (hXU : XI (drvSec p false) U') (hu0 : ∀ b, (U' b).regs.read 0#5 = u) (hu : u ≠ 0#64)
    (hab : ∀ b, AbiReturn (T b) (U' b)) (hsp : ∀ b, (T b).sp = spL p)
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ lblk u (xs.length + 1)) p.O p.Q
      (bb - Q850.Seal.costP (lblk u (xs.length + 1))) (nn - Q850.Seal.costC (lblk u (xs.length + 1)))
      (tt - Q850.Seal.costB (lblk u (xs.length + 1))) 0 (U' b))
    (hk : ∀ b x, LP p Lx ca cn x → (U' b).mem.read8 x = (W b).mem.read8 x)
    (hsv : ∀ b, LSv p o (W b) (U' b).mem)
    (harr : ∀ b, LArr (U' b).mem u xs)
    (h : ∀ (a' : BitVec 64) (U'' : Bool → State) (R'' : Bool → RegFile) (ps'' : Bool → PState)
      (m'' : Bool → Memory),
      LS H E C env p s Y vs o ca cn Lx bb nn tt W U'' xs a' c v R'' ps'' m'' →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (U'' b) (R'' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a10)) (ps'' b) (m'' b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) U' (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have kp : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U' b).regs.read i = (T b).regs.read i :=
    fun b i h1 h2 => (hab b).2.2.2.1 i h1 h2
  have e1 : U' = fun b => lst (U' b) (U' b).regs (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29e8))
      (U' b).pstate (U' b).mem := funext fun b => by
    have h1 : (U' b).sp = spL p := (hab b).2.2.1.trans (hsp b)
    have h2 : (U' b).pc = BitVec.ofNat 64 (0x1001000 + 0x29e8) := (hab b).2.1.trans (h30 b)
    rw [← h1, ← h2]; rfl
  have hr' : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ lblk u (xs.length + 1)) p.O p.Q
      (bb - Q850.Seal.costP (lblk u (xs.length + 1))) (nn - Q850.Seal.costC (lblk u (xs.length + 1)))
      (tt - Q850.Seal.costB (lblk u (xs.length + 1))) 0
      (lst (U' b) (U' b).regs (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29e8)) (U' b).pstate (U' b).mem) :=
    fun b => by rw [← congrFun e1 b]; exact hr b
  rw [e1] at hXU ⊢
  let Ra : Bool → RegFile := fun b => (U' b).regs
  let ps : Bool → PState := fun b => (U' b).pstate
  let m : Bool → Memory := fun b => (U' b).mem
  have pRa : Pub Ra := fun i hi => xpub hXU i hi
  -- cbz x0 (not taken)
  refine lstepP htl 0x29e8 (.cbz .W64 false (.gpr 0#5) 0x84#64) Ra Ra (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29ec)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hXU
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      simp only [lst, show (Ra b).read 0#5 = u from hu0 b, hu, if_false]
      rw [pc_add4 _ 0x29e8 rfl]) pRa fun hX1 => ?_
  -- mov x13, #1
  let Q1 : Bool → RegFile := fun b => (Ra b).write 13#5 1#64
  refine lstepP htl 0x29ec (.moveWide .W64 .MOVZ (.gpr 13#5) 0x0001#16 0) Ra Q1 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29f0)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX1
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x29ec rfl]; rfl)
    (pub_w' pRa _ _) fun hX2 => ?_
  -- mov x10, x0
  let Q2 : Bool → RegFile := fun b => (Q1 b).write 10#5 u
  refine lstepP htl 0x29f0 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 0#5) .LSL 0) Q1 Q2 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29f4)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX2
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29f0 rfl, show (Q1 b).read 0#5 = u by rw [rwn _ _ (by decide)]; exact hu0 b])
    (pub_w' (xpub hX2) _ _) fun hX3 => ?_
  -- mov x2, x19
  let Q3 : Bool → RegFile := fun b => (Q2 b).write 2#5 ((W b).regs.read 2#5)
  refine lstepP htl 0x29f4 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 19#5) .LSL 0) Q2 Q3 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29f8)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29f4 rfl, show (Q2 b).read 19#5 = (W b).regs.read 2#5 by
        rw [rwn _ _ (by decide), rwn _ _ (by decide)]
        exact (kp b 19#5 (by decide) (by decide)).trans (h19 b)])
    (pub_w (xpub hX3) _ _ (Or.inl (by decide))) fun hX4 => ?_
  -- movk x13, #0x1000, lsl #32
  let Q4 : Bool → RegFile := fun b => (Q3 b).write 13#5 0x0000100000000001#64
  refine lstepP htl 0x29f8 (.moveWide .W64 .MOVK (.gpr 13#5) 0x1000#16 32) Q3 Q4 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29fc)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x29f8 rfl, show (Q3 b).read 13#5 = 1#64 from by
        show (Q3 b).read 13#5 = _; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _]
      rfl)
    (pub_w' (xpub hX4) _ _) fun hX5 => ?_
  -- mov x0, x27
  let Q5 : Bool → RegFile := fun b => (Q4 b).write 0#5 ((W b).regs.read 0#5)
  refine lstepP htl 0x29fc (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0) Q4 Q5 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a00)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX5
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29fc rfl, show (Q4 b).read 27#5 = (W b).regs.read 0#5 by
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact (kp b 27#5 (by decide) (by decide)).trans (h27 b)])
    (pub_w (xpub hX5) _ _ (Or.inl (by decide))) fun hX6 => ?_
  -- mov x1, x26
  let Q6 : Bool → RegFile := fun b => (Q5 b).write 1#5 ((W b).regs.read 1#5)
  refine lstepP htl 0x2a00 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 26#5) .LSL 0) Q5 Q6 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a04)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX6
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x2a00 rfl, show (Q5 b).read 26#5 = (W b).regs.read 1#5 by
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
          rwn _ _ (by decide)]
        exact (kp b 26#5 (by decide) (by decide)).trans (h26 b)])
    (pub_w (xpub hX6) _ _ (Or.inl (by decide))) fun hX7 => ?_
  -- mov w12, #1
  let Q7 : Bool → RegFile := fun b => (Q6 b).write 12#5 1#64
  refine lstepP htl 0x2a04 (.moveWide .W32 .MOVZ (.gpr 12#5) 0x0001#16 0) Q6 Q7 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a08)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX7
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2a04 rfl]; rfl)
    (pub_w' (xpub hX7) _ _) fun hX8 => ?_
  -- movk x13, #0x400, lsl #48
  let Q8 : Bool → RegFile := fun b => (Q7 b).write 13#5 0x0400100000000001#64
  refine lstepP htl 0x2a08 (.moveWide .W64 .MOVK (.gpr 13#5) 0x0400#16 48) Q7 Q8 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a0c)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX8
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x2a08 rfl, show (Q7 b).read 13#5 = 0x0000100000000001#64 from by
        show (Q7 b).read 13#5 = _
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _]
      rfl)
    (pub_w' (xpub hX8) _ _) fun hX9 => ?_
  -- mov w14, #4
  let Q9 : Bool → RegFile := fun b => (Q8 b).write 14#5 4#64
  refine lstepP htl 0x2a0c (.moveWide .W32 .MOVZ (.gpr 14#5) 0x0004#16 0) Q8 Q9 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a10)) ps ps m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX9
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2a0c rfl]; rfl)
    (pub_w' (xpub hX9) _ _) fun hX10 => ?_
  -- the callee-saved registers
  have cs : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → (Q9 b).read r = (T b).regs.read r :=
    fun b r h1 h2 => by
      have n : ∀ d : BitVec 5, d.toNat ≤ 18 → r ≠ d := fun d hd e => by subst e; omega
      show (Q9 b).read r = _
      simp only [Q9, Q8, Q7, Q6, Q5, Q4, Q3, Q2, Q1]
      rw [rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide)),
        rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide)),
        rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide))]
      exact kp b r h1 h2
  refine h u U' Q9 ps m ⟨hX10, fun b => lrT hz (hr' b), hk, hsv, harr, fun b r hr2 => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => (cs b 20#5 (by decide) (by decide)).trans (h20 b),
    fun b => (cs b 21#5 (by decide) (by decide)).trans (h21 b),
    fun b => (cs b 22#5 (by decide) (by decide)).trans (h22 b),
    fun b => (cs b 23#5 (by decide) (by decide)).trans (h23 b),
    fun b => (cs b 24#5 (by decide) (by decide)).trans (h24 b),
    fun b => (cs b 25#5 (by decide) (by decide)).trans (h25 b),
    fun b => (cs b 28#5 (by decide) (by decide)).trans (h28 b)⟩
  · have hr3 : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 := by
      have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
    rcases hr3 with rfl | rfl | rfl <;> simp [Q9, Q8, Q7, Q6, Q5, Q4, Q3, rd_write]
  · show (Q9 b).read 10#5 = u; simp [Q9, Q8, Q7, Q6, Q5, Q4, Q3, Q2, rd_write]
  · show (Q9 b).read 12#5 = _; simp [Q9, Q8, Q7, rd_write]
  · show (Q9 b).read 13#5 = _; simp [Q9, Q8, rd_write]
  · show (Q9 b).read 14#5 = _; simp [Q9, rd_write]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLO3
/-!
# q850 Task B: `list`'s array growth (`0x10039b4`-`0x1003a0c`), to `LS`

`lgrow`: after a number (`lnum`), `cmp x22, x21; b.ne`: no growth when the array has room (the block
`lblk a (n + 1) = lblk a n`); otherwise the new capacity (`4` or `2n`), the saves, `str x10, [sp, #8]`,
`realloc(a, 8 * cap)` (`Q804.New.gr_xrealloc`, or `gr_xrealloc_null` for the first entry) within the
credits `LCred` (`lcred_grow`), the entries copied, and `lgrow_post`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem lgrow (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    {Lx : Live} {bb nn tt jc : Nat} {W U : Bool → State}
    (hw02 : ∀ r : BitVec 5, r.toNat ≤ 2 → (W false).regs.read r = (W true).regs.read r)
    {xs : List Nat} {a : BitVec 64} {i F : Nat} {R : Bool → RegFile} {ps : Bool → PState}
    {m : Bool → Memory}
    (hL : LH H E C env p s Y vs o ca cn Lx bb nn tt jc W U xs a i F R ps m)
    (hroom : xs.length < lstore ((tokStr p).drop jc))
    {R' : Bool → RegFile} {ps' : Bool → PState} {v c : Nat}
    (hX : XI (drvSec p false)
      (fun b => lst (U b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29b4)) (ps' b) (m b)))
    (hfr : ∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 20#5 → r ≠ 28#5 → (R' b).read r = (R b).read r)
    (h28 : ∀ b, (R' b).read 28#5 = BitVec.ofNat 64 v)
    (h20 : ∀ b, (R' b).read 20#5 = tokAddr p + BitVec.ofNat 64 c)
    (h : ∀ (a' : BitVec 64) (U' : Bool → State) (R'' : Bool → RegFile) (ps'' : Bool → PState)
      (m'' : Bool → Memory),
      LS H E C env p s Y vs o ca cn Lx bb nn tt W U' xs a' c v R'' ps'' m'' →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (U' b) (R'' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a10)) (ps'' b) (m'' b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (U b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29b4)) (ps' b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have fr : ∀ b (r : BitVec 5), 8 < r.toNat → r ≠ 9#5 → r ≠ 20#5 → r ≠ 28#5 → (R' b).read r = (R b).read r :=
    fun b r h8 n9 n20 n28 => hfr b r (fun e => by subst e; simp at h8) n9 n20 n28
  have e0 : ∀ b (r : BitVec 5), r.toNat ≤ 2 → (R' b).read r = (W b).regs.read r := fun b r hr =>
    (hfr b r (fun e => by subst e; simp at hr) (fun e => by subst e; simp at hr)
      (fun e => by subst e; simp at hr) (fun e => by subst e; simp at hr)).trans (hL.r02 b r hr)
  have e10 : ∀ b, (R' b).read 10#5 = a := fun b =>
    (fr b 10#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x10 b)
  have e21 : ∀ b, (R' b).read 21#5 = BitVec.ofNat 64 (lcap xs.length) := fun b =>
    (fr b 21#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x21 b)
  have e22 : ∀ b, (R' b).read 22#5 = BitVec.ofNat 64 xs.length := fun b =>
    (fr b 22#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x22 b)
  have hbnd : xs.length < 2 ^ 48 ∧ lcap xs.length < 2 ^ 48 := by
    rcases lcap_bnd hz (hL.lr false) with ⟨h1, h2⟩ | h0
    · omega
    · rw [h0, lcap_zero]; omega
  -- cmp x22, x21
  let psA : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 (lcap xs.length))
  refine lstepP htl 0x29b4 (.addSubShift .W64 .SUBS .xzr (.gpr 22#5) (.gpr 21#5) .LSL 0) R' R' (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29b8)) ps' psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX
    (fun b => by rw [exec_cmpx _ _ _ rfl rfl]; simp only [lst]; rw [pc_add4 _ 0x29b4 rfl, e22 b, e21 b])
    (xpub hX) fun hX1 => ?_
  have hne : ConditionHolds .NE (psA false) = decide (xs.length ≠ lcap xs.length) := by
    show ConditionHolds .NE (cmp64 _ _) = _
    rw [cond_ne]
    refine decide_eq_decide.mpr ⟨fun h1 h2 => h1 (congrArg (BitVec.ofNat 64) h2), fun h1 h2 => h1 ?_⟩
    have := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  by_cases hg : xs.length ≠ lcap xs.length
  · -- room: on to 0x1003a10
    have hn0 : xs.length ≠ 0 := fun h0 => hg (by rw [h0, lcap_zero])
    have hl1 : lcap (xs.length + 1) = lcap xs.length := by
      rw [lcap_succ (Nat.pos_of_ne_zero hn0), if_neg (Ne.symm hg)]
    have hlb : lblk a (xs.length + 1) = lblk a xs.length := by simp [lblk, hn0, hl1]
    have hT : ConditionHolds .NE (psA false) = true := by rw [hne]; exact decide_eq_true hg
    refine lstepP htl 0x29b8 (.bCond .NE 0x58#64) R' R' (spL p) (spL p)
      (BitVec.ofNat 64 (0x1001000 + 0x2a10)) psA psA m rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX1
      (fun b => by rw [exec_bcond]; simp only [lst, show psA b = psA false from rfl, hT, if_true]; rfl)
      (xpub hX1) fun hX2 => ?_
    refine h a U R' psA m ⟨hX2, fun b => by rw [hlb]; exact lrT hz (hL.lr b), hL.hk, hL.sv, hL.arr,
      e0, e10, fun b => (fr b 12#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x12 b),
      fun b => (fr b 13#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x13 b),
      fun b => (fr b 14#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x14 b), h20,
      fun b => by rw [hl1]; exact e21 b, e22,
      fun b => (fr b 23#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x23 b),
      fun b => (fr b 24#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x24 b),
      fun b => (fr b 25#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x25 b), h28⟩
  have hg' : xs.length = lcap xs.length := Decidable.of_not_not hg
  have hT : ConditionHolds .NE (psA false) = false := by rw [hne]; exact decide_eq_false hg
  refine lstepP htl 0x29b8 (.bCond .NE 0x58#64) R' R' (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29bc)) psA psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX1
    (fun b => by
      rw [exec_bcond]; simp only [lst, show psA b = psA false from rfl, hT, Bool.false_eq_true, if_false]
      rfl)
    (xpub hX1) fun hX2 => ?_
  obtain ⟨hcaps, hlc, hRq, hcP, hcC, hcB⟩ := lcred_grow hL.cred hroom (Or.inr hg'.symm) a
  have hl1 : xs.length + 1 ≤ lcap (xs.length + 1) := lcap_le (by omega)
  -- lsl x8, x21, #1
  let R1 : Bool → RegFile := fun b => (R' b).write 8#5 (BitVec.ofNat 64 (2 * lcap xs.length))
  refine lstepP htl 0x29bc (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 21#5) 63 62) R' R1 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29c0)) psA psA m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX2
    (fun b => by
      rw [gr_exec_lsl1 _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29bc rfl, e21 b, gr_shl1 _ (by omega)]) (pub_w' (xpub hX2) _ _) fun hX3 => ?_
  -- cmp x21, #0
  let psB : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 (lcap xs.length)) ((0x000#12 : BitVec 12).zeroExtend 64)
  refine lstepP htl 0x29c0 (.addSubImm .W64 .SUBS .xzr (.gpr 21#5) 0x000#12 false) R1 R1 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29c4)) psA psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
    (fun b => by
      rw [exec_cmpi _ _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x29c0 rfl, show (R1 b).read 21#5 = BitVec.ofNat 64 (lcap xs.length) by
        rw [rwn _ _ (by decide)]; exact e21 b])
    (xpub hX3) fun hX4 => ?_
  -- mov x26, x1; mov x27, x0; mov x0, x10; mov x19, x2
  let R2 : Bool → RegFile := fun b => (R1 b).write 26#5 ((W b).regs.read 1#5)
  refine lstepP htl 0x29c4 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 1#5) .LSL 0) R1 R2 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29c8)) psB psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29c4 rfl, show (R1 b).read 1#5 = (W b).regs.read 1#5 by
        rw [rwn _ _ (by decide)]; exact e0 b 1#5 (by decide)])
    (pub_w (xpub hX4) _ (fun b => (W b).regs.read 1#5) (Or.inr (hw02 1#5 (by decide)))) fun hX5 => ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 27#5 ((W b).regs.read 0#5)
  refine lstepP htl 0x29c8 (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 0#5) .LSL 0) R2 R3 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29cc)) psB psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX5
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29c8 rfl, show (R2 b).read 0#5 = (W b).regs.read 0#5 by
        rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact e0 b 0#5 (by decide)])
    (pub_w (xpub hX5) _ (fun b => (W b).regs.read 0#5) (Or.inr (hw02 0#5 (by decide)))) fun hX6 => ?_
  let R4 : Bool → RegFile := fun b => (R3 b).write 0#5 a
  refine lstepP htl 0x29cc (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 10#5) .LSL 0) R3 R4 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29d0)) psB psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX6
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29cc rfl, show (R3 b).read 10#5 = a by
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact e10 b])
    (pub_w' (xpub hX6) _ _) fun hX7 => ?_
  let R5 : Bool → RegFile := fun b => (R4 b).write 19#5 ((W b).regs.read 2#5)
  refine lstepP htl 0x29d0 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0) R4 R5 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29d4)) psB psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX7
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29d0 rfl, show (R4 b).read 2#5 = (W b).regs.read 2#5 by
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact e0 b 2#5 (by decide)])
    (pub_w (xpub hX7) _ (fun b => (W b).regs.read 2#5) (Or.inr (hw02 2#5 (by decide)))) fun hX8 => ?_
  -- csel x8, x14, x8, eq
  have e14 : ∀ b, (R5 b).read 14#5 = 4#64 := fun b => by
    simp only [R5, R4, R3, R2, R1, rd_write]; simp
    exact (fr b 14#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x14 b)
  have e8 : ∀ b, (R5 b).read 8#5 = BitVec.ofNat 64 (2 * lcap xs.length) := fun b => by
    simp only [R5, R4, R3, R2, R1, rd_write]; simp
  have hz0 : ∀ b, ConditionHolds .EQ (psB b) = true ↔ xs.length = 0 := fun b => by
    rw [show ConditionHolds .EQ (psB b) = decide (BitVec.ofNat 64 (lcap xs.length) =
        (0x000#12 : BitVec 12).zeroExtend 64) from cmp64_z _ _, decide_eq_true_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      rw [hg']; simpa using this
    · intro h0; rw [← hg', h0]; rfl
  let R6 : Bool → RegFile := fun b => (R5 b).write 8#5 (BitVec.ofNat 64 (lcap (xs.length + 1)))
  refine lstepP htl 0x29d4 (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 14#5) (.gpr 8#5) .EQ) R5 R6 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29d8)) psB psB m rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX8
    (fun b => by
      rw [exec_csel _ _ _ _ _ rfl rfl rfl]; simp only [lst, R6]; rw [pc_add4 _ 0x29d4 rfl]
      by_cases hc : ConditionHolds .EQ (psB b) = true
      · simp only [hc, if_true, e14 b, hlc, if_pos ((hz0 b).1 hc)]
      · simp only [hc, if_false, Bool.false_eq_true, e8 b, hlc, if_neg (fun h0 => hc ((hz0 b).2 h0))]
        rw [← hg'])
    (pub_w' (xpub hX8) _ _) fun hX9 => ?_
  -- str x10, [sp, #8]
  let m1 : Bool → Memory := fun b => (m b).write64 (spL p + 8#64) a
  refine lstr64 htl 0x29d8 (.gpr 10#5) (.Offset .sp 8#64) (spL p + 8#64) a R6 (spL p) psB m rfl (by decide)
    (by decide) (nlo_ok (by decide) (by decide)) hX9
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      show ((spL p &&& 0b1111#64) == 0#64) = true
      exact spAligned_of (spL_al hz))
    (fun b => by simp [evalAddrMode, CpuState.readReg64, lst])
    (fun b => rw_spL hz (hL.lr b) 8 (by omega))
    (fun b => by
      simp only [CpuState.readReg64, lst, show ((10#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      simp only [R6, R5, R4, R3, R2, R1, rd_write]; simp; exact e10 b) fun hX10 => ?_
  -- lsl x1, x8, #3; mov x21, x8
  let R7 : Bool → RegFile := fun b => (R6 b).write 1#5 (BitVec.ofNat 64 (8 * lcap (xs.length + 1)))
  refine lstepP htl 0x29dc (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 8#5) 61 60) R6 R7 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x29e0)) psB psB m1 rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX10
    (fun b => by
      rw [exec_lsl3 _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29dc rfl, show (R6 b).read 8#5 = BitVec.ofNat 64 (lcap (xs.length + 1)) from rws _ _ _, _root_.Q786.shl3])
    (pub_w' (xpub hX10) _ _) fun hX11 => ?_
  let R8 : Bool → RegFile := fun b => (R7 b).write 21#5 (BitVec.ofNat 64 (lcap (xs.length + 1)))
  refine lstepP htl 0x29e0 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 8#5) .LSL 0) R7 R8 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x29e4)) psB psB m1 rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX11
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x29e0 rfl, show (R7 b).read 8#5 = BitVec.ofNat 64 (lcap (xs.length + 1)) by
        rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (pub_w' (xpub hX11) _ _) fun hX12 => ?_
  -- bl realloc
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0x29e8)
  let R9 : Bool → RegFile := fun b => (R8 b).write 30#5 r
  refine lstepP htl 0x29e4 (.bl 0x933c#64) R8 R9 (spL p) (spL p) reallocAddr psB psB m1 rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX12
    (fun b => by rw [exec_bl]; simp only [lst]; rw [pc_add4 _ 0x29e4 rfl]; rfl)
    (pub_w' (xpub hX12) _ _) fun hX13 => ?_
  -- the call
  let T : Bool → State := fun b => lst (U b) (R9 b) (spL p) reallocAddr (psB b) (m1 b)
  have hT : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ lblk a xs.length) p.O p.Q
      (bb - Q850.Seal.costP (lblk a xs.length)) (nn - Q850.Seal.costC (lblk a xs.length))
      (tt - Q850.Seal.costB (lblk a xs.length)) 0 (T b) :=
    fun b => lw64 hz (hL.lr b) 8 (by omega) a rfl rfl rfl
  have hsecL : ∀ x, (drvSec p false).mem x → InLive (p.L ++ (Lx ++ lblk a xs.length)) x ∨ env.others x :=
    fun x hx => by
      rcases hx with ⟨y, hy, hq⟩ | h
      · exact Or.inl (Q850.Seal.inLive_l (hCx y hy x hq))
      · exact Or.inr (hSc x h).1
  have hstk : ∀ b, StackOk p.stackLo heapStackNeed (T b) := fun b => by
    refine ⟨?_, ?_, fun x hx => lr_rw hz (hT b) (scr_below hz hx)⟩
    · show _ ≤ (spL p).toNat
      simp only [heapStackNeed, drvStackNeed] at *; omega
    · show (spL p).toNat ≤ _
      simp only [mainFrameSize] at *; omega
  have kv : ∀ b (r : BitVec 5), r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨
      r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 → (T b).regs.read r = (R9 b).read r := fun _ _ _ => rfl
  have g19 : ∀ b, (T b).regs.read 19#5 = (W b).regs.read 2#5 := fun b => by
    show (R9 b).read 19#5 = _; simp [R9, R8, R7, R6, R5, rd_write]
  have g26 : ∀ b, (T b).regs.read 26#5 = (W b).regs.read 1#5 := fun b => by
    show (R9 b).read 26#5 = _; simp [R9, R8, R7, R6, R5, R4, R3, R2, rd_write]
  have g27 : ∀ b, (T b).regs.read 27#5 = (W b).regs.read 0#5 := fun b => by
    show (R9 b).read 27#5 = _; simp [R9, R8, R7, R6, R5, R4, R3, rd_write]
  have gR : ∀ b (r : BitVec 5), r = 20#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      (T b).regs.read r = (R' b).read r := fun b r hr => by
    show (R9 b).read r = _
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [R9, R8, R7, R6, R5, R4, R3, R2, R1, rd_write]
  have g20 : ∀ b, (T b).regs.read 20#5 = tokAddr p + BitVec.ofNat 64 c := fun b =>
    (gR b 20#5 (by decide)).trans (h20 b)
  have g21 : ∀ b, (T b).regs.read 21#5 = BitVec.ofNat 64 (lcap (xs.length + 1)) := fun b => by
    show (R9 b).read 21#5 = _; simp [R9, R8, rd_write]
  have g22 : ∀ b, (T b).regs.read 22#5 = BitVec.ofNat 64 xs.length := fun b =>
    (gR b 22#5 (by decide)).trans (e22 b)
  have g23 : ∀ b, (T b).regs.read 23#5 = 0x10000000000#64 := fun b =>
    (gR b 23#5 (by decide)).trans ((fr b 23#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x23 b))
  have g24 : ∀ b, (T b).regs.read 24#5 = 0x199999999999999a#64 := fun b =>
    (gR b 24#5 (by decide)).trans ((fr b 24#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x24 b))
  have g25 : ∀ b, (T b).regs.read 25#5 = 10#64 := fun b =>
    (gR b 25#5 (by decide)).trans ((fr b 25#5 (by decide) (by decide) (by decide) (by decide)).trans (hL.x25 b))
  have g28 : ∀ b, (T b).regs.read 28#5 = BitVec.ofNat 64 v := fun b => (gR b 28#5 (by decide)).trans (h28 b)
  have g0 : ∀ b, (T b).regs.read 0#5 = a := fun b => by
    show (R9 b).read 0#5 = _; simp [R9, R8, R7, R6, R5, R4, rd_write]
  have g1 : ∀ b, (T b).regs.read 1#5 = BitVec.ofNat 64 (8 * lcap (xs.length + 1)) := fun b => by
    show (R9 b).read 1#5 = _; simp [R9, R8, R7, rd_write]
  -- after the call (both cases)
  have post : ∀ (X : BitVec 64 → Prop) (U' : Bool → State) (u : BitVec 64),
      (∀ x, X x → InLive (lblk a xs.length) x) → XI (drvSec p false) U' →
      (∀ b, (U' b).regs.read 0#5 = u) → u ≠ 0#64 →
      (∀ b, HeapCallPost env (p.L ++ (Lx ++ lblk a xs.length)) p.stackLo X X (T b) (U' b)) →
      (∀ b, H env (p.L ++ (Lx ++ lblk u (xs.length + 1))) p.R
        (bb - Q850.Seal.costP (lblk u (xs.length + 1))) (nn - Q850.Seal.costC (lblk u (xs.length + 1)))
        (tt - Q850.Seal.costB (lblk u (xs.length + 1))) (U' b)) →
      (∀ x, InRange u (8 * lcap (xs.length + 1)) x → ¬ InLive (p.L ++ Lx) x ∧ ¬ env.others x ∧ ¬ InImage x) →
      (∀ b, LArr (U' b).mem u xs) → (∀ b, EnvKept (T b) (U' b)) →
      TReach k (fun b => TokStop (s b)) U' (Q810D.TokGoalX H E C env p s) := by
    intro X U' u hXs hXU hu0 hu hp hi hfr' harr hek
    refine lgrow_post hz (T := T) (fun b => rws _ _ _) g19 g26 g27 g20 g21 g22 g23 g24 g25 g28 hXU hu0 hu
      (fun b => (hp b).1) (fun _ => rfl) (fun b => ?_) (fun b x hx => ?_) (fun b => ?_) harr h
    · refine lr_call hz (hT b) hO' (fun x hx => scr_below hz hx)
        (fun x hx => Q850.Seal.inLive_r (hXs x hx)) (hp b) (hi b) (fun e he x hx => ?_) (hek b)
      rcases List.mem_append.1 he with he | he
      · exact (hT b).lx e (List.mem_append_left _ he) x hx
      · simp [lblk] at he; subst he
        obtain ⟨h1, h2, h3⟩ := hfr' x hx
        exact ⟨fun h => h1 (Q850.Seal.inLive_l h), h2, h3⟩
    · have hx' : LP p (Lx ++ lblk a xs.length) ca cn x := by
        rcases hx with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Q850.Seal.inLive_l h))
        · exact Or.inr (Or.inr h)
      exact (lp_keepC hz (hT b) rfl hXs (hp b) hx).trans
        ((lkw64 hz (hL.lr b) hx' (m b) 8 (by omega) a).trans (hL.hk b x hx))
    · refine lsv_keepC hz (hT b) rfl hXs (hp b) (lsv_congr' hz (hL.sv b) fun x h1 h2 =>
        read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ?_))
      subst e
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, spL_toNat_add hz _ (by omega)] at h1
      omega
  have hreq1 : 1 ≤ 8 * lcap (xs.length + 1) := by omega
  by_cases h0 : xs.length = 0
  · -- realloc(NULL, 32)
    have ha0 : a = 0#64 := hL.a0 (List.length_eq_zero_iff.1 h0)
    have hlb0 : lblk a xs.length = [] := by simp [lblk, h0]
    refine gr_xrealloc_null hz.hH htl env (p.L ++ (Lx ++ lblk a xs.length)) p.R
      (bb - Q850.Seal.costP (lblk a xs.length)) (nn - Q850.Seal.costC (lblk a xs.length))
      (tt - Q850.Seal.costB (lblk a xs.length)) (8 * lcap (xs.length + 1)) p.stackLo hX13
      (afterClosed_drvSec p) (fun _ => rfl) (fun _ => spL_al hz) r (fun b => rws _ _ _) (by decide)
      (by decide) (fun b => (g0 b).trans ha0) g1 (fun b => (hT b).inv) hsecL hstk
      (fun b x hx => (hSc x (scr_below hz hx)).1) (fun x hx => Or.inr (scr_below hz hx))
      ⟨hreq1, hRq, by omega, by rw [if_pos h0] at hcC; omega, by omega⟩ ?_
    intro U' hXU hpost hek hx0
    have hu0 : ∀ b, (U' b).regs.read 0#5 = (U' false).regs.read 0#5 := fun b => by
      cases b
      · rfl
      · exact hx0.symm
    have hF := (hpost false).2.1
    refine post (fun _ => False) U' _ (fun x hx => hx.elim) hXU hu0 hF.1 (fun b => (hpost b).1)
      (fun b => ?_) (fun x hx => ?_) (fun b => by intro i hi; simp [h0] at hi) (fun b => (hek b).1)
    · have h2 := (hpost b).2.2
      rw [show (U' b).regs.read 0 = _ from hu0 b, show p.L ++ (Lx ++ lblk a xs.length) ++ [((U' false).regs.read 0#5, 8 * lcap (xs.length + 1))]
        = p.L ++ (Lx ++ lblk ((U' false).regs.read 0#5) (xs.length + 1)) by simp [lblk, h0]] at h2
      refine hz.hH.mono env _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_ <;>
        simp [lblk, h0, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB]
    · obtain ⟨-, h1, h2, h3⟩ := hF.2.2.2.2 x hx
      exact ⟨fun h => h1 (by rw [hlb0, List.append_nil]; exact h), h2, h3⟩
  · -- realloc(a, 8 * cap)
    obtain ⟨hL0, hcP0, hcC0, hcB0⟩ := lblk_cost a xs.length h0
    rw [if_neg h0] at hcC
    have he : (p.L ++ (Lx ++ lblk a xs.length)).eraseIdx (p.L ++ Lx).length = p.L ++ Lx := by
      rw [hL0, ← List.append_assoc, show p.L ++ Lx ++ [(a, 8 * lcap xs.length)] =
        p.L ++ Lx ++ [(a, 8 * lcap xs.length)] ++ [] from (List.append_nil _).symm, eraseIdx_mid,
        List.append_nil]
    refine gr_xrealloc hz.hH htl env (p.L ++ (Lx ++ lblk a xs.length)) p.R
      (bb - Q850.Seal.costP (lblk a xs.length)) (nn - Q850.Seal.costC (lblk a xs.length))
      (tt - Q850.Seal.costB (lblk a xs.length)) (8 * lcap (xs.length + 1)) (p.L ++ Lx).length p.stackLo
      (a, 8 * lcap xs.length) hX13 (afterClosed_drvSec p) (fun _ => rfl) (fun _ => spL_al hz) r
      (fun b => rws _ _ _) (by decide) (by decide) (by rw [hL0, ← List.append_assoc]; simp [blockAt]) g0
      (fun x hx hs' => ?_) g1 (fun b => (hT b).inv) hsecL hstk
      (fun b x hx => (hSc x (scr_below hz hx)).1) (fun x hx => Or.inr (scr_below hz hx))
      ⟨hreq1, hRq, by omega, by omega, by omega⟩ ?_
    · obtain ⟨-, hno, -, hnl, -⟩ := lblk_rw hz (hL.lr false) h0 hx
      rcases hs' with ⟨y, hy, hq⟩ | h
      · exact hnl (hCx y hy x hq)
      · exact hno (hSc x h).1
    intro U' hXU hpost hek hx0
    have hu0 : ∀ b, (U' b).regs.read 0#5 = (U' false).regs.read 0#5 := fun b => by
      cases b
      · rfl
      · exact hx0.symm
    have hF := (hpost false).2.1
    rw [he] at hF
    refine post (InRange a (8 * lcap xs.length)) U' _ (fun x hx => ⟨(a, 8 * lcap xs.length), by rw [hL0]; simp, hx⟩) hXU hu0
      hF.1 (fun b => (hpost b).1) (fun b => ?_) (fun x hx => ?_) (fun b => ?_) (fun b => (hek b).1)
    · have h2 := (hpost b).2.2.2
      rw [he, show (U' b).regs.read 0 = _ from hu0 b, show p.L ++ Lx ++ [((U' false).regs.read 0#5, 8 * lcap (xs.length + 1))]
        = p.L ++ (Lx ++ lblk ((U' false).regs.read 0#5) (xs.length + 1)) by simp [lblk]] at h2
      refine hz.hH.mono env _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · simp only [lblk, Nat.add_one_ne_zero, if_false, Q850.Seal.costP, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, freePhysRefund] at hcP0 ⊢
        omega
      · simp only [lblk, Nat.add_one_ne_zero, if_false, Q850.Seal.costC, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero] at hcC0 ⊢
        omega
      · simp only [lblk, Nat.add_one_ne_zero, if_false, Q850.Seal.costB, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero] at hcB0 ⊢
        omega
    · obtain ⟨-, h1, h2, h3⟩ := hF.2.2.2.2 x hx
      exact ⟨h1, h2, h3⟩
    · refine larr_move (m := m b) (fun j hj => ?_) (hL.arr b)
      have hc := (hpost b).2.2.1 j (by have := lcap_le (k := xs.length) (by omega); omega)
      rw [show (U' b).regs.read 0 = _ from hu0 b] at hc
      rw [hc]
      show ((m b).write64 (spL p + 8#64) a).read8 _ = _
      refine read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ?_)
      have hin : InRange a (8 * lcap xs.length) (a + BitVec.ofNat 64 j) := by
        have hb := lcap_bnd hz (hL.lr false)
        unfold InRange
        rcases hb with ⟨hb1, hb2⟩ | hb
        · rw [toNat_add_ofNat _ _ (by omega)]; omega
        · exact absurd hb h0
      have hno := (lblk_rw hz (hL.lr false) h0 hin).2.1
      rw [e] at hno
      exact hno (hSc _ (scr_spL hz 8 i (by omega))).1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLP
/-!
# q850 Task B: `list`'s array store (`0x1003a10`, `str x28, [x10, x22, lsl #3]`)

* `b_eq2c` (the `cmp w9, #','` flags), `lldbU` (`ldurb wd, [xn, #off]`), `tn3`.
* `lblk_byte`: a byte of the array block (address arithmetic, and it is read-write, not `others`,
  not in `Lx`); `lblk_off`: bytes of `others` or of `Lx` are off the block's entries.
* `lwB`: `LR` across a 64-bit store into the array block; `larr_snoc`.
* `lsto`: the store from `LS`, keeping `LR`, the protected bytes, `LSv`, giving `LArr (xs ++ [v])`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem b_eq2c : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x2c#12) = decide (c = 0x2c#8) :=
  byte_all (by decide +kernel)

/-- `ldurb wd, [xn, #off]` on flat states. -/
theorem lldbU {U : Bool → State} (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off a : BitVec 64)
    (c : BitVec 8) (Ra : Bool → RegFile) (sa : BitVec 64) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.UnscaledOffset (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)))
    (ha : ∀ b, (Ra b).read n = a) (hc : ∀ b, (m b).read8 (a + off) = c)
    (hr : ∀ b, (m b).canRead (a + off) 1 = true)
    (h : XI (drvSec p false) (fun b => lst (U b) ((Ra b).write d (zb8 c)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) →
      TReach k St (fun b => lst (U b) ((Ra b).write d (zb8 c)) sa
        (BitVec.ofNat 64 (0x1001000 + (o + 4))) (ps b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (ps b) (m b)) Q :=
  lldr htl o .W32 .B8 d (.UnscaledOffset (.gpr n) off) (a + off) (fun _ => zb8 c) Ra sa ps m hdec ho h4 hd
    (Or.inr rfl) hnl hX (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by simp [evalAddrMode, CpuState.readReg64, hn, lst, ha b]) hr
    (fun b => by simp only [ldVal, Mem.readSized, lst]; rw [hc b]; exact zx_ldb _) h

theorem tn3 (a : BitVec 64) (x y : Nat) (h : a.toNat + x + y < 2 ^ 64) :
    (a + BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat = a.toNat + x + y := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx : x < 2 ^ 64 := by omega
  have hy : y < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A byte of the array block. -/
theorem lblk_byte (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {a : BitVec 64} {n : Nat}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ lblk a n) O' Q' bb nn tt c w) (hn : n ≠ 0)
    {q i : Nat} (hq : q + i < 8 * lcap n) :
    (a + BitVec.ofNat 64 q + BitVec.ofNat 64 i).toNat = a.toNat + q + i ∧
    InRange a (8 * lcap n) (a + BitVec.ofNat 64 q + BitVec.ofNat 64 i) ∧
    IsRw w.mem (a + BitVec.ofNat 64 q + BitVec.ofNat 64 i) ∧
    ¬ env.others (a + BitVec.ofNat 64 q + BitVec.ofNat 64 i) ∧
    ¬ InImage (a + BitVec.ofNat 64 q + BitVec.ofNat 64 i) ∧
    ∀ e ∈ Lx, ¬ InRange e.1 e.2 (a + BitVec.ofNat 64 q + BitVec.ofNat 64 i) := by
  have hb := (lcap_bnd hz hr).resolve_right hn
  have e := tn3 a q i (by omega)
  have hin : InRange a (8 * lcap n) (a + BitVec.ofNat 64 q + BitVec.ofNat 64 i) := by
    unfold InRange; rw [e]; omega
  have h := lblk_rw hz hr hn hin
  exact ⟨e, hin, h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Bytes of `others` or of `Lx` are off the array block's 8 bytes at `a + q`. -/
theorem lblk_off (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {a : BitVec 64} {n : Nat}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ lblk a n) O' Q' bb nn tt c w) (hn : n ≠ 0)
    {q : Nat} (hq : q + 8 ≤ 8 * lcap n) {x : BitVec 64} (hx : env.others x ∨ InLive Lx x) :
    Off x (a + BitVec.ofNat 64 q) 8 :=
  off_of_ne fun i hi e => by
    subst e
    have h := lblk_byte hz hr hn (q := q) (i := i) (by omega)
    rcases hx with hx | ⟨f, hf, hfx⟩
    · exact h.2.2.2.1 hx
    · exact h.2.2.2.2.2 f hf hfx

/-- `LR` across a 64-bit store into the array block. -/
theorem lwB (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State} {a : BitVec 64} {n : Nat}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ lblk a n) p.O Q' bb nn tt c w) (hn : n ≠ 0)
    {q : Nat} (hq : q + 8 ≤ 8 * lcap n) (v : BitVec 64)
    (hm : w'.mem = w.mem.write64 (a + BitVec.ofNat 64 q) v)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hos : w'.os = w.os) :
    LR H E C env p si (s b) (Y b) (Lx ++ lblk a n) p.O Q' bb nn tt c w' := by
  have hrw : RwN w.mem (a + BitVec.ofNat 64 q) 8 := fun i hi =>
    (lblk_byte hz hr hn (q := q) (i := i) (by omega)).2.2.1
  refine lr_mem hz hr (lfv hz).2.2.2
    (F := fun x => ∃ i, i < 8 ∧ x = a + BitVec.ofNat 64 q + BitVec.ofNat 64 i)
    (fun x ⟨i, hi, e⟩ => Or.inr ⟨(a, 8 * lcap n), by simp [lblk, hn],
      e ▸ (lblk_byte hz hr hn (q := q) (i := i) (by omega)).2.1⟩) (fun x hx => ?_) (fun x => ?_) htp hos
  · have hoff : Off x (a + BitVec.ofNat 64 q) 8 := off_of_ne fun i hi e => hx ⟨i, hi, e⟩
    rw [hm]
    exact ⟨(write64_pv v hrw x).1, (write64_pv v hrw x).2, read8_write64_off _ _ _ _ hoff⟩
  · rw [hm]; exact write64_pv v hrw x

/-- Appending to the array. -/
theorem larr_snoc {m : Memory} {a : BitVec 64} {xs : List Nat} (v : Nat) (hA : LArr m a xs)
    (hb : a.toNat + 8 * xs.length + 8 ≤ 2 ^ 48) :
    LArr (m.write64 (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)) a (xs ++ [v]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < xs.length
  · rw [List.getElem_append_left hil, ← hA i hil]
    refine rd64_eq fun k hk => read8_write64_off _ _ _ _ (off_of_ne fun i' hi' e => ?_)
    have := congrArg BitVec.toNat e
    rw [tn3 a _ _ (by omega), tn3 a _ _ (by omega)] at this
    omega
  · have hie : i = xs.length := by omega
    subst hie
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact read64_write64_same _ _ _

theorem shl3 (n : Nat) (h : n < 2 ^ 60) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  omega

/-- **The array store** at `0x1003a10`: `str x28, [x10, x22, lsl #3]`. -/
theorem lsto (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat} {Lx : Live} {bb nn tt : Nat}
    {W U : Bool → State} {xs : List Nat} {a : BitVec 64} {c v : Nat} {R : Bool → RegFile}
    {ps : Bool → PState} {m : Bool → Memory}
    (hS : LS H E C env p s Y vs o ca cn Lx bb nn tt W U xs a c v R ps m)
    (h : XI (drvSec p false) (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + (0x2a10 + 4)))
        (ps b) ((m b).write64 (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v))) →
      (∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ lblk a (xs.length + 1)) p.O p.Q
        (bb - Q850.Seal.costP (lblk a (xs.length + 1))) (nn - Q850.Seal.costC (lblk a (xs.length + 1)))
        (tt - Q850.Seal.costB (lblk a (xs.length + 1))) 0
        (lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + (0x2a10 + 4))) (ps b)
          ((m b).write64 (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)))) →
      (∀ b x, LP p Lx ca cn x →
        ((m b).write64 (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)).read8 x =
          (W b).mem.read8 x) →
      (∀ b, LSv p o (W b) ((m b).write64 (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v))) →
      (∀ b, LArr ((m b).write64 (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)) a (xs ++ [v])) →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + (0x2a10 + 4))) (ps b)
          ((m b).write64 (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a10)) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn : xs.length + 1 ≠ 0 := by omega
  have hb := (lcap_bnd hz (hS.lr false)).resolve_right hn
  have hq : 8 * xs.length + 8 ≤ 8 * lcap (xs.length + 1) := by omega
  have hea : ∀ b, (R b).read 10#5 + (BitVec.ofNat 64 xs.length <<< 3) =
      a + BitVec.ofNat 64 (8 * xs.length) := fun b => by
    rw [hS.x10 b, shl3 _ (by omega)]
  refine lstr64 htl 0x2a10 (.gpr 28#5) (.RegOffset (.gpr 10#5) (.gpr 22#5) .UXTX 3)
    (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v) R (spL p) ps m rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) hS.xi
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, lst, extendVal]
      rw [if_neg (by decide), if_neg (by decide), hS.x22 b, ← hea b])
    (fun b => storeOk_of_off
      (fun i hi => (lblk_byte hz (hS.lr b) hn (q := 8 * xs.length) (i := i) (by omega)).2.2.1)
      (fun i hi => (lblk_byte hz (hS.lr b) hn (q := 8 * xs.length) (i := i) (by omega)).2.2.2.2.1))
    (fun b => by simp only [CpuState.readReg64, lst]; rw [if_neg (by decide)]; exact hS.x28 b)
    fun hX1 => ?_
  refine h hX1 (fun b => lwB hz (hS.lr b) hn hq _ rfl rfl rfl) (fun b x hx => ?_) (fun b => ?_)
    (fun b => larr_snoc v (hS.arr b) (by omega))
  · rw [read8_write64_off _ _ _ _ (lblk_off hz (hS.lr b) hn hq ?_)]
    · exact hS.hk b x hx
    rcases lp_facts hz hx with h1 | h1
    · exact Or.inl h1.1
    · exact Or.inr h1
  · obtain ⟨hlo, h48, hq', hs⟩ := vq_facts hz
    simp only [drvStackNeed] at hlo
    refine lsv_congr' hz (hS.sv b) fun x h1 h2 => read8_write64_off _ _ _ _ (lblk_off hz (hS.lr b) hn hq ?_)
    have hsc : DrvScratch p x := by unfold DrvScratch stackBelow; omega
    exact Or.inl ((lfv hz).2.1 x hsc).1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLP2
/-!
# q850 Task B: after the array store (`0x1003a14`-`0x1003a3c`)

`lput`: from `LS` (`x20 = tok + jd + 1`): the store, `x22 := |xs| + 1`, the delimiter at `jd`; on `,`
back to the loop head `LH (xs ++ [v]) a (jd + 1)`, otherwise the cells (`*x1 = a`, `*x0 = tok + jd`,
`*x2 = |xs| + 1`), `w0 = 1` and the epilogue to the caller.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem addr_pred (A : BitVec 64) (i : Nat) :
    A + BitVec.ofNat 64 (i + 1) + 0xffffffffffffffff#64 = A + BitVec.ofNat 64 i := by
  rw [← addr_succ A i, BitVec.add_assoc (A + BitVec.ofNat 64 i),
    show (1#64 + 0xffffffffffffffff#64) = 0#64 from rfl, BitVec.add_zero]

theorem addr_pred' (A : BitVec 64) (i : Nat) :
    A + BitVec.ofNat 64 (i + 1) - (0x001#12).zeroExtend 64 = A + BitVec.ofNat 64 i := by
  rw [← addr_succ A i, show (0x001#12).zeroExtend 64 = 1#64 from rfl, BitVec.add_sub_cancel]

theorem lp_mono {Lx L2 : Live} {ca cn : Nat} {x : BitVec 64} (h : LP p Lx ca cn x) : LP p (Lx ++ L2) ca cn x := by
  rcases h with h | ⟨e, he, hin⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, List.mem_append_left _ he, hin⟩)
  · exact Or.inr (Or.inr h)

theorem lsv_regs {o : Nat} {W W' : State} {m : Memory} (h : LSv p o W m) (hr : W'.regs = W.regs) :
    LSv p o W' m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  exact ⟨hr ▸ a1, a2, hr ▸ a3, hr ▸ a4, hr ▸ a5, hr ▸ a6, hr ▸ a7, hr ▸ a8, hr ▸ a9, hr ▸ a10, hr ▸ a11,
    hr ▸ a12⟩

/-- The array survives a store into one of `do_vec`'s cells. -/
theorem larr_cell (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c' : Nat} {w : State} {a : BitVec 64} {n : Nat}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ lblk a n) O' Q' bb nn tt c' w) (hn : n ≠ 0)
    {xs : List Nat} (hl : xs.length ≤ lcap n) {m : Memory} (hA : LArr m a xs) (c : Nat) (hc : c + 8 ≤ 0xf0)
    (V : BitVec 64) : LArr (m.write64 (vq p + BitVec.ofNat 64 c) V) a xs := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  intro i hi
  rw [← hA i hi]
  refine rd64_eq fun k' hk => read8_write64_off _ _ _ _ (off_of_ne fun i' hi' e => ?_)
  have h1 := (lblk_byte hz hr hn (q := 8 * i) (i := k') (by omega)).2.2.2.1
  rw [e] at h1
  exact h1 ((lfv hz).2.1 _ (scr_vq hlo c i' (by omega))).1

/-- **After the array store**, `0x1003a10`-`0x1003a3c`. -/
theorem lput (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80 ∧ (ca + 8 ≤ cn ∨ cn + 8 ≤ ca))
    (hoN : NLo (o + 4)) {Lx : Live} {bb nn tt jc : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    (hx0 : ∀ b, (W b).regs.read 0#5 = vq p + 0x80#64)
    (hx1 : ∀ b, (W b).regs.read 1#5 = vq p + BitVec.ofNat 64 ca)
    (hx2 : ∀ b, (W b).regs.read 2#5 = vq p + BitVec.ofNat 64 cn)
    {U : Bool → State} {xs : List Nat} {a : BitVec 64} {jd v F' : Nat} {R : Bool → RegFile}
    {ps : Bool → PState} {m : Bool → Memory}
    (hS : LS H E C env p s Y vs o ca cn Lx bb nn tt W U xs a (jd + 1) v R ps m)
    (hjd : jd ≤ (tokStr p).length)
    (hlog : tb p jd = 0x2c#8 →
      list ((tokStr p).drop jc) = (listRest F' ((tokStr p).drop (jd + 1))).map (fun r => ((xs ++ [v]) ++ r.1, r.2)) ∧
      lstore ((tokStr p).drop jc) = (xs ++ [v]).length + lstoreRest F' ((tokStr p).drop (jd + 1)) ∧
      (tokStr p).length + 1 ≤ F' + (jd + 1) ∧ jd + 1 ≤ (tokStr p).length ∧
      LCred p (lstore ((tokStr p).drop jc)) bb nn tt)
    (hc : tb p jd = 0x2c#8 → ∀ (R' : Bool → RegFile) (ps' : Bool → PState) (m' : Bool → Memory),
      LH H E C env p s Y vs o ca cn Lx bb nn tt jc W U (xs ++ [v]) a (jd + 1) F' R' ps' m' →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (U b) (R' b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2964)) (ps' b) (m' b))
        (Q810D.TokGoalX H E C env p s))
    (he : tb p jd ≠ 0x2c#8 → ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4))
        (Lx ++ lblk a (xs.length + 1)) p.O p.Q (bb - Q850.Seal.costP (lblk a (xs.length + 1)))
        (nn - Q850.Seal.costC (lblk a (xs.length + 1))) (tt - Q850.Seal.costB (lblk a (xs.length + 1))) 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 1#64) →
      (∀ b, (W' b).mem.read64 (vq p + 0x80#64) = tokAddr p + BitVec.ofNat 64 jd) →
      (∀ b, (W' b).mem.read64 (vq p + BitVec.ofNat 64 ca) = a) →
      (∀ b, (W' b).mem.read64 (vq p + BitVec.ofNat 64 cn) = BitVec.ofNat 64 (xs.length + 1)) →
      (∀ b, LArr (W' b).mem a (xs ++ [v])) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b))
      (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a10)) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn : xs.length + 1 ≠ 0 := by omega
  have hb := (lcap_bnd hz (hS.lr false)).resolve_right hn
  refine lsto hz hS fun hX0 hr0 hk0 hsv0 ha0 => ?_
  -- add x8, x22, #1
  let R1 : Bool → RegFile := fun b => (R b).write 8#5 (BitVec.ofNat 64 (xs.length + 1))
  refine lstepP htl 0x2a14 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 22#5) 0x001#12 false) R R1 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a18)) ps ps _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX0
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [lst]
      rw [hS.x22 b, pc_add4 _ 0x2a14 rfl, show (0x001#12).zeroExtend 64 = 1#64 from rfl, ← BitVec.ofNat_add])
    (pub_w' (xpub hX0) _ _) fun hX1 => ?_
  -- ldurb w9, [x20, #-1]
  have htm := fun b => tok_memLs hz (hr0 b) jd hjd
  have e20 : ∀ b, (R1 b).read 20#5 = tokAddr p + BitVec.ofNat 64 (jd + 1) := fun b => by
    show ((R b).write 8#5 _).read 20#5 = _; rw [rwn _ _ (by decide)]; exact hS.x20 b
  refine lldbU htl 0x2a18 9#5 20#5 0xffffffffffffffff#64 (tokAddr p + BitVec.ofNat 64 (jd + 1)) (tb p jd) R1
    (spL p) ps _ rfl (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl rfl hX1 e20
    (fun b => by rw [addr_pred]; exact (htm b).1) (fun b => by rw [addr_pred]; exact (htm b).2) fun hX2 => ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (zb8 (tb p jd))
  -- mov x22, x8
  let R3 : Bool → RegFile := fun b => (R2 b).write 22#5 (BitVec.ofNat 64 (xs.length + 1))
  refine lstepP htl 0x2a1c (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 8#5) .LSL 0) R2 R3 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a20)) ps ps _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX2
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [lst]
      rw [pc_add4 _ 0x2a1c rfl, show (R2 b).read 8#5 = BitVec.ofNat 64 (xs.length + 1) from by
        show ((R1 b).write 9#5 _).read 8#5 = _; rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (pub_w' (xpub hX2) _ _) fun hX3 => ?_
  have fr : ∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 22#5 → (R3 b).read r = (R b).read r :=
    fun b r h8 h9 h22 => by
      show ((((R b).write 8#5 _).write 9#5 _).write 22#5 _).read r = _
      rw [rwn _ _ h22, rwn _ _ h9, rwn _ _ h8]
  -- cmp w9, #','
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 (tb p jd)) 0x02c#12
  refine lstepP htl 0x2a20 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x02c#12 false) R3 R3 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a24)) ps psA _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX3
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [lst]
      rw [pc_add4 _ 0x2a20 rfl, show (R3 b).read 9#5 = zb8 (tb p jd) from by
        show ((R2 b).write 22#5 _).read 9#5 = _; rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (xpub hX3) fun hX4 => ?_
  have hlen : (xs ++ [v]).length = xs.length + 1 := by simp
  by_cases hcm : tb p jd = 0x2c#8
  · have hT : ConditionHolds .EQ (psA false) = true := by
      show ConditionHolds .EQ (flagsWI .SUBS (zb8 (tb p jd)) 0x02c#12) = true
      rw [b_eq2c]; exact decide_eq_true hcm
    refine lstepP htl 0x2a24 (.bCond .EQ 0xffffffffffffff40#64) R3 R3 (spL p) (spL p)
      (BitVec.ofNat 64 (0x1001000 + 0x2964)) psA psA _ rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
      (fun b => by rw [exec_bcond]; simp only [lst, show psA b = psA false from rfl, hT, if_true]; rfl)
      (xpub hX4) fun hX5 => ?_
    obtain ⟨l1, l2, l3, l4, l5⟩ := hlog hcm
    refine hc hcm R3 psA _ ⟨hX5, fun b => ?_, hk0, hsv0, ha0, fun h => absurd h (by simp),
      fun b r hr2 => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, l1, l2, l3, l4, l5⟩
    · rw [hlen]; exact lrT hz (hr0 b)
    · have h8 : r ≠ 8#5 := fun e => by subst e; simp at hr2
      have h9 : r ≠ 9#5 := fun e => by subst e; simp at hr2
      have h22 : r ≠ 22#5 := fun e => by subst e; simp at hr2
      rw [fr b r h8 h9 h22]; exact hS.r02 b r hr2
    · rw [fr b _ (by decide) (by decide) (by decide)]; exact hS.x10 b
    · rw [fr b _ (by decide) (by decide) (by decide)]; exact hS.x12 b
    · rw [fr b _ (by decide) (by decide) (by decide)]; exact hS.x13 b
    · rw [fr b _ (by decide) (by decide) (by decide)]; exact hS.x14 b
    · rw [fr b _ (by decide) (by decide) (by decide)]; exact hS.x20 b
    · rw [fr b _ (by decide) (by decide) (by decide), hlen]; exact hS.x21 b
    · rw [hlen]; exact rws _ _ _
    · rw [fr b _ (by decide) (by decide) (by decide)]; exact hS.x23 b
    · rw [fr b _ (by decide) (by decide) (by decide)]; exact hS.x24 b
    · rw [fr b _ (by decide) (by decide) (by decide)]; exact hS.x25 b
  -- the exit
  have hT : ConditionHolds .EQ (psA false) = false := by
    show ConditionHolds .EQ (flagsWI .SUBS (zb8 (tb p jd)) 0x02c#12) = false
    rw [b_eq2c]; exact decide_eq_false hcm
  refine lstepP htl 0x2a24 (.bCond .EQ 0xffffffffffffff40#64) R3 R3 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a28)) psA psA _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX4
    (fun b => by
      rw [exec_bcond]; simp only [lst, show psA b = psA false from rfl, hT, Bool.false_eq_true, if_false]; rfl)
    (xpub hX4) fun hX5 => ?_
  -- sub x9, x20, #1
  let R4 : Bool → RegFile := fun b => (R3 b).write 9#5 (tokAddr p + BitVec.ofNat 64 jd)
  refine lstepP htl 0x2a28 (.addSubImm .W64 .SUB (.gpr 9#5) (.gpr 20#5) 0x001#12 false) R3 R4 (spL p)
    (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2a2c)) psA psA _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX5
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl]; simp only [lst]
      rw [fr b _ (by decide) (by decide) (by decide), hS.x20 b, addr_pred', pc_add4 _ 0x2a28 rfl])
    (pub_w' (xpub hX5) _ _) fun hX6 => ?_
  have fr4 : ∀ b (r : BitVec 5), r ≠ 8#5 → r ≠ 9#5 → r ≠ 22#5 → (R4 b).read r = (R b).read r :=
    fun b r h8 h9 h22 => by show ((R3 b).write 9#5 _).read r = _; rw [rwn _ _ h9]; exact fr b r h8 h9 h22
  let M : Bool → Memory := fun b => (m b).write64 (a + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)
  let W'' : Bool → State := fun b => { (W b) with mem := M b }
  have hk' : ∀ b x, LP p (Lx ++ lblk a (xs.length + 1)) ca cn x → (M b).read8 x = (W'' b).mem.read8 x :=
    fun _ _ _ => rfl
  -- str x10, [x1]
  refine lstrC (ca := ca) (cn := cn) (W := W'') hz htl 0x2a2c (.gpr 10#5) 1#5 ca a R4 (spL p) psA M rfl
    (by decide) (by decide) (nlo_ok (by decide) (by decide)) rfl hX6
    (fun b => (fr4 b 1#5 (by decide) (by decide) (by decide)).trans ((hS.r02 b 1#5 (by decide)).trans (hx1 b)))
    (fun b => by
      simp only [CpuState.readReg64, lst]; rw [if_neg (by decide)]
      exact (fr4 b 10#5 (by decide) (by decide) (by decide)).trans (hS.x10 b))
    (by omega) (fun i hi => by unfold lcells; omega) (fun b => lrT hz (hr0 b)) hk' (fun b => lsv_regs (hsv0 b) rfl) fun hX7 hr7 hk7 hsv7 => ?_
  -- str x9, [x0]
  refine lstrC (ca := ca) (cn := cn) (W := W'') hz htl 0x2a30 (.gpr 9#5) 0#5 0x80
    (tokAddr p + BitVec.ofNat 64 jd) R4 (spL p) psA _ rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl hX7
    (fun b => (fr4 b 0#5 (by decide) (by decide) (by decide)).trans ((hS.r02 b 0#5 (by decide)).trans (hx0 b)))
    (fun b => by simp only [CpuState.readReg64, lst]; rw [if_neg (by decide)]; exact rws _ _ _)
    (by omega) (fun i hi => by unfold lcells; omega) hr7 hk7 hsv7 fun hX8 hr8 hk8 hsv8 => ?_
  -- mov w0, #1
  let R5 : Bool → RegFile := fun b => (R4 b).write 0#5 1#64
  refine lstepP htl 0x2a34 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0) R4 R5 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a38)) psA psA _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX8
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [lst]; rw [pc_add4 _ 0x2a34 rfl]; rfl)
    (pub_w' (xpub hX8) _ _) fun hX9 => ?_
  -- str x8, [x2]
  refine lstrC (ca := ca) (cn := cn) (W := W'') hz htl 0x2a38 (.gpr 8#5) 2#5 cn
    (BitVec.ofNat 64 (xs.length + 1)) R5 (spL p) psA _ rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl hX9
    (fun b => by
      show ((R4 b).write 0#5 _).read 2#5 = _
      rw [rwn _ _ (by decide)]
      exact (fr4 b 2#5 (by decide) (by decide) (by decide)).trans ((hS.r02 b 2#5 (by decide)).trans (hx2 b)))
    (fun b => by
      simp only [CpuState.readReg64, lst]; rw [if_neg (by decide)]
      show ((R4 b).write 0#5 _).read 8#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (by omega) (fun i hi => by unfold lcells; omega) (fun b => lrT hz (hr8 b)) hk8 hsv8 fun hX10 hr10 hk10 hsv10 => ?_
  -- b 0x1003a4c
  refine lstepP htl 0x2a3c (.b 0x0000000000000010#64) R5 R5 (spL p) (spL p)
    (BitVec.ofNat 64 (0x1001000 + 0x2a4c)) psA psA _ rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX10
    (fun b => by rw [Q786.exec_b]; simp only [lst]; rfl) (xpub hX10) fun hX11 => ?_
  refine lepi hz ⟨hca.1, hca.2.1, hca.2.2.1, hca.2.2.2.1⟩ hoN hW hX11 (fun b => lrT hz (hr10 b))
    (fun b x hx => (hk10 b x (lp_mono hx)).trans (hk0 b x hx)) (fun b => lsv_regs (hsv10 b) rfl) fun W' hV hK h0 hm => ?_
  have hcd : ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80 ∧ (ca + 8 ≤ cn ∨ cn + 8 ≤ ca) := hca.2.2
  refine he hcm W' hV hK (fun b => (h0 b).trans (rws _ _ _)) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_)
  · rw [hm b, rd_spL _ _ _ 0x80 cn (by omega), read64_write64_same]
  · rw [hm b, rd_spL _ _ _ ca cn (by omega), rd_spL _ _ _ ca 0x80 (by omega), read64_write64_same]
  · rw [hm b, read64_write64_same]
  · have hl : (xs ++ [v]).length ≤ lcap (xs.length + 1) := by rw [hlen]; omega
    rw [hm b]
    refine larr_cell hz (hr0 b) hn hl ?_ cn (by omega) _
    refine larr_cell hz (hr0 b) hn hl ?_ 0x80 (by omega) _
    exact larr_cell hz (hr0 b) hn hl (ha0 b) ca (by omega) _

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLQ
/-!
# q850 Task B: `list`'s loop (`0x1003964`-`0x1003a3c`), by induction on the fuel

`lloop`: from the loop head `LH`, every path ends at the caller's `hs` (the list parsed, its array in
`Lx ++ lblk a |xs|`) or `hf` (malformed: the array freed). One iteration is `lnum` (the number),
`lgrow` (room for one more entry), `lput` (the store and the delimiter).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem map_snoc_list (xs : List Nat) (v : Nat) (o : Option (List Nat × Bytes)) :
    (o.map (fun r => (v :: r.1, r.2))).map (fun r => (xs ++ r.1, r.2)) =
      o.map (fun r => ((xs ++ [v]) ++ r.1, r.2)) := by
  cases o <;> simp

/-- **`list`'s loop.** -/
theorem lloop (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat}
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80 ∧ (ca + 8 ≤ cn ∨ cn + 8 ≤ ca))
    (hoN : NLo (o + 4)) {Lx : Live} {bb nn tt jc : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    (hx0 : ∀ b, (W b).regs.read 0#5 = vq p + 0x80#64)
    (hx1 : ∀ b, (W b).regs.read 1#5 = vq p + BitVec.ofNat 64 ca)
    (hx2 : ∀ b, (W b).regs.read 2#5 = vq p + BitVec.ofNat 64 cn)
    (hs : ∀ (jc' : Nat) (xs : List Nat) (a : BitVec 64) (W' : Bool → State),
      list ((tokStr p).drop jc) = some (xs, (tokStr p).drop jc') →
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4))
        (Lx ++ lblk a xs.length) p.O p.Q (bb - Q850.Seal.costP (lblk a xs.length))
        (nn - Q850.Seal.costC (lblk a xs.length)) (tt - Q850.Seal.costB (lblk a xs.length)) 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 1#64) →
      (∀ b, (W' b).mem.read64 (vq p + 0x80#64) = tokAddr p + BitVec.ofNat 64 jc') →
      (∀ b, (W' b).mem.read64 (vq p + BitVec.ofNat 64 ca) = a) →
      (∀ b, (W' b).mem.read64 (vq p + BitVec.ofNat 64 cn) = BitVec.ofNat 64 xs.length) →
      (∀ b, LArr (W' b).mem a xs) → (xs = [] → a = 0#64) → jc' ≤ (tokStr p).length →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s))
    (hf : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) Lx
        p.O p.Q bb nn tt 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 0#64) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    ∀ (F : Nat) (U : Bool → State) (xs : List Nat) (a : BitVec 64) (i : Nat) (R : Bool → RegFile)
      (ps : Bool → PState) (m : Bool → Memory),
      LH H E C env p s Y vs o ca cn Lx bb nn tt jc W U xs a i F R ps m →
      TReach k (fun b => TokStop (s b))
        (fun b => lst (U b) (R b) (spL p) (BitVec.ofNat 64 (0x1001000 + 0x2964)) (ps b) (m b))
        (Q810D.TokGoalX H E C env p s) := by
  have hw02 : ∀ r : BitVec 5, r.toNat ≤ 2 → (W false).regs.read r = (W true).regs.read r := fun r hr => by
    have : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 := by bv_omega
    rcases this with rfl | rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
    · rw [hx2, hx2]
  have hca4 : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80 :=
    ⟨hca.1, hca.2.1, hca.2.2.1, hca.2.2.2.1⟩
  intro F
  induction F with
  | zero =>
    intro U xs a i R ps m hL
    have := hL.fuel; have := hL.ile; omega
  | succ F0 ih =>
    intro U xs a i R ps m hL
    refine lnum hz hca4 hoN hW hL hf fun v j' R' ps' hd hij hjl hDl hv hX hfr h28 h20 => ?_
    obtain ⟨hcom, hncom⟩ := list_step (F := F0) hd hjl hDl
    have hroom : xs.length < lstore ((tokStr p).drop jc) := by
      rw [hL.st]
      by_cases hcm : tb p j' = 0x2c#8
      · rw [(hcom hcm).2]; omega
      · rw [(hncom hcm).2]; omega
    refine lgrow hz hw02 hL hroom hX hfr h28 h20 (c := j' + 1) fun a' U' R'' ps'' m'' hS => ?_
    refine lput hz hca hoN hW hx0 hx1 hx2 (jc := jc) (F' := F0) hS hjl (fun hcm => ?_) (fun hcm R3 ps3 m3 hL' => ?_)
      (fun hcm W' hV hK h0 hcur hca' hcn harr => ?_)
    · obtain ⟨e1, e2⟩ := hcom hcm
      have hl := tb_lt_of_nz hjl (by rw [hcm]; decide)
      refine ⟨?_, ?_, ?_, by omega, hL.cred⟩
      · rw [hL.spec, e1, map_snoc_list]
      · rw [hL.st, e2]; simp; omega
      · have := hL.fuel; omega
    · exact ih U' (xs ++ [v]) a' (j' + 1) R3 ps3 m3 hL'
    · obtain ⟨e1, -⟩ := hncom hcm
      have hlen : (xs ++ [v]).length = xs.length + 1 := by simp
      refine hs j' (xs ++ [v]) a' W' ?_ (by rw [hlen]; exact hV) hK h0 hcur hca' (by rw [hlen]; exact hcn)
        harr (fun h => absurd h (by simp)) hjl
      rw [hL.spec, e1]; rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLR
/-!
# q850 Task B: the call `bl list` (`0x10038d0`-`0x1003a78`), proved

`vl_call_pf`: `lpro` (prologue, the `:` test) -> `lcol` (`:-`, the empty list) -> `lconst` (the loop's
constants) -> `lloop`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The call `bl list`** from offset `o` (cells `vq + 0x80`, `vq + ca`, `vq + cn`). -/
theorem vl_call_pf (hz : VEnv k H E C env p s Y kind vs j) {o ca cn : Nat} {off : BitVec 64}
    (hdec : decode (word o) = some (.bl off)) (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0)
    (hoff : BitVec.ofNat 64 (0x1001000 + o) + off = 0x10038d0#64) (hnl : NLo o) (hoN : NLo (o + 4))
    (hca : 0x48 ≤ ca ∧ 0x48 ≤ cn ∧ ca + 8 ≤ 0x80 ∧ cn + 8 ≤ 0x80 ∧ (ca + 8 ≤ cn ∨ cn + 8 ≤ ca))
    {Lx : Live} {bb nn tt jc : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx
      p.O p.Q bb nn tt 0 W)
    (hx0 : ∀ b, (W b).regs.read 0#5 = vq p + 0x80#64)
    (hx1 : ∀ b, (W b).regs.read 1#5 = vq p + BitVec.ofNat 64 ca)
    (hx2 : ∀ b, (W b).regs.read 2#5 = vq p + BitVec.ofNat 64 cn)
    (hcur : ∀ b, (W b).mem.read64 (vq p + 0x80#64) = tokAddr p + BitVec.ofNat 64 jc)
    (hjc : jc ≤ (tokStr p).length)
    (hcr : LCred p (lstore ((tokStr p).drop jc)) bb nn tt)
    (hs : ∀ (jc' : Nat) (xs : List Nat) (a : BitVec 64) (W' : Bool → State),
      list ((tokStr p).drop jc) = some (xs, (tokStr p).drop jc') →
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4))
        (Lx ++ lblk a xs.length) p.O p.Q (bb - Q850.Seal.costP (lblk a xs.length))
        (nn - Q850.Seal.costC (lblk a xs.length)) (tt - Q850.Seal.costB (lblk a xs.length)) 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 1#64) →
      (∀ b, (W' b).mem.read64 (vq p + 0x80#64) = tokAddr p + BitVec.ofNat 64 jc') →
      (∀ b, (W' b).mem.read64 (vq p + BitVec.ofNat 64 ca) = a) →
      (∀ b, (W' b).mem.read64 (vq p + BitVec.ofNat 64 cn) = BitVec.ofNat 64 xs.length) →
      (∀ b, LArr (W' b).mem a xs) → (xs = [] → a = 0#64) → jc' ≤ (tokStr p).length →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s))
    (hf : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) Lx
        p.O p.Q bb nn tt 0 W' →
      LKeep p Lx (lcells ca cn) W W' → (∀ b, (W' b).regs.read 0#5 = 0#64) →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  refine lpro hz hdec ho h4 hoff hnl hoN ⟨hca.1, hca.2.1, hca.2.2.1, hca.2.2.2.1⟩ hW hx0 hcur hjc
    (fun hcol R ps m hX hr hk hsv hR h8 => ?_) hf
  refine lcol hz hca hoN hW hx0 hx1 hx2 hjc hcol hX hr hk hsv hR h8 hs hf
    fun hnd R' ps' m' hX' hr' hk' hsv' hR' h20 => ?_
  exact lconst hz hjc hcol hnd hcr hX' hr' hk' hsv' hR' h20 fun R'' hL =>
    lloop hz hca hoN hW hx0 hx1 hx2 hs hf _ _ _ _ _ _ _ _ hL

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLT
/-!
# q850 Task B: libc `free` of a body block from `do_vec`'s frame (`vr_free`, proved)

* `scr_belowV`, `vkeep`: what an allocator call from `do_vec`'s frame (`sp = vq p`) keeps.
* `vr_free_pf`: `bl free` with `x0 = a`, the first body block `lblk a m` (`free(NULL)` when `m = 0`),
  back at `o + 4` under `VAt` with the block's credits given back.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem scr_belowV (hz : VEnv k H E C env p s Y kind vs j) {a : BitVec 64}
    (h : stackBelow p.stackLo (vq p) a) : DrvScratch p a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  simp only [drvStackNeed] at hlo
  unfold DrvScratch stackBelow at *; omega

/-- What an allocator call from `do_vec`'s frame keeps (`L1` the blocks it may touch). -/
theorem vkeep (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L1 L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) (L1 ++ L2) O' Q' bb nn tt c w) (hsp : w.sp = vq p)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive L1 a)
    (hp : HeapCallPost env (p.L ++ (L1 ++ L2)) p.stackLo X X w w') {a : BitVec 64}
    (ha : (env.others a ∧ ¬ InImage a ∧ (vq p).toNat ≤ a.toNat) ∨ InLive L2 a) :
    w'.mem.read8 a = w.mem.read8 a := by
  refine (hp.2.1 a fun h => ?_).2.2
  rcases ha with ⟨ho, hi, hge⟩ | ⟨f, hf, hfa⟩
  · rcases h with h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · have := h.2; rw [hsp] at this; omega
    · exact hi (errno_image h)
    · obtain ⟨e, he, hea⟩ := hX a h
      exact (hr.lx e (List.mem_append_left _ he) a hea).2.1 ho
  · have hlx := hr.lx f (List.mem_append_right _ hf) a hfa
    rcases h with h | h | h | h | h
    · exact h.1 (Q850.Seal.inLive_r (Q850.Seal.inLive_r ⟨f, hf, hfa⟩))
    · exact hlx.2.2 (heapStatic_image h)
    · rw [hsp] at h
      exact hlx.2.1 ((lfv hz).2.1 a (scr_belowV hz h)).1
    · exact hlx.2.2 (errno_image h)
    · exact lblk_disj hz hr (hX a h) f hf hfa

/-- **libc `free` of the first body block** (`free(NULL)` for an empty list), from offset `o`. -/
theorem vr_free_pf (hz : VEnv k H E C env p s Y kind vs j) {o : Nat} {off : BitVec 64}
    (hdec : decode (word o) = some (.bl off)) (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hoff : BitVec.ofNat 64 (0x1001000 + o) + off = freeAddr)
    (hrs : BitVec.ofNat 64 (0x1001000 + o + 4) ∈ returnSites freeAddr)
    {a : BitVec 64} {m : Nat} {L2 : Live} {bb nn tt : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o))
      (lblk a m ++ L2) p.O p.Q bb nn tt 0 W)
    (hx0 : ∀ b, (W b).regs.read 0#5 = a) (ha : m = 0 → a = 0#64)
    (h : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) L2
        p.O p.Q (bb + Q850.Seal.costP (lblk a m)) (nn + Q850.Seal.costC (lblk a m))
        (tt + Q850.Seal.costB (lblk a m)) 0 W' →
      LKeep p L2 (fun _ => False) W W' →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have pW := xpub hW.xi
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hal := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have e0 : W = fun b => lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate
      (W b).mem := funext fun b => by rw [← hW.pc b, ← (hW.r b).sp]; rfl
  have hr0 : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (lblk a m ++ L2) p.O p.Q bb nn tt 0
      (lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate (W b).mem) := fun b => by
    rw [show lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate (W b).mem = W b from
      congrFun e0.symm b]
    exact lr_of_vr (hW.r b)
  rw [e0]
  -- bl free
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 4))
  let R1 : Bool → RegFile := fun b => (W b).regs.write 30#5 r
  have pR1 : Pub R1 := pub_w' pW 30#5 _
  refine lstepP htl o (.bl off) (fun b => (W b).regs) R1 (vq p) (vq p) freeAddr (fun b => (W b).pstate)
    (fun b => (W b).pstate) (fun b => (W b).mem) hdec (by omega) h4 (by simp) rfl (fun _ _ => rfl) hnl
    (by rw [← e0]; exact hW.xi)
    (fun b => by rw [exec_bl]; simp only [lst]; rw [hoff, pc_add4 _ o rfl]) pR1 fun hX1 => ?_
  let T : Bool → State := fun b => lst (W b) (R1 b) (vq p) freeAddr (W b).pstate (W b).mem
  have hT : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (lblk a m ++ L2) p.O p.Q bb nn tt 0 (T b) :=
    fun b => lrT hz (hr0 b)
  have hr0' : ∀ b, (R1 b).read 0#5 = a := fun b => by
    show ((W b).regs.write 30#5 r).read 0#5 = a; rw [rwn _ _ (by decide)]; exact hx0 b
  have hrs' : r ∈ returnSites freeAddr := by
    show BitVec.ofNat 64 (0x1001000 + (o + 4)) ∈ _; rw [← Nat.add_assoc]; exact hrs
  have hrne : r ≠ freeAddr := fun e => by
    have : freeAddr ∉ returnSites freeAddr := by decide
    exact this (e ▸ hrs')
  have hsecL : ∀ L : Live, ∀ x, (drvSec p false).mem x → InLive (p.L ++ L) x ∨ env.others x :=
    fun L x hx => by
      rcases hx with ⟨y, hy, hq'⟩ | h'
      · exact Or.inl (Q850.Seal.inLive_l (hCx y hy x hq'))
      · exact Or.inr (hSc x h').1
  have hstk : ∀ b, StackOk p.stackLo heapStackNeed (T b) := fun b => by
    refine ⟨?_, ?_, fun x hx => lr_rw hz (hT b) (scr_belowV hz hx)⟩
    · show _ ≤ (vq p).toNat
      simp only [heapStackNeed, drvStackNeed] at *; omega
    · show (vq p).toNat ≤ _
      simp only [mainFrameSize] at *; omega
  -- the frame's bytes: `others`, not in the image, at or above `vq p`
  have hfr : ∀ c, c < 0xf0 → env.others (vq p + BitVec.ofNat 64 c) ∧ ¬ InImage (vq p + BitVec.ofNat 64 c) ∧
      (vq p).toNat ≤ (vq p + BitVec.ofNat 64 c).toNat := fun c hc => by
    have h1 := hSc _ (scr_vq hlo 0 c (by omega))
    rw [show vq p + BitVec.ofNat 64 0 = vq p from by simp] at h1
    refine ⟨h1.1, h1.2, ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
    simp only [mainFrameSize] at h48
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have fin : ∀ U : Bool → State, XI (drvSec p false) U →
      (∀ b, HeapCallPost env (p.L ++ (lblk a m ++ L2)) p.stackLo (InRange a (8 * lcap m))
        (InRange a (8 * lcap m)) (T b) (U b) ∧
        H env (p.L ++ L2) p.R (bb + Q850.Seal.costP (lblk a m)) (nn + Q850.Seal.costC (lblk a m))
          (tt + Q850.Seal.costB (lblk a m)) (U b)) →
      (∀ b, EnvKept (T b) (U b)) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
    intro U hXU hp hek
    have hab := fun b => (hp b).1.1
    have hXb : ∀ x, InRange a (8 * lcap m) x → InLive (lblk a m) x := fun x hx => by
      by_cases hm : m = 0
      · subst hm; simp [lcap_zero, InRange] at hx; omega
      · exact ⟨(a, 8 * lcap m), by simp [lblk, hm], hx⟩
    have hk : ∀ b x, (env.others x ∧ ¬ InImage x ∧ (vq p).toNat ≤ x.toNat) ∨ InLive L2 x →
        (U b).mem.read8 x = (W b).mem.read8 x := fun b x hx => vkeep hz (hT b) rfl hXb (hp b).1 hx
    have hsp : ∀ b, (U b).sp = vq p := fun b => (hab b).2.2.1
    have hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i :=
      fun b i h1 h2 => by
        rw [(hab b).2.2.2.1 i h1 h2]
        show ((W b).regs.write 30#5 r).read i = _
        exact rwn _ _ (fun e => by subst e; simp at h2)
    have hfr8 : ∀ b c, c < 0xf0 → (U b).mem.read8 (vq p + BitVec.ofNat 64 c) =
        (W b).mem.read8 (vq p + BitVec.ofNat 64 c) := fun b c hc => hk b _ (Or.inl (hfr c hc))
    have hfr64 : ∀ b (c : Nat), c + 8 ≤ 0xf0 →
        (U b).mem.read64 (vq p + BitVec.ofNat 64 c) = (W b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
      fun b c h1 => read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 (c + i))
        (fun x ⟨i, hi, ea⟩ => ea ▸ hfr8 b (c + i) (by omega)) _
        (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
    refine h U ⟨hXU, fun b => ?_, fun b => ?_, vsaved_frame hW.sv fun b c h1 h2 => hfr64 b c h2,
      fun b => ?_, fun b => ?_, fun b => (hcs b 29#5 (by decide) (by decide)).trans (hW.x29 b)⟩
      ⟨hcs, fun b c h1 _ => hfr8 b c h1, fun b x hx => hk b x (Or.inr hx)⟩
    · rw [(hab b).2.1]; show ((W b).regs.write 30#5 r).read 30#5 = _; rw [rws, Nat.add_assoc]
    · refine vr_of_lr (lr_call hz (hT b) hO' (fun x hx => scr_belowV hz hx)
        (fun x hx => Q850.Seal.inLive_l (hXb x hx)) (hp b).1 (hp b).2
        (fun e he => (hT b).lx e (List.mem_append_right _ he)) (hek b)) (hsp b)
    · rw [← hW.slotv b]
      simp only [mainFrameSize] at h48
      have hs1 : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by rw [BitVec.toNat_add]; simp; omega
      refine read64_congr (P := slot p) (fun x hx => hk b x (Or.inl ?_)) _ (fun i hi => by
        have hs2 : (p.sp + 0x70#64 + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
          rw [BitVec.toNat_add, hs1]; simp; omega
        unfold slot InRange; rw [hs1, hs2]; omega)
      rcases lp_facts hz (Lx := []) (ca := 0) (cn := 0) (Or.inr (Or.inr hx)) with h1 | ⟨e, he, -⟩
      · exact ⟨h1.1, h1.2.1, by omega⟩
      · simp at he
    · rw [← hW.kindm b]
      exact read32_congr (P := fun x => ∃ i, i < 4 ∧ x = vq p + BitVec.ofNat 64 (68 + i))
        (fun x ⟨i, hi, ea⟩ => ea ▸ hfr8 b (68 + i) (by omega)) _
        (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
  by_cases hm : m = 0
  · have ha0 : a = 0#64 := ha hm
    subst hm
    have hL : lblk a 0 = [] := by simp [lblk]
    have hc0 : Q850.Seal.costP (lblk a 0) = 0 ∧ Q850.Seal.costC (lblk a 0) = 0 ∧
        Q850.Seal.costB (lblk a 0) = 0 := by simp [hL, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB]
    refine xfree_null hz.hH htl env (p.L ++ (lblk a 0 ++ L2)) p.R bb nn tt p.stackLo hX1
      (afterClosed_drvSec p) (fun _ => rfl) (fun _ => vq_al hal hsp0) r (fun b => rws _ _ _) hrs' hrne
      (fun b => (hr0' b).trans ha0) (fun b => (hT b).inv) (hsecL _) hstk
      (fun b x hx => (hSc x (scr_belowV hz hx)).1) (fun x hx => Or.inr (scr_belowV hz hx)) ?_
    intro U hXU hp hek
    refine fin U hXU (fun b => ⟨gr_post_mono (hp b).1 fun x hx => hx.elim, ?_⟩) (fun b => (hek b).1)
    have := (hp b).2
    rw [hL, List.nil_append] at this
    rw [hc0.1, hc0.2.1, hc0.2.2]
    simpa using this
  · obtain ⟨hL, hcP, hcC, hcB⟩ := lblk_cost a m hm
    refine xfree hz.hH htl env (p.L ++ (lblk a m ++ L2)) p.R bb nn tt p.L.length p.stackLo
      (a, 8 * lcap m) hX1 (afterClosed_drvSec p) (fun _ => rfl) (fun _ => vq_al hal hsp0) r
      (fun b => rws _ _ _) hrs' hrne (by rw [hL]; simp [blockAt]) hr0'
      (fun x hx hs' => ?_) (fun b => (hT b).inv) (hsecL _) hstk
      (fun b x hx => (hSc x (scr_belowV hz hx)).1) (fun x hx => Or.inr (scr_belowV hz hx)) ?_
    · have hb := (hr0 false).lx (a, 8 * lcap m) (by rw [hL]; simp) x hx
      rcases hs' with ⟨y, hy, hq'⟩ | h'
      · exact hb.1 (hCx y hy x hq')
      · exact hb.2.1 (hSc x h').1
    intro U hXU hp hek
    refine fin U hXU (fun b => ⟨(hp b).1, ?_⟩) (fun b => (hek b).1)
    have h2 := (hp b).2
    rw [hL, ← List.append_assoc, show p.L ++ [(a, 8 * lcap m)] = p.L ++ [(a, 8 * lcap m)] from rfl,
      show p.L ++ [(a, 8 * lcap m)] ++ L2 = p.L ++ [(a, 8 * lcap m)] ++ L2 from rfl, eraseIdx_mid] at h2
    rw [hcP, hcC, hcB]
    exact h2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecR0a
/-!
# q850 Task B: facts at any body state and `TokPostM` after the body (`vtpm`)

* `vsq`, `vsq_live`: the slot's public entry and its context object.
* `vfr` (as Seal's `bfr`): the frame since the token's entry, permissions, thread pointer, stdin.
* `vglob` (as Seal's `b_glob`): the driver's globals kept.
* `vnext`: the token's public result after the body (blocks `N` of the queue's first use, queue
  `Q2`, credits `bb nn tt`, index `i'`, `c` bytes of standard input read).
* `vtpm` (as Seal's `tpm_fin`): `TokPostM` at `vnext` from `LR` at `N`, `p.O ++ N`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The slot's public entry. -/
theorem vsq (hz : VEnv k H E C env p s Y kind vs j) :
    ∃ y, p.slots[vs.getD 0 0]? = some (some y) ∧ y ∈ p.ctxs ∧ Q850.Seal.sq p (vs.getD 0 0) = y.q := by
  have h := hz.hF.sok.2
  unfold entB at h
  split at h
  · rename_i y hy
    refine ⟨y, hy, ?_, by unfold Q850.Seal.sq; rw [hy]⟩
    unfold DrvArgs.ctxs
    exact List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? hy, rfl⟩
  · exact absurd h (by decide)

theorem vsq_live (hz : VEnv k H E C env p s Y kind vs j) (b : Bool) :
    ∀ a, CtxObj (Q850.Seal.sq p (vs.getD 0 0)) a → InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨y, -, hy, hq⟩ := vsq hz
  rw [hq]
  exact fun a ha => ctxObj_live hz.hH (tokEntry_drvMem hz.he b) hy ha

/-- The frame since the token's entry. -/
theorem vfr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) :
    MemFrame (fun a => slot p a ∨ Q850.Seal.BFp env p (Q850.Seal.sq p si) a) (s b) w ∧
    PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) (s b) w ∧
    w.tpidrEl0 = (s b).tpidrEl0 ∧ w.os.fs.stdin = (s b).os.fs.stdin := by
  have hw := hz.hF.w
  have hos : (Y b).os = (s b).os := hw.os b
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, by rw [hr.stdin, hos]⟩
  · have h1 := hr.mf a (fun h => ha (Or.inr h))
    have h2 := hw.fr b a (fun h => by
      rcases h with h | h | h
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  · have h1 := hr.pk a ha
    have h2 := hw.pv b a
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · rw [hr.ek.1]; exact hw.tp b

/-- The driver's globals at a body state. -/
theorem vglob (hz : VEnv k H E C env p s Y kind vs j) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx O' Q' bb nn tt c w) :
    ∀ a, KeptImg a → w.mem.read8 a = (s b).mem.read8 a := by
  intro a ha
  have hd := tokEntry_drvMem hz.he b
  have hn := Q850.Seal.bfp_not hz.hH hd (vsq_live hz b)
  refine ((vfr hz hr).1 a ?_).2.2
  rintro (h | h)
  · have h48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hl := slot_mainLocals h48 h
    have := (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inl (locals_frame h48 hl))).1
    exact env.others_offImage a this ha.1
  · exact hn.2.1 a ha h

/-- `DrvBlocks` does not read the credits `b`, `n`, `t`. -/
theorem drvBlocks_bnt {q : DrvArgs} (bb nn tt : Nat) (h : DrvBlocks q) :
    DrvBlocks { q with b := bb, n := nn, t := tt } := h

/-- **`TokPostM` after the body**, for any `F` with the body state's memory, OS state and thread
pointer at `main`'s stack pointer. -/
theorem vtpm (hz : VEnv k H E C env p s Y kind vs j) {N : Live} {Q2 : List (BitVec 32)}
    {bb nn tt c i' : Nat} (hne : ∀ e ∈ N, 0 < e.2)
    (hcrd : p.b + drvUsedPhys p ≤ bb + drvUsedPhys (vnext p N Q2 bb nn tt c i') ∧
      p.n + drvUsedCount p ≤ nn + drvUsedCount (vnext p N Q2 bb nn tt c i') ∧
      p.t + drvUsedBytes p ≤ tt + drvUsedBytes (vnext p N Q2 bb nn tt c i'))
    {b : Bool} {w F : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) N (p.O ++ N) Q2 bb nn tt c w)
    (hFm : F.mem = w.mem) (hFtp : F.tpidrEl0 = w.tpidrEl0) (hFos : F.os = w.os)
    (hFsp : F.sp = p.sp) (hFst : F.status = .Running) (hFdit : F.dit = true) :
    TokPostM H E env p (vnext p N Q2 bb nn tt c i') (s b) F := by
  have hd := tokEntry_drvMem hz.he b
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp0 : (s b).sp = p.sp := hd.2.1
  obtain ⟨y, -, hyc, hq⟩ := vsq hz
  have hn := Q850.Seal.bfp_not hz.hH hd (vsq_live hz b)
  obtain ⟨hmf, hpk, htp, hstd⟩ := vfr hz hr
  have hos : (Y b).os = (s b).os := hz.hF.w.os b
  have hOL := (lfv hz).2.2.2
  have hLo := (lfv hz).1
  -- the allocator and queue at `F`
  have hHF : ∀ G : State, G.mem = w.mem → G.os.brk = w.os.brk → G.os.brkStart = w.os.brkStart →
      G.os.physMemAvail = w.os.physMemAvail → G.tpidrEl0 = w.tpidrEl0 →
      H env (p.L ++ N) p.R bb nn tt G := fun G hm h1 h2 h3 h4 =>
    hz.hH.frame env _ _ _ _ _ w G hr.inv ⟨fun a => by rw [hm]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [hm], h1, h2, h3, h4⟩
  have hEF : ∀ G : State, G.mem = w.mem → G.tpidrEl0 = w.tpidrEl0 → E env (p.O ++ N) Q2 G :=
    fun G hm h4 => hz.hE.frame env _ _ w G hr.einv ⟨fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩, h4⟩
  -- the blocks
  have hpw := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  -- (via `drvBlocks_bnt`: unifying `bb` with `errNext`'s `p.b - …` directly costs the kernel ~70 s)
  have hB' : DrvBlocks { p with L := p.L ++ N, b := bb, n := nn, t := tt, O := p.O ++ N, Q := Q2 } :=
    drvBlocks_bnt bb nn tt
      (Q850.Seal.drvBlocks_next (Q' := Q2) hd.2.2.2.2.1 hpw hne (fun e he a ha => (hr.lx e he a ha).1))
  -- memory since the entry
  have kF : ∀ a, ¬ (slot p a ∨ Q850.Seal.BFp env p (Q850.Seal.sq p (vs.getD 0 0)) a) →
      F.mem.read8 a = (s b).mem.read8 a :=
    fun a ha => by rw [hFm]; exact (hmf a ha).2.2
  let F' : State := { F with os := { F.os with fs := (s b).os.fs } }
  have hDM := drvMem_genCtx hz.hH hd hyc (p.L ++ N) (p.O ++ N) bb nn tt Q2
    (hHF F' hFm (by show F.os.brk = _; rw [hFos]) (by show F.os.brkStart = _; rw [hFos])
      (by show F.os.physMemAvail = _; rw [hFos]) hFtp)
    (hEF F' hFm hFtp) hB' hFst (hFsp.trans hsp0.symm)
    (fun a ha => by
      show F.mem.perm a = _ ∧ F.mem.vmMeta a = _
      rw [hFm]
      rcases ha with ha | ha | ha
      · exact hpk a (Or.inl ha)
      · exact hpk a (Or.inr (Or.inl ha))
      · exact hpk a (Or.inr (Or.inr ha.1)))
    (fun a ho hns => kF a (fun h => by
      rcases h with h | h
      · exact hns (Or.inl (slot_mainFrame h48 h))
      · exact hn.1 a ho (fun h' => hns (Or.inr h')) h))
    (fun a ha => by show F.mem.read8 a = _; rw [hFm]; exact vglob hz hr a ha)
    (fun a hL hO hc => kF a (fun h => by
      rcases h with h | h
      · exact (hLo a hL).1 (hreg a (Or.inl (slot_mainFrame h48 h))).1
      · exact hn.2.2.1 a hL hO (by rw [hq]; exact hc) h))
    rfl (hFtp.trans htp)
  obtain ⟨-, -, -, -, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    -, -, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hDM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dIn, dOut, -⟩ := hd
  refine ⟨⟨fun a ha => ?_, hFtp.trans htp, ?_, ?_, ?_, fun fd h0 _ => ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, hFdit.trans (tokEntry_drvAt hz.he b).2.1.symm, Or.inl rfl,
    hcrd.1, hcrd.2.1, hcrd.2.2,
    ⟨hFst, hFsp, hHF F hFm (by rw [hFos]) (by rw [hFos]) (by rw [hFos]) hFtp, hEF F hFm hFtp, dB, dPre,
      dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb, ?_, ?_, dReg, dAo, dDis, dExit, dAl,
      dLo, dHi⟩⟩
  · -- the frame
    rw [hFm]
    refine (hmf a fun h => ha ?_)
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (slot_mainLocals h48 h))))
    · rcases h with h | h | h | h | h | h | h
      · exact Or.inl ⟨h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (hLo a (hOL a h))
      · exact Or.inl (hLo a (vsq_live hz b a h).1)
  · rw [hFos, hr.osk.1, hos]
  · rw [hFos, hr.entries, hos]
  · rw [hFos, hstd]
  · rw [hFos, hr.fds fd h0, hos]
  · rw [hFos, hr.osk.2.1, hos]
  · rw [hFos, hr.osk.2.2.1, hos]
  · rw [hFos, hr.osk.2.2.2.1, hos]
  · rw [hFos, hr.osk.2.2.2.2, hos]
  · -- standard input's descriptor
    obtain ⟨e, he1, he2⟩ := hr.fd0
    obtain ⟨e0, h1, h2, h3, h4⟩ := dIn
    rw [hos, h1] at he1
    cases he1
    exact ⟨{ e with offset := p.pos + c }, by rw [hFos]; exact he2, h2, h3, rfl⟩
  · rw [hFos, hr.fds 1#64 (by decide), hos]; exact dOut

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecR0
/-!
# q850 Task B: `do_vec`'s epilogue under `VAt` (`vepi`) and `return 0` after the lists (`vr_ret0_pf`)

```
1002e7c ldp  x20, x19, [sp, #0xe0]
...
1002e90 ldp  x29, x30, [sp, #0x90]
1002e94 add  sp, sp, #0xf0
1002e98 ret
```
* `vepi`: from `VAt` at `0x1002e7c` to the flat pair at `vRetAddr` with `epiRegs`, `sp = p.sp`,
  memory unchanged, under `XI`.
* `vret_of`: `VRet` at that pair for `p' = vnext p N Q2 bb nn tt c i'`, given the outcome.
* `vr_ret0_pf`: `vr_ret0` (VecLBlue's statement).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The epilogue under `VAt`.** -/
theorem vepi (hz : VEnv k H E C env p s Y kind vs j) {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State} {Q : (Bool → State) → Prop}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) 0x1002e7c#64 Lx O' Q' bb nn tt c W)
    (h : XI (drvSec p false) (vEpiS s W p) → TReach k (fun b => TokStop (s b)) (vEpiS s W p) Q) :
    TReach k (fun b => TokStop (s b)) W Q := by
  have htl := Q786.tokLike_tokStop s
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hs : ∀ i : BitVec 5, 18 < i.toNat → (s false).regs.read i = (s true).regs.read i :=
    fun i hi => hz.he.2.2.2.2.2.1 i (by simp [drvSec]; omega)
  have e0 : W = fun b => lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + 0x1e7c)) (W b).pstate
      (W b).mem := funext fun b => by
    rw [show BitVec.ofNat 64 (0x1001000 + 0x1e7c) = 0x1002e7c#64 from rfl, ← hW.pc b, ← (hW.r b).sp]; rfl
  have hX0 : XI (drvSec p false) (fun b => lst (W b) (W b).regs (vq p)
      (BitVec.ofNat 64 (0x1001000 + 0x1e7c)) (W b).pstate (W b).mem) := by rw [← e0]; exact hW.xi
  have hrw : ∀ b (off : Nat), off + 8 ≤ 0xf0 → RwN (W b).mem (vq p + BitVec.ofNat 64 off) 8 :=
    fun b off ho i hi => by
      have := (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo off i (by omega))).1
      exact this
  have hrw8 : ∀ b (off : Nat), off + 16 ≤ 0xf0 → RwN (W b).mem (vq p + BitVec.ofNat 64 off + 8#64) 8 :=
    fun b off ho => by rw [q_add8]; exact hrw b (off + 8) (by omega)
  have r8 : ∀ b (off : Nat), (W b).mem.read64 (vq p + BitVec.ofNat 64 off + 8#64) =
      (W b).mem.read64 (vq p + BitVec.ofNat 64 (off + 8)) := fun b off => by rw [q_add8]
  rw [e0]
  refine lldp htl 0x1e7c 20#5 19#5 (BitVec.ofNat 64 0xe0) (fun b => (W b).regs) (vq p) (fun b => (W b).pstate)
    (fun b => (W b).mem) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX0 hal (fun b => hrw b 0xe0 (by omega))
    (fun b => hrw8 b 0xe0 (by omega)) (fun b => hW.sv.me0 b) (fun b => (r8 b 0xe0).trans (hW.sv.me8 b))
    fun hX1 => ?_
  refine lldp htl (0x1e7c + 4) 22#5 21#5 (BitVec.ofNat 64 0xd0) _ (vq p) (fun b => (W b).pstate)
    (fun b => (W b).mem) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX1 hal (fun b => hrw b 0xd0 (by omega))
    (fun b => hrw8 b 0xd0 (by omega)) (fun b => hW.sv.md0 b) (fun b => (r8 b 0xd0).trans (hW.sv.md8 b))
    fun hX2 => ?_
  refine lldp htl (0x1e7c + 4 + 4) 24#5 23#5 (BitVec.ofNat 64 0xc0) _ (vq p) (fun b => (W b).pstate)
    (fun b => (W b).mem) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX2 hal (fun b => hrw b 0xc0 (by omega))
    (fun b => hrw8 b 0xc0 (by omega)) (fun b => hW.sv.mc0 b) (fun b => (r8 b 0xc0).trans (hW.sv.mc8 b))
    fun hX3 => ?_
  refine lldp htl (0x1e7c + 4 + 4 + 4) 26#5 25#5 (BitVec.ofNat 64 0xb0) _ (vq p) (fun b => (W b).pstate)
    (fun b => (W b).mem) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    (hs _ (by decide)) (hs _ (by decide)) rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX3 hal (fun b => hrw b 0xb0 (by omega))
    (fun b => hrw8 b 0xb0 (by omega)) (fun b => hW.sv.mb0 b) (fun b => (r8 b 0xb0).trans (hW.sv.mb8 b))
    fun hX4 => ?_
  refine lldp htl (0x1e7c + 4 + 4 + 4 + 4) 28#5 27#5 (BitVec.ofNat 64 0xa0) _ (vq p)
    (fun b => (W b).pstate) (fun b => (W b).mem) (fun b => (s b).regs.read 28#5) (fun _ => tokAddr p)
    (hs _ (by decide)) rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX4 hal (fun b => hrw b 0xa0 (by omega))
    (fun b => hrw8 b 0xa0 (by omega)) (fun b => hW.sv.ma0 b) (fun b => (r8 b 0xa0).trans (hW.sv.ma8 b))
    fun hX5 => ?_
  refine lldp htl (0x1e7c + 4 + 4 + 4 + 4 + 4) 29#5 30#5 (BitVec.ofNat 64 0x90) _ (vq p)
    (fun b => (W b).pstate) (fun b => (W b).mem) (fun b => (s b).regs.read 29#5) (fun _ => vRetAddr)
    (hs _ (by decide)) rfl rfl (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) rfl rfl hX5 hal (fun b => hrw b 0x90 (by omega))
    (fun b => hrw8 b 0x90 (by omega)) (fun b => hW.sv.m90 b) (fun b => (r8 b 0x90).trans (hW.sv.m98 b))
    fun hX6 => ?_
  -- add sp, sp, #0xf0
  let Rf : Bool → RegFile := fun b => epiRegs (s b) (tokAddr p) (W b).regs
  have pRf : Pub Rf := xpub hX6
  refine lstepP htl (0x1e7c + 4 + 4 + 4 + 4 + 4 + 4) (.addSubImm .W64 .ADD .sp .sp 0xf0#12 false) Rf Rf
    (vq p) p.sp (BitVec.ofNat 64 (0x1001000 + (0x1e7c + 4 + 4 + 4 + 4 + 4 + 4 + 4)))
    (fun b => (W b).pstate) (fun b => (W b).pstate) (fun b => (W b).mem) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX6
    (fun b => by
      rw [exec_addsp]; simp only [lst]
      have e : vq p + (0xf0#12 : BitVec 12).setWidth 64 = p.sp := by
        rw [show (0xf0#12 : BitVec 12).setWidth 64 = 0xf0#64 by rfl]
        unfold vq
        rw [BitVec.sub_add_cancel]
      rw [e, pc_add4 _ _ rfl]) pRf fun hX7 => ?_
  -- ret
  refine lstepP htl (0x1e7c + 4 + 4 + 4 + 4 + 4 + 4 + 4) (.ret (.gpr 30#5)) Rf Rf p.sp p.sp
    vRetAddr (fun b => (W b).pstate) (fun b => (W b).pstate) (fun b => (W b).mem) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hX7
    (fun b => by rw [exec_ret]; simp only [lst]; rw [epiRegs_30]) pRf fun hX8 => ?_
  exact h hX8

/-- `VRet` at the pair after the epilogue, for `p' = vnext p N Q2 bb nn tt c i'`. -/
theorem vret_of (hz : VEnv k H E C env p s Y kind vs j) {N : Live} {Q2 : List (BitVec 32)}
    {bb nn tt c i' : Nat} {W : Bool → State}
    (hX : XI (drvSec p false) (vEpiS s W p))
    (hr : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) N (p.O ++ N) Q2 bb nn tt c (W b))
    (hsl : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hne : ∀ e ∈ N, 0 < e.2)
    (hcrd : p.b + drvUsedPhys p ≤ bb + drvUsedPhys (vnext p N Q2 bb nn tt c i') ∧
      p.n + drvUsedCount p ≤ nn + drvUsedCount (vnext p N Q2 bb nn tt c i') ∧
      p.t + drvUsedBytes p ≤ tt + drvUsedBytes (vnext p N Q2 bb nn tt c i'))
    (hout : VOut C env p (vnext p N Q2 bb nn tt c i') s (vEpiS s W p)) :
    VRet H E C env p s (vEpiS s W p) (vnext p N Q2 bb nn tt c i') := by
  have hd := tokEntry_drvMem hz.he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 :=
    (hd false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hX.good, hX.il, fun _ => rfl, fun b i h1 h2 h27 => epiRegs_cs _ _ _ i h1 h2 h27, hsl,
    fun b => ?_, hX.low, fun b => vtpm hz hne hcrd (hr b) rfl rfl rfl rfl (hX.good b).2.1 (hX.good b).2.2,
    hout⟩
  -- argc
  have hreg := (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn := Q850.Seal.bfp_not hz.hH (hd b) (vsq_live hz b)
  show readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1
  rw [← (tokEntry_drvAt hz.he b).2.2.2.2.2.2.2.2.2.1]
  refine readLe_congr fun j hj => ((vfr hz (hr b)).1 _ ?_).2.2
  have e : (p.sp + 0x78#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x78 + j := by
    simp only [mainFrameSize] at h48
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
  have hMF : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢; rw [e]; omega
  rintro (h | h)
  · unfold slot InRange at h
    rw [e, toNat_add_ofNat _ _ (by simp only [mainFrameSize] at h48; omega)] at h
    omega
  · exact hn.1 _ (hreg _ (Or.inl hMF)).1 (mainFrame_not_scratch hMF) h

theorem used_nil (p : DrvArgs) (bb nn tt : Nat) :
    drvUsedPhys (vnext p [] p.Q bb nn tt 0 p.i) = drvUsedPhys p ∧
    drvUsedCount (vnext p [] p.Q bb nn tt 0 p.i) = drvUsedCount p ∧
    drvUsedBytes (vnext p [] p.Q bb nn tt 0 p.i) = drvUsedBytes p := by
  simp [vnext, drvUsedPhys, drvUsedCount, drvUsedBytes, DrvArgs.tableBlock, DrvArgs.ctxs]

/-- **`vr_ret0`**: `return 0` from `0x1002e7c` with no body block left. -/
theorem vr_ret0_pf (hz : VEnv k H E C env p s Y kind vs j) {bb nn tt : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) 0x1002e7c#64 [] p.O p.Q bb nn tt 0 W)
    (hb : p.b ≤ bb ∧ p.n ≤ nn ∧ p.t ≤ tt) (h0 : ∀ b, (W b).regs.read 0#5 = 0#64) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  refine vepi hz hW fun hX => hz.hret _ (vnext p [] p.Q bb nn tt 0 p.i) ?_
  have hu := used_nil p bb nn tt
  refine vret_of hz hX (fun b => by rw [List.append_nil]; exact lr_of_vr (hW.r b)) hW.slotv
    (fun e he => by simp at he) ⟨by omega, by omega, by omega⟩ (Or.inl ⟨fun b => ?_, rfl⟩)
  show (epiRegs (s b) (tokAddr p) (W b).regs).read 0#5 = 0#64
  rw [epiRegs_lo _ _ _ _ (by decide)]; exact h0 b

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPS
/-!
# q850 Task B: the specification side (`vparse_eq`, `vparse_pf`) and the lists' credits (`vl_cred_pf`)

* `vBody kind r`: `parseTok`'s branch for `sealv:`/`openv:`/`openvd:` followed by `r`; `parse_v`.
* `vparse_eq`: from `VF`'s fields, `parseTok p.tok` is the two lists and the in-place tail after
  the cursor `j`; `vparse_pf` (VecRBlue's `vparse`).
* `lstore_list` (`lstore` = the parsed list's length), `lstore_le` (at most the commas + 1),
  `tok_split` (the token's requests begin with the two lists' growth), `vl_cred_pf` (VecLBlue's
  `vl_cred`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem vlit_facts {p : DrvArgs} {kind : Nat} (hk : kind ≤ 2) (hpre : VPre p kind) :
    ∃ r, tokStr p = vlit kind ++ r := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · exact tokStr_pre (lit := litSealv) rfl (by decide) hpre
  · exact tokStr_pre (lit := litOpenv) rfl (by decide) hpre
  · exact tokStr_pre (lit := litOpenvd) rfl (by decide) hpre

theorem parse_v {p : DrvArgs} {kind : Nat} {r : Bytes} (hk : kind ≤ 2) (h : tokStr p = vlit kind ++ r) :
    parseTok p.tok = vBody kind r := by
  have h' : p.tok.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = vlit kind ++ r := h
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · unfold parseTok; rw [h']; rfl
  · unfold parseTok; rw [h']; rfl
  · unfold parseTok; rw [h']; rfl

theorem drop_vlit {kind : Nat} (hk : kind ≤ 2) (r : Bytes) :
    (vlit kind ++ r).drop (kwLen kind) = ascii ':' :: r := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem len3 {vs : List Nat} (h : vs.length = 3) : vs = [vs.getD 0 0, vs.getD 1 0, vs.getD 2 0] := by
  match vs, h with
  | [_, _, _], _ => rfl

theorem len2 {vs : List Nat} (h : vs.length = 2) : vs = [vs.getD 0 0, vs.getD 1 0] := by
  match vs, h with
  | [_, _], _ => rfl

theorem vbody_eq {kind : Nat} (hk : kind ≤ 2) {vs : List Nat} {r rest : Bytes}
    (hf : fields (nFields kind) (ascii ':' :: r) = some (vs, rest)) :
    vBody kind r = vRest kind vs rest := by
  have hl := fields_len _ _ _ _ hf
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · have hf' : fields 3 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len3 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl
  · have hf' : fields 2 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len2 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl
  · have hf' : fields 3 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len3 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl

/-- **The parsed token**, from the fields. -/
theorem vparse_eq {p : DrvArgs} {kind : Nat} {vs : List Nat} {j : Nat} (hk : kind ≤ 2) (hpre : VPre p kind)
    (hspec : fields (nFields kind) ((tokStr p).drop (kwLen kind)) = some (vs, (tokStr p).drop j)) :
    parseTok p.tok = vRest kind vs ((tokStr p).drop j) := by
  obtain ⟨r, hr⟩ := vlit_facts hk hpre
  rw [parse_v hk hr]
  rw [hr, drop_vlit hk] at hspec
  rw [← hr] at hspec
  exact vbody_eq hk hspec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-! ## `lstore` -/

theorem lstoreRest_listRest : ∀ (f : Nat) (s : Bytes) (xs : List Nat) (r : Bytes),
    listRest f s = some (xs, r) → lstoreRest f s = xs.length
  | 0, s, xs, r, h => by simp [listRest] at h
  | f + 1, s, xs, r, h => by
    unfold listRest at h
    unfold lstoreRest
    rcases hn : num maxLen s with _ | ⟨v, _ | ⟨b, bs⟩⟩
    · rw [hn] at h; cases h
    · rw [hn] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · rw [hn] at h
      simp only at h ⊢
      by_cases hb : b = ascii ','
      · rw [if_pos hb] at h; rw [if_pos hb]
        rcases hl : listRest f bs with _ | ⟨vs', r'⟩
        · rw [hl] at h; cases h
        · rw [hl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [lstoreRest_listRest f bs vs' r' hl]; rfl
      · rw [if_neg hb] at h; rw [if_neg hb]
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl

theorem lstore_list {s : Bytes} {xs : List Nat} {r : Bytes} (h : list s = some (xs, r)) :
    lstore s = xs.length := by
  match s, h with
  | [], h => simp [list] at h
  | [b], h => simp [list] at h
  | b :: c :: cs, h =>
    simp only [list] at h
    simp only [lstore]
    split at h
    · rename_i hb
      split at h
      · rename_i hc
        rw [if_neg (fun h' => h'.2 hc)]
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
          · cases h
      · rename_i hc
        rw [if_pos ⟨hb, hc⟩]
        exact lstoreRest_listRest _ _ _ _ h
    · cases h

theorem commas_append (a b : Bytes) : commas (a ++ b) = commas a + commas b := by
  simp [commas, List.filter_append]

theorem digits_suffix (m : Nat) : ∀ (s : Bytes) (x : Nat) (any : Bool) (x' : Nat) (a' : Bool) (r : Bytes),
    digits m x any s = some (x', a', r) → ∃ pre, s = pre ++ r
  | [], x, any, x', a', r, h => by
    simp only [digits, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [← h.2.2]; rfl⟩
  | b :: bs, x, any, x', a', r, h => by
    unfold digits at h
    split at h
    · split at h
      · cases h
      · obtain ⟨pre, hp⟩ := digits_suffix m bs _ _ x' a' r h
        exact ⟨b :: pre, by rw [hp]; rfl⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], by rw [← h.2.2]; rfl⟩

theorem num_suffix {m : Nat} {s : Bytes} {x : Nat} {r : Bytes} (h : num m s = some (x, r)) :
    ∃ pre, s = pre ++ r := by
  unfold num at h
  split at h
  · rename_i x0 hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact digits_suffix m s 0 false _ _ _ hd
  · rename_i x0 b bs hd
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact digits_suffix m s 0 false _ _ _ hd
    · cases h
  · cases h

theorem lstoreRest_le : ∀ (f : Nat) (s : Bytes), lstoreRest f s ≤ commas s + 1
  | 0, s => by simp [lstoreRest]
  | f + 1, s => by
    unfold lstoreRest
    rcases hn : num maxLen s with _ | ⟨v, _ | ⟨b, bs⟩⟩
    · simp
    · simp
    · simp only
      obtain ⟨pre, hp⟩ := num_suffix hn
      have hc : commas s = commas pre + commas (b :: bs) := by rw [hp, commas_append]
      split
      · rename_i hb
        have := lstoreRest_le f bs
        have e : commas (b :: bs) = commas bs + 1 := by
          simp [commas, List.filter_cons, hb]
        omega
      · omega

theorem lstore_le (s : Bytes) : lstore s ≤ commas s + 1 := by
  match s with
  | [] => simp [lstore]
  | [b] => simp [lstore]
  | b :: c :: cs =>
    simp only [lstore]
    split
    · have := lstoreRest_le (cs.length + 2) (c :: cs)
      have e : commas (b :: c :: cs) = commas [b] + commas (c :: cs) := commas_append [b] (c :: cs)
      omega
    · omega

theorem commas_drop_tok (p : DrvArgs) (j : Nat) :
    commas ((tokStr p).drop j) ≤ (p.tok.filter (· = ascii ',')).length := by
  unfold commas tokStr
  exact ((List.drop_sublist j _).trans (List.takeWhile_prefix _).sublist).filter _ |>.length_le

/-! ## The lists' credits -/

theorem vtok_reqs {kind : Nat} (hk : kind ≤ 2) (vs a i : List Nat) (ip : Bool) :
    ∃ rest, parsedReqs (vtok kind vs a i ip) = growReqs 8 a.length ++ growReqs 8 i.length ++ rest := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · exact ⟨vtail (vs.getD 1 0) a i ip ++ [oReq (vs.getD 2 0)], by
      simp [vtok, parsedReqs, parsedReqs.vecReqs, vtail]⟩
  · exact ⟨vtail (vs.getD 1 0) a i ip ++ (if 16 < i.length then [oReq (24 * i.length)] else []), by
      simp [vtok, parsedReqs, parsedReqs.vecReqs, vtail]⟩
  · exact ⟨vtail (vs.getD 1 0) a i ip ++ [oReq (vs.getD 2 0)], by
      simp [vtok, parsedReqs, parsedReqs.vecReqs, vtail]⟩

theorem pre2 (A B rest : List Req) :
    reqsPhys A + reqsPhys B ≤ reqsPhys (A ++ B ++ rest) ∧
    reqsCount A + reqsCount B ≤ reqsCount (A ++ B ++ rest) ∧
    reqsBytes A + reqsBytes B ≤ reqsBytes (A ++ B ++ rest) ∧
    ∀ r ∈ A ++ B, r ∈ A ++ B ++ rest := by
  refine ⟨?_, ?_, ?_, fun r hr => List.mem_append_left _ hr⟩ <;>
    simp [reqsPhys, reqsCount, reqsBytes, List.map_append, List.sum_append]

/-- The token's requests begin with the growth of two lists of sizes `X`, `Y` covering `list`'s
stores. -/
theorem tok_split (hz : VEnv k H E C env p s Y kind vs j) {j1 : Nat} {ads : List Nat} :
    ∃ X Y' rest, tokReqs p.tok = growReqs 8 X ++ growReqs 8 Y' ++ rest ∧ lstore ((tokStr p).drop j) ≤ X ∧
      (list ((tokStr p).drop j) = some (ads, (tokStr p).drop j1) →
        ads.length ≤ X ∧ lstore ((tokStr p).drop j1) ≤ Y') := by
  have he := vparse_eq hz.hF.kle hz.hF.pre hz.hF.spec
  unfold tokReqs
  rcases hP : parseTok p.tok with _ | tok
  · simp only
    refine ⟨_, _, [], by rw [List.append_nil], ?_, fun h => ⟨?_, ?_⟩⟩
    · exact Nat.le_trans (lstore_le _) (Nat.add_le_add_right (commas_drop_tok p j) 1)
    · rw [← lstore_list h]
      exact Nat.le_trans (lstore_le _) (Nat.add_le_add_right (commas_drop_tok p j) 1)
    · exact Nat.le_trans (lstore_le _) (Nat.add_le_add_right (commas_drop_tok p j1) 1)
  · rw [hP] at he
    simp only
    unfold vRest at he
    rcases h1 : list ((tokStr p).drop j) with _ | ⟨ads0, r1⟩
    · rw [h1] at he; cases he
    rw [h1] at he
    simp only [Option.bind_some] at he
    rcases h2 : list r1 with _ | ⟨ios0, r2⟩
    · rw [h2] at he; cases he
    rw [h2] at he
    simp only [Option.bind_some] at he
    rcases h3 : inplaceTail r2 with _ | ip
    · rw [h3] at he; cases he
    rw [h3] at he
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    obtain ⟨rest, hr⟩ := vtok_reqs hz.hF.kle vs ads0 ios0 ip
    refine ⟨_, _, rest, hr, Nat.le_of_eq (lstore_list h1), fun h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, e⟩ := h
    rw [← e]
    exact ⟨Nat.le_refl _, Nat.le_of_eq (lstore_list h2)⟩

theorem lblk_le (a : BitVec 64) {A X : Nat} (h : A ≤ X) :
    Q850.Seal.costP (lblk a A) ≤ reqsPhys (growReqs 8 X) ∧
    Q850.Seal.costC (lblk a A) ≤ reqsCount (growReqs 8 X) ∧
    Q850.Seal.costB (lblk a A) ≤ reqsBytes (growReqs 8 X) := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp [lblk, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB]
  have hm : lcap A ∈ capsUpTo X := (caps_prefix h).subset (lcap_mem hA)
  have hl : lblk a A = [(a, 8 * lcap A)] := by simp [lblk, show A ≠ 0 by omega]
  rw [hl]
  refine ⟨?_, ?_, ?_⟩
  · rw [gr_phys]
    simpa [Q850.Seal.costP] using mem_le_sum (List.mem_map_of_mem (f := fun c => mallocPhysCost (8 * c)) hm)
  · have h1 := gr_count X
    have hne : capsUpTo X ≠ [] := fun e => by rw [e] at hm; simp at hm
    rw [if_neg hne] at h1
    have : 1 ≤ (capsUpTo X).length := by
      cases e : capsUpTo X with
      | nil => exact absurd e hne
      | cons _ _ => simp
    simp [Q850.Seal.costC, mapCountCost]; omega
  · rw [gr_bytes]
    simpa [Q850.Seal.costB] using mem_le_sum (List.mem_map_of_mem (f := fun c => mapByteCost (8 * c)) hm)

/-- **`vl_cred`**: the credits of the two lists (malformed or not). -/
theorem vl_cred_pf (hz : VEnv k H E C env p s Y kind vs j) {j1 : Nat} {ads : List Nat} {adl : BitVec 64} :
    LCred p (lstore ((tokStr p).drop j)) p.b p.n p.t ∧
    (list ((tokStr p).drop j) = some (ads, (tokStr p).drop j1) →
      LCred p (lstore ((tokStr p).drop j1)) (p.b - Q850.Seal.costP (lblk adl ads.length))
        (p.n - Q850.Seal.costC (lblk adl ads.length)) (p.t - Q850.Seal.costB (lblk adl ads.length))) := by
  obtain ⟨X, Y', rest, hr, hX, hY⟩ := tok_split hz (j1 := j1) (ads := ads)
  have hpr := hz.he.2.2.2.2.1 false
  obtain ⟨-, hnP, hnC, hnB, -, hsz, -⟩ := hpr
  have tP : reqsPhys (tokReqs p.tok) ≤ p.b := by
    refine Nat.le_trans ?_ hnP
    simp [drvNeedPhys, drvReqs, reqsPhys, List.map_append, List.sum_append]; omega
  have tC : reqsCount (tokReqs p.tok) ≤ p.n := by
    refine Nat.le_trans ?_ hnC
    simp [drvNeedCount, drvReqs, reqsCount, List.map_append, List.sum_append]; omega
  have tB : reqsBytes (tokReqs p.tok) ≤ p.t := by
    refine Nat.le_trans ?_ hnB
    simp [drvNeedBytes, drvReqs, reqsBytes, List.map_append, List.sum_append]; omega
  have tS : ∀ r ∈ tokReqs p.tok, r.size ≤ p.R := fun r h => hsz r (by
    unfold drvReqs; exact List.mem_append_right _ h)
  obtain ⟨q1, q2, q3, q4⟩ := pre2 (growReqs 8 X) (growReqs 8 Y') rest
  rw [← hr] at q1 q2 q3 q4
  have sX : ∀ r ∈ growReqs 8 X, r.size ≤ p.R := fun r h => tS r (q4 r (List.mem_append_left _ h))
  have sY : ∀ r ∈ growReqs 8 Y', r.size ≤ p.R := fun r h => tS r (q4 r (List.mem_append_right _ h))
  refine ⟨lcred_mono ⟨by omega, by omega, by omega, sX⟩ hX, fun h => ?_⟩
  obtain ⟨hA, hl⟩ := hY h
  obtain ⟨c1, c2, c3⟩ := lblk_le adl hA
  exact lcred_mono ⟨by omega, by omega, by omega, sY⟩ hl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLGlue
/-!
# q850 Task B: `vr_list1` from the pieces (`vr_enter`, `vastepR`, `vl_call_pf`, `vr_ret0`)

```
10030d4 sub x0, x29, #0x10        ; &cur
10030d8 sub x1, x29, #0x18        ; &adl
10030dc sub x2, x29, #0x20        ; &nad
10030e0 bl  list
10030e4 cbz w0, 0x1002e7c         ; return 0
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vat_pc {si : Nat} {S : Secrets} {pc pc' : BitVec 64} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : pc = pc') :
    VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c W := h ▸ hW

theorem vat_lx {si : Nat} {S : Secrets} {pc : BitVec 64} {Lx Lx' O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : Lx = Lx') :
    VAt H E C env p si kind s Y S pc Lx' O' Q' bb nn tt c W := h ▸ hW

/-- A write to a secret register keeps the public registers equal. -/
theorem pub_write {S : Secrets} {T : Bool → State} (hX : XI S T) (d : BitVec 5) (hd : S.regs d)
    (v : Bool → BitVec 64) :
    ∀ i, ¬ S.regs i → ((T false).regs.write d (v false)).read i = ((T true).regs.write d (v true)).read i :=
  fun i hi => by
    have hne : i ≠ d := fun e => hi (e ▸ hd)
    rw [rwn _ _ hne, rwn _ _ hne]
    exact hX.low.1 i hi

theorem drvSec_r0 : (drvSec p false).regs 0#5 := by simp [drvSec]
theorem drvSec_r1 : (drvSec p false).regs 1#5 := by simp [drvSec]
theorem drvSec_r2 : (drvSec p false).regs 2#5 := by simp [drvSec]

theorem x29_sub (x : BitVec 64) (a b : Nat) (h : a + b = 0x90) (hb : b < 0x1000) :
    x + 0x90#64 - (BitVec.ofNat 12 b).zeroExtend 64 = x + BitVec.ofNat 64 a := by
  have e : (BitVec.ofNat 12 b).zeroExtend 64 = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [e, show (0x90#64 : BitVec 64) = BitVec.ofNat 64 a + BitVec.ofNat 64 b by
    rw [← BitVec.ofNat_add, h]]
  rw [← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem lsts_nil (a : BitVec 64) (xs : List Nat) : lsts a 0#64 xs [] = lblk a xs.length := by
  simp [lsts, lblk]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecL2
/-!
# q850 Task B: the second `list` (`vr_list2_pf`) and `VAt` helpers

* `vat_regs`: `VAt` after a register-only change (XI given, `x29` kept).
* `valdr`: `ldur xd, [x29, #off]` (`d ≤ 18`) of a frame word known in both runs under `VAt`.
* `larr_keepL`: a list array survives a change keeping its block's bytes.
* `vr_list2_pf`: `0x10030e8`-`0x10030f8` (`list(&cur, &iol, &nio)`); failure `0x1003134`: load `adl`,
  `free(adl)`, `b 0x1002e78`, `mov w0, wzr`, `vr_ret0_pf`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `VAt` after a register/`pc`/flags change. -/
theorem vat_regs (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {pc : BitVec 64}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (ps : Bool → PState) (hX : XI S (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }))
    (h29 : ∀ b, (Rf b).read 29#5 = (T b).regs.read 29#5) :
    VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c
      (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) := by
  refine ⟨hX, fun b => rfl, fun b => ?_, ⟨hW.sv.m90, hW.sv.m98, hW.sv.ma0, hW.sv.ma8, hW.sv.mb0,
    hW.sv.mb8, hW.sv.mc0, hW.sv.mc8, hW.sv.md0, hW.sv.md8, hW.sv.me0, hW.sv.me8⟩, hW.slotv, hW.kindm,
    fun b => (h29 b).trans (hW.x29 b)⟩
  have r := hW.r b
  exact ⟨r.sp, hz.hH.frame env _ _ _ _ _ (T b) _ r.inv
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ (T b) _ r.einv ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩, r.lx, r.mf, r.pk, r.ek,
    fun x hx c hc => hz.hC.frame env _ _ (T b) _ (r.ck x hx c hc) (fun _ _ => ⟨rfl, rfl, rfl⟩),
    r.stdin, r.entries, r.fds, r.fd0, r.cle, r.osk⟩

/-- `ldur xd, [x29, #off]` of the frame word at `vq + cc`, known in both runs. -/
theorem valdr (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (d : BitVec 5) (off : BitVec 64) (cc : Nat) (v : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) (.UnscaledOffset (.gpr 29#5) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hd18 : d.toNat ≤ 18) (hoff : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 cc) (hcc : cc + 8 ≤ 0xf0)
    (hW : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hv : ∀ b, (T b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v)
    (h : VAt H E C env p si kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o) + 4#64) Lx O' Q'
        bb nn tt c (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64, pstate := (T b).pstate }) →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64, pstate := (T b).pstate }) Q) :
    TReach k St T Q := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have hea : ∀ b, evalAddrMode (T b) (.UnscaledOffset (.gpr 29#5) off) = (vq p + BitVec.ofNat 64 cc, none) :=
    fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [hW.x29 b, x29_off cc off hoff]
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + o)) o .W64 .X64 d (.UnscaledOffset (.gpr 29#5) off)
    (vq p + BitVec.ofNat 64 cc) (fun _ => v) hdec rfl ho h4 hd hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]) hea
    (fun b => canRead_of 8 _ fun i hi =>
      isReadable_of_rw (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo cc i (by omega))).1)
    (fun b => by simp only [ldVal, Mem.readSized]; exact hv b) ?_
  have hX := xi_regs' hW.xi (fun b => (T b).regs.write d v) (BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (fun i hi => by
      have hid : i ≠ d := fun e => hi (by subst e; simp [drvSec]; omega)
      rw [rwn _ _ hid, rwn _ _ hid]; exact hW.xi.low.1 i hi)
  exact h (vat_regs hz hW _ _ _ hX (fun b => rwn _ _ (fun e => by subst e; simp at hd18)))

/-- A list array survives a change keeping its block's bytes. -/
theorem larr_keepL (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {a : BitVec 64} {xs : List Nat}
    (hr : LR H E C env p si (s b) (Y b) ([] ++ lblk a xs.length) O' Q' bb nn tt c w)
    {m : Memory} (hk : ∀ x, InLive (lblk a xs.length) x → m.read8 x = w.mem.read8 x)
    (hA : LArr w.mem a xs) : LArr m a xs := by
  by_cases hn : xs.length = 0
  · intro i hi; omega
  refine larr_move (fun q hq => ?_) hA
  have hl := lcap_le (k := xs.length) (by omega)
  have hb := lblk_byte hz hr hn (q := 0) (i := q) (by omega)
  have e : a + BitVec.ofNat 64 0 + BitVec.ofNat 64 q = a + BitVec.ofNat 64 q := by simp
  rw [e] at hb
  exact hk _ ⟨(a, 8 * lcap xs.length), by simp [lblk, hn], hb.2.1⟩

theorem lsts_cost (adl iol : BitVec 64) (ads ios : List Nat) (x : Nat) :
    x - Q850.Seal.costP (lblk adl ads.length) - Q850.Seal.costP (lblk iol ios.length) =
      x - Q850.Seal.costP (lsts adl iol ads ios) ∧
    x - Q850.Seal.costC (lblk adl ads.length) - Q850.Seal.costC (lblk iol ios.length) =
      x - Q850.Seal.costC (lsts adl iol ads ios) ∧
    x - Q850.Seal.costB (lblk adl ads.length) - Q850.Seal.costB (lblk iol ios.length) =
      x - Q850.Seal.costB (lsts adl iol ads ios) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [lsts, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, List.map_append, List.sum_append,
      Nat.sub_sub]

/-- **The second `list`** (`0x10030e8`-`0x10030f8`; failure: `free(adl)` at `0x1003134`). -/
theorem vr_list2_pf_q850v_oai (hz : VEnv k H E C env p s Y kind vs j) {j1 : Nat} {ads : List Nat}
    {adl : BitVec 64} {W : Bool → State}
    (hW : VL H E C env p s Y kind vs 0x10030e8#64 j1 ads [] adl 0#64 W)
    (hl1 : list ((tokStr p).drop j) = some (ads, (tokStr p).drop j1))
    (h : ∀ j2 ios iol V, VL H E C env p s Y kind vs 0x10030fc#64 j2 ads ios adl iol V →
      list ((tokStr p).drop j1) = some (ios, (tokStr p).drop j2) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hV0 := hW.va
  rw [lsts_nil] at hV0
  have hV0' := vat_pc hV0 (pc' := BitVec.ofNat 64 (0x1001000 + 0x20e8)) rfl
  -- sub x0, x29, #0x10
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((W b).regs.read 29#5 - (0x010#12).zeroExtend 64)
  refine vastepR hz htl 0x20e8 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 0x010#12 false) R1
    (BitVec.ofNat 64 (0x1001000 + 0x20e8) + 4#64) (fun b => (W b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hV0'
    (fun b => by rw [exec_subi96 _ _ _ _ rfl rfl, hV0'.pc b])
    (pub_write hV0'.xi 0#5 drvSec_r0 (fun b => (W b).regs.read 29#5 - (0x010#12).zeroExtend 64))
    (fun hf => absurd trivial hf) (fun b => rwn _ _ (by decide))
    fun hV1 => ?_
  -- sub x1, x29, #0x28
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read 29#5 - (0x028#12).zeroExtend 64)
  refine vastepR hz htl (0x20e8 + 4) (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 0x028#12 false) R2
    (BitVec.ofNat 64 (0x1001000 + (0x20e8 + 4)) + 4#64) (fun b => (W b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) (vat_pc hV1 rfl)
    (fun b => by rw [exec_subi96 _ _ _ _ rfl rfl]; rfl)
    (pub_write hV1.xi 1#5 drvSec_r1 (fun b => (R1 b).read 29#5 - (0x028#12).zeroExtend 64))
    (fun hf => absurd trivial hf) (fun b => rwn _ _ (by decide))
    fun hV2 => ?_
  -- sub x2, x29, #0x30
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read 29#5 - (0x030#12).zeroExtend 64)
  refine vastepR hz htl (0x20e8 + 4 + 4) (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 29#5) 0x030#12 false) R3
    (BitVec.ofNat 64 (0x1001000 + (0x20e8 + 4 + 4)) + 4#64) (fun b => (W b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) (vat_pc hV2 rfl)
    (fun b => by rw [exec_subi96 _ _ _ _ rfl rfl]; rfl)
    (pub_write hV2.xi 2#5 drvSec_r2 (fun b => (R2 b).read 29#5 - (0x030#12).zeroExtend 64))
    (fun hf => absurd trivial hf) (fun b => rwn _ _ (by decide))
    fun hV3 => ?_
  have r3 : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → (R3 b).read i = (W b).regs.read i :=
    fun b i h0 h1 h2 => by rw [rwn _ _ h2, rwn _ _ h1, rwn _ _ h0]
  have x29W : ∀ b, (W b).regs.read 29#5 = vq p + 0x90#64 := fun b => hW.va.x29 b
  have e29 : ∀ b, (R2 b).read 29#5 = vq p + 0x90#64 := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact x29W b
  have e29' : ∀ b, (R1 b).read 29#5 = vq p + 0x90#64 := fun b => by
    rw [rwn _ _ (by decide)]; exact x29W b
  have hcr := (vl_cred_pf hz (j1 := j1) (ads := ads) (adl := adl)).2 hl1
  -- bl list
  refine vl_call_pf hz (o := 0x20f4) (ca := 0x68) (cn := 0x60) rfl (by decide) (by decide) (by decide)
    (nlo_ok (by decide) (by decide)) (nlo_ok (by decide) (by decide)) (by omega) (vat_pc hV3 rfl)
    (fun b => by
      show (R3 b).read 0#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws, x29W b]
      exact x29_sub _ 0x80 0x10 (by omega) (by omega))
    (fun b => by
      show (R3 b).read 1#5 = _
      rw [rwn _ _ (by decide), rws, e29' b]
      exact x29_sub _ 0x68 0x28 (by omega) (by omega))
    (fun b => by
      show (R3 b).read 2#5 = _
      rw [rws, e29 b]
      exact x29_sub _ 0x60 0x30 (by omega) (by omega))
    (fun b => hW.cur b) hW.jle hcr ?_ ?_
  · -- success: cbz w0 not taken
    intro jc' xs a W' hlist hVA hK h01 hcur' hca' hcn' harr ha0 hjle
    have hT : ∀ b, ((W' b).readReg .W32 (.gpr 0#5) == 0#64) = false := fun b => by
      simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
        show ((0#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
      rw [h01 b]; decide
    refine vastepR hz htl 0x20f8 (.cbz .W32 false (.gpr 0#5) 0x3c#64) (fun b => (W' b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x20f8) + 4#64) (fun b => (W' b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hVA
      (fun b => by rw [Q786.exec_cbz32, hT b, hVA.pc b]; rfl)
      (fun i hi => hVA.xi.low.1 i hi) (fun hf => absurd trivial hf) (fun b => rfl) fun hV' => ?_
    have eP := (lsts_cost adl a ads xs p.b).1
    have eC := (lsts_cost adl a ads xs p.n).2.1
    have eB := (lsts_cost adl a ads xs p.t).2.2
    have hV'' := vat_pc hV' (pc' := 0x10030fc#64) rfl
    rw [eP, eC, eB] at hV''
    have hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (W' b).regs.read i = (W b).regs.read i :=
      fun b i h1 h2 => by
        rw [hK.cs b i h1 h2]
        show (R3 b).read i = _
        exact r3 b i (fun e => by subst e; simp at h1) (fun e => by subst e; simp at h1)
          (fun e => by subst e; simp at h1)
    refine h jc' xs a _ ⟨hV'', ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b i hi => ?_⟩, hcur', fun b => ?_, fun b => ?_, hca', hcn', fun b => ?_, harr,
      hW.a0, ha0, hjle⟩ hlist
    · rw [show (W' b).regs.read 19#5 = _ from hcs b 19#5 (by decide) (by decide)]; exact hW.rg.x19 b
    · rw [show (W' b).regs.read 20#5 = _ from hcs b 20#5 (by decide) (by decide)]; exact hW.rg.x20 b
    · rw [show (W' b).regs.read 21#5 = _ from hcs b 21#5 (by decide) (by decide)]; exact hW.rg.x21 b
    · rw [show (W' b).regs.read 22#5 = _ from hcs b 22#5 (by decide) (by decide)]; exact hW.rg.x22 b
    · rw [show (W' b).regs.read 24#5 = _ from hcs b 24#5 (by decide) (by decide)]; exact hW.rg.x24 b
    · have hr : 19 ≤ i.toNat ∧ i.toNat ≤ 29 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      rw [show (W' b).regs.read i = _ from hcs b i hr.1 hr.2]; exact hW.rg.cs b i hi
    · show (W' b).mem.read64 _ = _
      rw [lk64 hK b 0x78 (by omega) (fun i hi => by unfold lcells; omega)]; exact hW.m78 b
    · show (W' b).mem.read64 _ = _
      rw [lk64 hK b 0x70 (by omega) (fun i hi => by unfold lcells; omega)]; exact hW.m70 b
    · have hr0 := lr_of_vr (hW.va.r b)
      rw [lsts_nil, ← List.nil_append (lblk adl ads.length)] at hr0
      exact larr_keepL hz hr0 (fun x hx => hK.lx b x hx) (hW.arrA b)
  · -- failure: cbz w0 taken; free(adl), return 0
    intro W' hVA hK h00
    have hT : ∀ b, ((W' b).readReg .W32 (.gpr 0#5) == 0#64) = true := fun b => by
      simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
        show ((0#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
      rw [h00 b]; decide
    refine vastepR hz htl 0x20f8 (.cbz .W32 false (.gpr 0#5) 0x3c#64) (fun b => (W' b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2134)) (fun b => (W' b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) hVA
      (fun b => by rw [Q786.exec_cbz32, hT b, hVA.pc b]; rfl)
      (fun i hi => hVA.xi.low.1 i hi) (fun hf => absurd trivial hf) (fun b => rfl) fun hV1 => ?_
    -- ldur x0, [x29, #-24]
    refine valdr hz htl 0x2134 0#5 0xffffffffffffffe8#64 0x78 adl rfl (by decide) (by decide)
      (nlo_ok (by decide) (by decide)) rfl (by decide) (by decide) (by omega) hV1 (fun b => ?_) fun hV2 => ?_
    · show (W' b).mem.read64 _ = _
      rw [lk64 hK b 0x78 (by omega) (fun i hi => by unfold lcells; omega)]; exact hW.m78 b
    -- bl free
    have hV2' := vat_lx (vat_pc hV2 (pc' := BitVec.ofNat 64 (0x1001000 + 0x2138)) rfl)
      (List.append_nil (lblk adl ads.length)).symm
    refine vr_free_pf hz (o := 0x2138) rfl (by decide) (by decide) (nlo_ok (by decide) (by decide))
      (by decide) (by decide) hV2' (fun b => rws _ _ _)
      (fun hn => hW.a0 (List.length_eq_zero_iff.1 hn)) fun W3 hV3 _ => ?_
    -- b 0x1002e78
    refine vastepR hz htl 0x213c (.b 0xfffffffffffffd3c#64) (fun b => (W3 b).regs) 0x1002e78#64
      (fun b => (W3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (nlo_ok (by decide) (by decide)) (vat_pc hV3 rfl)
      (fun b => by rw [Q786.exec_b, hV3.pc b]; rfl)
      (fun i hi => hV3.xi.low.1 i hi) (fun hf => absurd trivial hf) (fun b => rfl) fun hV4 => ?_
    -- mov w0, wzr
    refine vastepR hz htl 0x1e78 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
      (fun b => (W3 b).regs.write 0#5 0#64) 0x1002e7c#64 (fun b => (W3 b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (nlo_ok (by decide) (by decide)) (vat_pc hV4 rfl)
      (fun b => by rw [Q796.exec_movwzr _ _ rfl]; rfl)
      (pub_write hV4.xi 0#5 drvSec_r0 (fun _ => 0#64)) (fun hf => absurd trivial hf)
      (fun b => rwn _ _ (by decide)) fun hV5 => ?_
    exact vr_ret0_pf hz hV5 ⟨by omega, by omega, by omega⟩ (fun b => rws _ _ _)

end Q850.Vec
end

theorem solution : type_of% @Q850.Vec.vr_list2_pf_q850v_oai := @Q850.Vec.vr_list2_pf_q850v_oai
