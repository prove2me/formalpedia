-- Prove2me | solution 1 for XQ791.GSeal.Asm1.gkeySeg_xclr
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T16:47:18.336941+00:00
-- url     : https://prove2.me/submissions/8b98156d-b35a-4da0-8e30-0e7d4b27d52b

import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk

section
-- module Solutions.XClr.XQ789.Compose
/-!
# M13, M14 (and M16's method calls): `ApiPost` from the callees' posts, session-13 bundles (q789)

Port of q780's `Solutions/Q780/Compose.lean` to the shared environment. The glue's run, entered at
`s₀` with `ApiPre`, is its own instructions and leaf calls (bytes change only in its write set `GW`:
the stack below the entry `sp`, the outputs and the cells; no mapping, no OS state, no thread
pointer: `Quiet`), with at most one `ERR_put_error` (`ErrCallPost` and the `EnvKept` of its
`CtCallOut`). q780 needed three repair hypotheses (C: the put keeps its own blocks' mappings,
D: `errno` in `others`, E: `others` off `libc`). Here none: the session-13 bundles give them.
Results: `apiPost_quiet`, `apiPost_put` (with `ObjKept`), `errCallPre_of`, and `envKept` of both
paths.
-/

open Arm64 ChachaPolyCt

namespace XQ789

/-! ## Layout facts -/

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InThreadDesc, InErrno, InVmlock, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

/-! ## Quiet segments -/

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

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

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Compose
/-!
# q771: composing an inner call, and the missing clause

`CtCall` gives a run of the callee to its own first return `CallStop t`. A caller entered at `s₀`
needs the same states to be no `CallStop s₀`. `CtCall` says nothing about the callee's intermediate
states, so this does not follow from `XClr.HeapLF`. `Below prog t` is the clause that is missing: the
callee never raises `sp` above its entry value before it returns. With it, an inner call composes
(`call_compose`) whenever the caller has a non-empty frame.
-/

open Arm64 ChachaPolyCt

namespace XQ789

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running hs)) hs (ih h2)

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace XQ789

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

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


end XQ789

/-! ## The environment (`EnvOk`) along a frame -/

/-- `vmlock` lies in the image. -/
theorem inImage_of_inVmlock {a : BitVec 64} (h : InVmlock a) : InImage a := by
  simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at h ⊢
  omega

/-- `EnvOk` transfers to a state with the same thread pointer, that keeps the image's writable
bytes read-write and the bytes of `vmlock`. -/
theorem envOk_of {s s' : State} (h : EnvOk s) (tp : s'.tpidrEl0 = s.tpidrEl0)
    (rw : ∀ a, InWritableImage a → IsRw s.mem a → IsRw s'.mem a)
    (vm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' :=
  ⟨tp.trans h.1, fun a ha => rw a ha (h.2.1 a ha), fun a ha => (vm a ha).trans (h.2.2 a ha)⟩
end

section
-- module Solutions.XClr.XQ789.Fw.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace XQ789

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

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil h hm hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-! ## Loads and stores -/

theorem stepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) h hm
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Nest
/-!
# q782: both conjuncts of `CtCallOut` from runs to `NStop`

A call proof gives, for two admissible entry states, runs to `NStop` (the stop of `StaysNested`)
that end at the call's return. Then the `CtRun` conjunct holds (the runs are runs to `CallStop`),
and so does `StaysNested` (take both entry states equal; by determinism the run to `CallStop` is
that run).
-/

open Arm64 ChachaPolyCt

namespace XQ789

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

/-- An inner call's run that stays nested (from `StaysNested`), then the caller's run from its
return: one run of the caller to `NStop`, the caller having a non-empty frame. -/
theorem nstop_compose {prog : Program} {s₀ t u v : State} {a b : List Effect}
    (h1 : RunTo prog (NStop t) t u a) (hframe : t.sp.toNat < s₀.sp.toNat)
    (h2 : RunTo prog (NStop s₀) u v b) : RunTo prog (NStop s₀) t v (a ++ b) := by
  refine runTo_compose h1 (fun w hw hr hs => ?_) h2
  unfold NStop at hs hw
  apply hw
  rcases hs with (⟨-, -, hsp⟩ | ⟨c, h⟩ | ⟨c, h⟩) | hlt | hm
  · exact Or.inr (Or.inl (by rw [hsp]; exact hframe))
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr hm)

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Call
/-!
# q784: a whole inner call inside the lockstep runs

`Q771.Reach` (since q784) relates the two runs' traces by `ctTraceEquiv`, so a callee that meets a
`CtCallOut` contract can be stepped over in one go: both runs enter it at the same public
parameter, and continue from its two stop states, which agree outside the callee's output secrets.
-/

open Arm64 ChachaPolyCt

namespace XQ789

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

/-- q789: `Q784.reach_call` for the session-13 `CtCallOut` (`EnvOk` at entry, `EnvKept` at the
stop). -/
theorem reach_call {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (S b).pc = entry) (hrun : ∀ b, (S b).status = .Running)
    (hil : ∀ b, ImageLoaded (S b)) (hnot : ∀ b, ¬ CallStop (S b) (S b))
    (hpre : ∀ b, EnvOk (S b) ∧ (S b).dit = true ∧ (S b).sp.toNat % 16 = 0 ∧
      (S b).regs.read 30 ∈ returnSites entry ∧ Pre p (S b))
    (hlow : LowEq (secIn p) (S false) (S true))
    (hframe : ∀ b, (S b).sp.toNat < (s₀ b).sp.toNat)
    (hpostRun : ∀ b w s', Post p w (S b) s' → s'.status = .Running)
    (h : ∀ (T : Bool → State) (w : W), (∀ b, CallStop (S b) (T b)) → (∀ b, ImageLoaded (T b)) →
      LowEq (secOut p w (S false) (T false)) (T false) (T true) →
      (∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ Post p w (S b) (T b)) →
      Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  intro _
  have run : ∀ b, ∃ t a, RunTo (kernelProgram k) (CallStop (S b)) (S b) t a := by
    intro b
    have := (hc.1 p (S b) (S b) (hpc b) (hrun b) (hil b) (hil b) (hnot b) (hnot b) (hpre b)
      (hpre b) (lowEq_refl _ _)).1
    exact runTo_of_reaches this
  obtain ⟨t1, a1, r1⟩ := run false
  obtain ⟨t2, a2, r2⟩ := run true
  obtain ⟨heq, il1, il2, w, hlw, hp1, hp2⟩ :=
    (hc.1 p (S false) (S true) (hpc false) (hrun false) (hil false) (hil true) (hnot false)
      (hnot true) (hpre false) (hpre true) hlow).2 t1 t2 a1 a2 r1 r2
  obtain ⟨T, hT⟩ : ∃ T : Bool → State, T = fun b => bif b then t2 else t1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Bool → List Effect, A = fun b => bif b then a2 else a1 := ⟨_, rfl⟩
  have rT : ∀ b, RunTo (kernelProgram k) (CallStop (S b)) (S b) (T b) (A b) := by
    intro b; cases b
    · rw [hT, hA]; exact r1
    · rw [hT, hA]; exact r2
  have pT : ∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ Post p w (S b) (T b) := by
    intro b; cases b
    · rw [hT]; exact hp1
    · rw [hT]; exact hp2
  have cT : ∀ b, CallStop (S b) (T b) := fun b => runTo_stop (rT b)
  have spT : ∀ b, (T b).sp = (S b).sp := by
    intro b
    rcases cT b with ⟨-, -, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
    · exact e
    · rw [hpostRun b w _ (pT b).2.2] at e; cases e
    · rw [hpostRun b w _ (pT b).2.2] at e; cases e
  have ilT : ∀ b, ImageLoaded (T b) := by
    intro b; cases b
    · rw [hT]; exact il1
    · rw [hT]; exact il2
  have lT : LowEq (secOut p w (S false) (T false)) (T false) (T true) := by
    rw [hT]; exact hlw
  obtain ⟨tr, S', hr, hcs, he, hq⟩ := h T w cT ilT lT pT
    (fun b => by rw [spT b]; exact Nat.le_of_lt (hframe b))
  have nest : ∀ b, RunTo (kernelProgram k) (NStop (S b)) (S b) (T b) (A b) := by
    intro b
    exact (hc.2 p (S b) (hpc b) (hrun b) (hil b) (hnot b) (hpre b)) _ _ (rT b)
  refine ⟨fun b => A b ++ tr b, S', fun b => nstop_compose (nest b) (hframe b) (hr b), hcs, ?_, hq⟩
  have e1 : A false = a1 := by rw [hA]; rfl
  have e2 : A true = a2 := by rw [hA]; rfl
  show ctTraceEquiv (A false ++ tr false) (A true ++ tr true)
  rw [e1, e2]
  exact ctTraceEquiv_append heq he

end XQ789
end

section
-- module Solutions.XClr.XQ789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2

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

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw (hx i hi)

theorem vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · exact vmMeta_write8_ne m a x v e

theorem Wrote.w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩

theorem Wrote.next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : InSet A a n) (h : RwN m a n) (hi : i < n) (v : BitVec 8) :
    Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  w.trans (Wrote.w8 v (ha i hi) (w.isRw (h i hi)))

theorem Wrote.w64 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _

/-- A further 8-byte write inside `A` at writable bytes. -/
theorem Wrote.then64 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 64)
    (w : Wrote A m m') (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m'.write64 a v) :=
  w.trans (Wrote.w64 v ha (w.rwN h))

/-- `EnvOk` transfers along writes off the image that keep the thread pointer. -/
theorem Wrote.envOk {A : BitVec 64 → Prop} {s s' : State} (w : Wrote A s.mem s'.mem)
    (hA : ∀ x, A x → ¬ InImage x) (tp : s'.tpidrEl0 = s.tpidrEl0) (h : EnvOk s) : EnvOk s' :=
  envOk_of h tp (fun _ _ hx => w.isRw hx)
    (fun a ha => w.rd a (fun h' => hA a h' (inImage_of_inVmlock ha)))

/-- Every frozen segment of the image lies inside the static image. -/
theorem frozen_inImage : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
    InImage (r.start + BitVec.ofNat 64 i) := by
  intro r hr hfr i hi
  unfold scriptImg at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have go : ∀ (s : BitVec 64) (n : Nat), 0x1000000 ≤ s.toNat → s.toNat + n ≤ 0x1012000 → i < n →
      InImage (s + BitVec.ofNat 64 i) := by
    intro s n h1 h2 h3
    unfold InImage InRange
    rw [toNat_add_of s i (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [len_fileBytes] at hi
    exact go 0x1000000#64 _ (by decide) (by decide) hi
  · simp only [len_fileBytes] at hi
    exact go 0x1001000#64 _ (by decide) (by decide) hi
  · simp [Perm.frozen] at hfr
  · simp [Perm.frozen] at hfr

theorem metaReadable_wrote {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') (x : BitVec 64)
    (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  have hp := w.perm x
  have hv := w.vm x
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-- The image stays loaded under writes off the image. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x) : ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    exact ⟨(w.perm _).trans a, metaReadable_wrote w _ b,
      (w.rd _ (fun ha => hA _ ha (frozen_inImage r hr hfr i hi))).trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, metaReadable_wrote w _ b, (w.rd _ fun ha => hA _ ha ?_).trans c⟩
    have hi' : i < 0x68 := hi
    unfold InImage InRange
    rw [toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    simp only [gotAddr, BitVec.toNat_ofNat]
    omega

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Code m' := by
  intro i hi
  obtain ⟨h1, h2⟩ := hc i hi
  refine ⟨(w.perm _).trans h1, (w.rd _ fun ha => hA _ ha ?_).trans h2⟩
  unfold InImage InRange
  rw [toNat_add_of _ i (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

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

/-! ## Instructions -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- `add xd, sp, #imm` (`mov x29, sp` with `imm = 0`). -/
theorem exec_addfromsp (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add, hd]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_add]

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

/-! ## Frame slots -/

theorem aligned_of (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 0xf#64 == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem and64_facts (x : BitVec 64) :
    (x &&& 0xffffffffffffffc0#64).toNat % 64 = 0 ∧ (x &&& 0xffffffffffffffc0#64).toNat ≤ x.toNat ∧
      x.toNat < (x &&& 0xffffffffffffffc0#64).toNat + 64 := by
  have e : x &&& 0xffffffffffffffc0#64 = (x >>> 6) <<< 6 := by
    have hm : ∀ i, i < 64 → (0xffffffffffffffc0#64 : BitVec 64).getLsbD i = decide (6 ≤ i) := by
      decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 6
    · simp [h]
    · simp only [h, decide_false, Bool.not_false, Bool.and_true, hi, decide_true, Bool.true_and]
      rw [show 6 + (i - 6) = i by omega]
      have : 6 ≤ i := by omega
      simp [this]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  simp only [Nat.reducePow]
  omega

end XQ789.SealErr
end

section
-- module Solutions.XClr.XQ789.SealErrPre
/-!
# q789 seal error path: from the wrapper's entry to the static's `cmp x4, x25`

Both runs execute the wrapper `aead_chacha20_poly1305_sealv` (frame, the tag length byte, the
two stack arguments, the call) and the static `chacha20_poly1305_sealv`'s prologue (frame, the
callee-saved registers, `sp` aligned to 64, `tag_len` reloaded into `x25`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr

theorem nfk (base : BitVec 64) (o j : Nat) :
    base + BitVec.ofNat 64 o + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end XQ789.SealErr
end

section
-- module Solutions.XClr.XQ791.SealAsm1Base
/-!
# q791 `seal_asm1_chacha`: instruction and memory lemmas

Execution lemmas for the instructions of the assembly-kernel success path of
`chacha20_poly1305_sealv` that the error paths (q789) did not use (`mov xd, xm`, `cbz`/`cbnz`
taken, `ldp`/`stp` of `q` registers, loads from readable memory), and byte-level memory facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

/-! ## Execution -/

theorem exec_movr (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm]

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldp q_d1, q_d2` without write-back. -/
theorem stepLdpQ (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 128)
    (hdec : decode (word o) = some (.ldpSimd .Q128 d1 d2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, (S b).mem.canRead ea 16 = true) (hr2 : ∀ b, (S b).mem.canRead (ea + 16#64) 16 = true)
    (hv1 : ∀ b, (S b).mem.read128 ea = v1 b) (hv2 : ∀ b, (S b).mem.read128 (ea + 16#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      vregs := ((S b).vregs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 16, .memRead (ea + 16#64) 16]
    (fun b s => { s with vregs := (s.vregs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, hal b, hea b, SimdMemSize.bytes, hr1 b, hr2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, Mem.readSimdSized, hv1 b, hv2 b,
      CpuState.writeVReg128, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, SimdMemSize.bytes, hr1 b, hr2 b, Bool.not_true, Bool.false_eq_true, if_false,
      Bool.and_self]

/-- `stp q_r1, q_r2` without write-back. -/
theorem stepStpQ (pcv : BitVec 64) (o : Nat) (r1 r2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64)
    (hdec : decode (word o) = some (.stpSimd .Q128 r1 r2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea 32)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write128 ea ((S b).vregs.read r1)).write128 (ea + 16#64)
        ((S b).vregs.read r2), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  have hw1 : ∀ b, RwN (S b).mem ea 16 := fun b i hi => hw b i (by omega)
  have hw2 : ∀ b, RwN (S b).mem (ea + 16#64) 16 := fun b i hi => by
    have := hw b (16 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine step pcv o _ [.memWrite ea 16, .memWrite (ea + 16#64) 16]
    (fun b s => { s with
      mem := (s.mem.write128 ea (s.vregs.read r1)).write128 (ea + 16#64) (s.vregs.read r2),
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
  · simp only [execInstPure, hal b, hea b, SimdMemSize.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSimdSized, CpuState.readVReg128, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, SimdMemSize.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Memory -/

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m')
    (h : ∀ a, A a → B a) : Wrote B m m' :=
  ⟨w.perm, w.vm, fun x hx => w.rd x (fun ha => hx (h x ha))⟩

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  have e0 : a + 0#64 = a + BitVec.ofNat 64 0 := rfl
  have e1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have e2 : a + 2#64 = a + BitVec.ofNat 64 2 := rfl
  have e3 : a + 3#64 = a + BitVec.ofNat 64 3 := rfl
  simp only [e0, e1, e2, e3]
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

theorem Wrote.then32 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 32)
    (w : Wrote A m m') (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m'.write32 a v) :=
  w.trans (Wrote.w32 v ha (w.rwN h))

theorem Wrote.then128 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 128)
    (w : Wrote A m m') (ha : InSet A a 16) (h : RwN m a 16) : Wrote A m (m'.write128 a v) := by
  unfold Mem.write128
  have h2 : RwN m (a + 8#64) 8 := fun i hi => by
    have := h (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have ha2 : InSet A (a + 8#64) 8 := fun i hi => by
    have := ha (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact (w.then64 _ (fun i hi => ha i (by omega)) (fun i hi => h i (by omega))).then64 _ ha2 h2

theorem read8_write32_in (m : Memory) (a : BitVec 64) (v : BitVec 32) (i : Nat) (hi : i < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write32
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

theorem zero_write32 (m : Memory) (a : BitVec 64) : Zero (m.write32 a 0#32) a 4 := by
  intro i hi
  rw [read8_write32_in _ _ _ _ hi]
  simp

theorem zero_congr {m m' : Memory} {a : BitVec 64} {n : Nat} (h : Zero m a n)
    (hk : ∀ i, i < n → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    Zero m' a n := fun i hi => (hk i hi).trans (h i hi)

/-! ## Conditions -/

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Call
/-!
# q791 `seal_asm1_chacha`: the invariant between the static's prologue and epilogue, leaf calls

`Gen p s b2 X`: the facts every state of the path keeps from the method's entry states `s` (frame
slots, `x25 = tag_len`, `x29`, `sp`, memory written only in the method's write set `GW`, the
mappings, the OS state and the thread pointer kept, the low halves of `v8`–`v15` kept), with the
two runs agreeing on `FPSR`, the exclusive-failure schedule and `x31`. `reach_leaf` runs a leaf
call (`PlainCall`) in lockstep from a `Gen` state and gives a `Gen` state at its return.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

theorem sp3_facts {b2 : BitVec 64} (h : 864 ≤ b2.toNat) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := by
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [e864] at f3
  exact f3

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

theorem lowEq_callSec (pr : BitVec 5 → Prop) (pm : BitVec 64 → Prop) {X : Bool → State}
    (hlow : LowEq p.sec (s false) (s true))
    (hperm : ∀ b a, (X b).mem.perm a = (s b).mem.perm a)
    (hvm : ∀ b a, (X b).mem.vmMeta a = (s b).mem.vmMeta a)
    (hos : ∀ b, (X b).os = (s b).os) (htp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0)
    (hfpsr : (X false).fpsr = (X true).fpsr) (hexcl : (X false).exclFails = (X true).exclFails)
    (h31 : ¬ p.sec.regs 31 → (X false).regs.read 31 = (X true).regs.read 31)
    (hsp : (X false).sp = (X true).sp) (hpc : (X false).pc = (X true).pc)
    (hdit : (X false).dit = (X true).dit) (hst : (X false).status = (X true).status)
    (hr : ∀ i, pr i → (X false).regs.read i = (X true).regs.read i)
    (hm : ∀ a, pm a → (X false).mem.read8 a = (X true).mem.read8 a) :
    LowEq (callSec p pr pm) (X false) (X true) := by
  obtain ⟨_, _, _, _, lperm, lvm, _, _, _, ltp, _, _, _, _, los⟩ := hlow
  refine ⟨fun i hi => ?_, fun i hi => absurd trivial hi, fun i hi => absurd trivial hi,
    fun h => absurd trivial h, fun a => by rw [hperm, hperm]; exact lperm a,
    fun a => by rw [hvm, hvm]; exact lvm a, fun a ha => hm a (Classical.not_not.mp ha), hsp, hpc,
    by rw [htp, htp]; exact ltp, hfpsr, hdit, hexcl, hst, by rw [hos, hos]; exact los⟩
  by_cases h : i = 31#5
  · subst h
    exact h31 (fun h' => hi (Or.inl ⟨rfl, h'⟩))
  · exact hr i (Classical.byContradiction fun h' => hi (Or.inr ⟨h, h'⟩))

end

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Branch
/-!
# q791 `seal_asm1_chacha`: from the checks to the key load (0x1003c7c)

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD array and its length. With no iovec, `cbz x2` goes to 0x1003c48 (`x23`, `x22`,
`stp x5, x3, [sp, #96]`, `b.cc` on one AD chunk at most); with one, the length sum loop runs, the
sum is below `2^38 - 64` (`b.cc` to 0x1003c60), and neither `b.hi` (more than two iovecs, more
than one AD chunk) is taken. Both reach 0x1003c7c (`AtKey`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

theorem reach_norm {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (S' : Bool → State) (h : ∀ b, S b = S' b) (r : Reach k s₀ S' Q) : Reach k s₀ S Q := by
  rw [show S = S' from funext h]; exact r

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Key
/-!
# q791 `seal_asm1_chacha`: the key copy and the nonce `memmove` (0x1003c7c → 0x1003ca4)

`ldp q0, q1, [x0]` loads the key from the context, `str wzr, [sp, #0x290]` zeroes the counter,
`stp q0, q1, [sp, #0x270]` stores the key in the data block, and `memmove(sp + 0x294, nonce, 12)`
copies the nonce.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

theorem Loc.congr {m m' : Memory} (h : Loc p b2 m)
    (hk : ∀ i, i < 16 → m'.read8 (sp3 b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i)
      = m.read8 (sp3 b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i)) : Loc p b2 m' := by
  refine ⟨?_, ?_⟩
  · rw [read64_congr (P := fun a => m'.read8 a = m.read8 a) (fun a h => h) _
      (fun i hi => hk i (by omega))]
    exact h.o96
  · rw [read64_congr (P := fun a => m'.read8 a = m.read8 a) (fun a h => h) _
      (fun i hi => by
        have := hk (8 + i) (by omega)
        rw [nfk] at this
        rw [nfk, show 104 + i = 96 + (8 + i) by omega]
        exact this)]
    exact h.o104

end

theorem vread_write_ne (vf : VRegFile) (i j : BitVec 5) (v : BitVec 128) (h : i ≠ j) :
    (vf.write j v).read i = vf.read i := by
  simp only [VRegFile.read, VRegFile.write, h, if_false]

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.GSealErrPre
/-!
# q791 generic seal: the static's prologue and its first two checks, from the static's entry

```
0x1003b64  stp  x29, x30, [sp, #-96]!
0x1003b68  sub  x9, sp, #0x360
0x1003b6c  stp  x28, x27, [sp, #16]
0x1003b70  mov  x29, sp
0x1003b74  stp  x26, x25 / x24, x23 / x22, x21 / x20, x19 at sp + 32 .. 80
0x1003b84  and  sp, x9, #~0x3f
0x1003b88  ldr  x25, [x29, #112]          (the tag length, the third stack argument)
0x1003b8c  cmp  x4, x25; b.cs 0x1003bb0    (max_out_tag_len < tag_len: put(103, 124))
0x1003bb0  cmp  x7, #12; b.ne 0x1003c08    (nonce_len ≠ 12: put(121, 128))
```

A copy of `XQ789.SealErr.prologue`'s second half and of `XQ789.SealErr.branches`, relative to the
static's entry pair `T` (the frame slots hold `T`'s registers).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal

open XQ789 XQ789.SealErr XQ791.SealAsm1

theorem gslots_congr {T : State} {b2 : BitVec 64} {m m' : Memory}
    (h : GSlots T b2 m) (hb : b2.toNat + 96 < 2 ^ 64)
    (hm : ∀ a, InRange b2 96 a → m'.read8 a = m.read8 a) : GSlots T b2 m' := by
  have r : ∀ o : Nat, o + 8 ≤ 96 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o ho
    refine read64_congr (P := InRange b2 96) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88⟩ := h
  exact ⟨(r 0 (by omega)).trans h0, (r 8 (by omega)).trans h8, (r 16 (by omega)).trans h16,
    (r 24 (by omega)).trans h24, (r 32 (by omega)).trans h32, (r 40 (by omega)).trans h40,
    (r 48 (by omega)).trans h48, (r 56 (by omega)).trans h56, (r 64 (by omega)).trans h64,
    (r 72 (by omega)).trans h72, (r 80 (by omega)).trans h80, (r 88 (by omega)).trans h88⟩

end XQ791.GSeal
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Call
/-!
# q791 generic seal, assembly-kernel path (`gseal_asm1`): the invariant and leaf calls

Generic copy of `SealAsm1Call` (and of the frame lemmas of `SealAsm1Key`), relative to the
method's entry pair `s` (for `GW`, the mappings, the OS state, the thread pointer, `v8`–`v15`)
and to the static's entry pair `Te` (frame slots `GSlots`, the caller's frame
`[b2 + 96, b2 + fs)` kept), with `fs` the distance from the static's frame base `b2` to the
method's entry `sp` (`144` in `SealAsm1`).

`GGen p s Te b2 fs X`: what every state of the path keeps. Own writes and leaf calls avoid the
whole `[b2, b2 + fs)` (`GGA`), which keeps both the static's saved registers and the caller's
frame (stack arguments, and for XChaCha20 the subkey and the derived nonce).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal

section
variable {p : ApiArgs} {s Te : Bool → State} {b2 : BitVec 64} {fs : Nat}

theorem GHyp.f3 (H : GHyp p s b2 fs) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := sp3_facts (by have := H.lo; omega)

theorem GHyp.in96 (H : GHyp p s b2 fs) {a : BitVec 64} (h : InRange b2 96 a) : InRange b2 fs a := by
  have := H.fs1
  unfold InRange at *; omega

theorem GHyp.lowS (H : GHyp p s b2 fs) {a : BitVec 64} (h1 : p.stackLo.toNat ≤ a.toNat)
    (h2 : a.toNat < (sp3 b2).toNat + 688) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a ∧ ¬ InRange b2 fs a := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold stackBelow InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem GHyp.gw (H : GHyp p s b2 fs) (b : Bool) {a : BitVec 64}
    (h : stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a) : GW p (glueSealShape p) (s b) a :=
  Or.inl (by rw [H.sp b]; exact h)

theorem GHyp.frame (H : GHyp p s b2 fs) (o n : Nat) (h : o + n ≤ 688) (i : Nat) (hi : i < n) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange b2 fs (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have := H.f3
  have := H.lo
  have := H.h48
  apply H.lowS
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega

theorem GHyp.toNat (H : GHyp p s b2 fs) (o : Nat) (h : o < 688) :
    (sp3 b2 + BitVec.ofNat 64 o).toNat = (sp3 b2).toNat + o := by
  have := H.f3
  have := H.lo
  have := H.h48
  exact toNat_add_of _ _ (by omega)

theorem GHyp.inA (H : GHyp p s b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    InSet (GGA p s b2 fs b) (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  ⟨H.gw b (H.frame o n h i hi).1, (H.frame o n h i hi).2⟩

theorem GHyp.rwS (H : GHyp p s b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    RwN (s b).mem (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  (H.stk b _ (H.frame o n h i hi).1).1

theorem GHyp.nin (H : GHyp p s b2 fs) {o i o' n : Nat} (hoi : o + i < 688) (ho' : o' < 688)
    (h : o + i < o' ∨ o' + n ≤ o + i) :
    ¬ InRange (sp3 b2 + BitVec.ofNat 64 o') n (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [nfk, H.toNat _ hoi, H.toNat _ ho']
  omega

theorem GHyp.nsb (H : GHyp p s b2 fs) {o i : Nat} (hoi : o + i < 688) :
    ¬ stackBelow p.stackLo (sp3 b2) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold stackBelow
  rw [nfk, H.toNat _ hoi]
  omega

theorem GHyp.inBufFr (H : GHyp p s b2 fs) {o n : Nat} (h : o + n ≤ 688) {a : BitVec 64}
    (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) :
    ∃ i, i < n ∧ a = sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold InBuf InRange at ha
  rw [H.toNat o (by omega)] at ha
  refine ⟨a.toNat - ((sp3 b2).toNat + o), by dsimp only at ha; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [nfk, H.toNat _ (by dsimp only at ha; omega)]
  dsimp only at ha
  omega

theorem GHyp.inR (H : GHyp p s b2 fs) {o' n o m : Nat} (h1 : o' ≤ o) (h2 : o + m ≤ o' + n)
    (h3 : o' + n ≤ 688) :
    InSet (InRange (sp3 b2 + BitVec.ofNat 64 o') n) (sp3 b2 + BitVec.ofNat 64 o) m := by
  intro i hi
  unfold InRange
  rw [nfk, H.toNat _ (by omega), H.toNat _ (by omega)]
  omega

/-- `sp3 < b2 + fs`; the stack below `sp3` lies below the method's entry `sp`. -/
theorem GHyp.sb (H : GHyp p s b2 fs) {a : BitVec 64} (ha : stackBelow p.stackLo (sp3 b2) a) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold stackBelow at ha ⊢
  rw [toNat_add_of _ _ (by omega)]
  omega

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem GGen.envOk {U : Bool → State} (H : GHyp p s b2 fs) (hG : GGen p s Te b2 fs U) (b : Bool) :
    EnvOk (U b) :=
  (hG.mem b).envOk (H.gwI b) (hG.tp b) (H.env b)

/-- A leaf call from a `GGen` state, in lockstep. -/
theorem greach_leaf {α : Type} {entry : BitVec 64} {sh : PlainArgs α → PlainShape}
    {pre : PlainArgs α → State → Prop} {secOut : PlainArgs α → State → Secrets}
    {post : PlainArgs α → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre secOut post) (a : PlainArgs α)
    (H : GHyp p s b2 fs) {U : Bool → State} (hG : GGen p s Te b2 fs U)
    (hpcU : ∀ b, (U b).pc = entry)
    (ret : BitVec 64) (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites entry)
    (hne : entry ≠ ret) (hlo : a.stackLo = p.stackLo)
    (hpre : ∀ b, PlainPre a.sec a.stackLo (sh a) (U b) ∧ pre a (U b))
    (hlow : LowEq a.sec (U false) (U true))
    (h31 : ¬ p.sec.regs 31 → ¬ (secOut a (U false)).regs 31)
    (hfp : ∀ b c, PlainOut (sh a) c → GW p (glueSealShape p) (s b) c ∧ ¬ InRange b2 fs c)
    (hcont : ∀ T : Bool → State, GGen p s Te b2 fs T → (∀ b, (T b).pc = ret) →
      (∀ b, PlainPost a.stackLo (sh a) (U b) (T b) ∧ post a (U b) (T b)) → Reach k s T Q) :
    Reach k s U Q := by
  have f3 := H.f3
  have hlo2 := H.lo
  have h48 := H.h48
  have hfs1 := H.fs1
  have hspU : ∀ b, (U b).sp.toNat < (s b).sp.toNat := fun b => by
    rw [hG.sp b, H.sp b, toNat_add_of _ _ (by omega)]; omega
  have hfp' : ∀ b c, (PlainOut (sh a) c ∨ stackBelow a.stackLo (U b).sp c) →
      GW p (glueSealShape p) (s b) c ∧ ¬ InRange b2 fs c := by
    intro b c h
    rcases h with h | h
    · exact hfp b c h
    · rw [hlo, hG.sp b] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨H.gw b (H.lowS h1 (by omega)).1, (H.lowS h1 (by omega)).2⟩
  refine reach_call hc a hpcU (fun b => (hG.good b).2.1) hG.il (fun b => ?_) (fun b => ?_) hlow
    hspU (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpcU b, hx30 b] at h; exact hne h
    · rw [(hG.good b).2.1] at h; cases h
    · rw [(hG.good b).2.1] at h; cases h
  · refine ⟨hG.envOk H b, (hG.good b).2.2, ?_, by rw [hx30 b]; exact hret, hpre b⟩
    rw [hG.sp b]; omega
  have hlT' : LowEq (secOut a (U false)) (T false) (T true) := hlT
  obtain ⟨treg, _, _, _, _, _, _, _, _, _, tfpsr, _, texcl, _, _⟩ := hlT'
  have hpp := fun b => (hpT b).2.2.1
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), (hpp b).1.1, (hpT b).2.1.trans (hG.good b).2.2⟩,
    hilT, fun b => ((hpp b).1.2.2.1).trans (hG.sp b), fun b => ?_,
    fun b => (hpp b).2.2.2.1.trans (hG.os b), fun b => (hpp b).2.2.2.2.1.trans (hG.tp b),
    fun b i h1 h2 => ((hpp b).1.2.2.2.2 i h1 h2).trans (hG.v8 b i h1 h2), tfpsr, texcl,
    fun h => treg 31 (h31 h), fun b => ?_, fun b x h1 h2 => ?_,
    fun b => ((hpp b).1.2.2.2.1 29#5 (by decide) (by decide)).trans (hG.x29 b),
    fun b => ((hpp b).1.2.2.2.1 25#5 (by decide) (by decide)).trans (hG.x25 b)⟩
    (fun b => by rw [(hpp b).1.2.1, hx30 b]) (fun b => (hpT b).2.2)
  · refine ⟨fun x => ((hpp b).2.2.1 x trivial).1.trans ((hG.mem b).perm x),
      fun x => ((hpp b).2.2.1 x trivial).2.trans ((hG.mem b).vm x), fun x hx => ?_⟩
    exact ((hpp b).2.1 x (fun h => hx (hfp' b x h).1)).2.2.trans ((hG.mem b).rd x hx)
  · exact gslots_congr (hG.slot b) (by omega)
      (fun x hx => ((hpp b).2.1 x (fun h => (hfp' b x h).2 (H.in96 hx))).2.2)
  · exact ((hpp b).2.1 x (fun h => (hfp' b x h).2 h1)).2.2.trans (hG.top b x h1 h2)

/-- Region writes: `Wrote` into `GGA` keeps a `GGen` state. -/
theorem GGen.ofWrote {U X : Bool → State} (H : GHyp p s b2 fs) (hG : GGen p s Te b2 fs X)
    (w : ∀ b, Wrote (GGA p s b2 fs b) (X b).mem (U b).mem)
    (hst : ∀ b, (U b).status = (X b).status) (hdit : ∀ b, (U b).dit = (X b).dit)
    (hsp : ∀ b, (U b).sp = (X b).sp) (hos : ∀ b, (U b).os = (X b).os)
    (htp : ∀ b, (U b).tpidrEl0 = (X b).tpidrEl0)
    (hv8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((U b).vregs.read i).extractLsb' 0 64 = ((X b).vregs.read i).extractLsb' 0 64)
    (hfpsr : ∀ b, (U b).fpsr = (X b).fpsr) (hexcl : ∀ b, (U b).exclFails = (X b).exclFails)
    (h31 : ∀ b, (U b).regs.read 31 = (X b).regs.read 31)
    (h29 : ∀ b, (U b).regs.read 29#5 = (X b).regs.read 29#5)
    (h25 : ∀ b, (U b).regs.read 25#5 = (X b).regs.read 25#5) : GGen p s Te b2 fs U := by
  have h48 := H.h48
  have hfs1 := H.fs1
  refine ⟨fun b => ⟨code_wrote (hG.good b).1 (w b) (fun x hx => H.gwI b x hx.1),
      (hst b).trans (hG.good b).2.1, (hdit b).trans (hG.good b).2.2⟩,
    fun b => imageLoaded_wrote (hG.il b) (w b) (fun x hx => H.gwI b x hx.1),
    fun b => (hsp b).trans (hG.sp b), fun b => (hG.mem b).trans (Wrote.mono (w b) fun a h => h.1),
    fun b => (hos b).trans (hG.os b), fun b => (htp b).trans (hG.tp b),
    fun b i h1 h2 => (hv8 b i h1 h2).trans (hG.v8 b i h1 h2),
    by rw [hfpsr, hfpsr]; exact hG.fpsr, by rw [hexcl, hexcl]; exact hG.excl,
    fun h => by rw [h31, h31]; exact hG.x31 h,
    fun b => gslots_congr (hG.slot b) (by omega) (fun a ha => (w b).rd a (fun h => h.2 (H.in96 ha))),
    fun b a h1 h2 => ((w b).rd a (fun h => h.2 h1)).trans (hG.top b a h1 h2),
    fun b => (h29 b).trans (hG.x29 b), fun b => (h25 b).trans (hG.x25 b)⟩

end

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Key
/-!
# q791 generic seal, assembly-kernel path: the key copy and the nonce `memmove`
(0x1003c7c → 0x1003ca4)

Generic copy of `SealAsm1.keySeg`: `ldp q0, q1, [x0]` loads the key from `K` (only readability
is needed: the static reads the key bytes once, here, and never writes them), the nonce is copied
from `N` (12 bytes; off the stack below `sp3`, below `2^64` without wrapping).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ791.SealAsm1 XQ791.GSeal

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gkeySeg_xclr_oai {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (Q : (Bool → State) → Prop) (W : Bool → State)
    (H : GHyp p s b2 fs) (hG : GGen p s Te b2 fs W) (hpc : ∀ b, (W b).pc = 0x1003c7c#64) (hloc : ∀ b, Loc p b2 (W b).mem)
    (hx0 : ∀ b, (W b).regs.read 0#5 = K) (hx6 : ∀ b, (W b).regs.read 6#5 = N)
    (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
    (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
    (hx22 : ∀ b, (W b).regs.read 22#5 = p.iovAt)
    (hx23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 p.iov.length)
    (hkey : ∀ b (i : Nat), i < 32 → IsReadable (W b).mem (K + BitVec.ofNat 64 i))
    (hnr : ∀ b a, InBuf (N, 12) a → IsReadable (W b).mem a)
    (hns : ∀ a, InBuf (N, 12) a → ¬ stackBelow p.stackLo (sp3 b2) a)
    (hnb : N.toNat + 12 ≤ 2 ^ 64)
    (hcont : ∀ T, GAtA p s Te b2 fs T → Reach k s T Q) :
    Reach k s W Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have rwW : ∀ b (o n : Nat), o + n ≤ 688 → RwN (W b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  have spal : ∀ b, (W b).spAligned = true := fun b => by
    show ((W b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  -- ldp q0, q1, [x0]
  refine stepLdpQ 0x1003c7c#64 11388 0#5 1#5 (.Offset (.gpr 0#5) 0#64) (K)
    (fun b => (W b).mem.read128 (K)) (fun b => (W b).mem.read128 (K + 16#64))
    rfl rfl (by decide) (by decide) hG.good hpc (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => canRead_r (fun i hi => hkey b i (by omega))) (fun b => canRead_r (fun i hi => ?_))
    (fun _ => rfl) (fun _ => rfl) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    rw [hx0 b, BitVec.add_zero]
  · have := hkey b (16 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  -- add x8, sp, #0x270
  refine stepA 0x1003c80#64 11392 (.addSubImm .W64 .ADD (.gpr 8#5) .sp 0x270#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.sp + (0x270#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- mov x21, x0
  refine stepA 0x1003c84#64 11396 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- add x0, x8, #0x24
  refine stepA 0x1003c88#64 11400 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 0x024#12 false)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (t.regs.read 8#5 + (0x024#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x1, x6
  refine stepA 0x1003c8c#64 11404 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 6#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov w2, #12
  refine stepA 0x1003c90#64 11408 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x000c#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x000c#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str wzr, [sp, #0x290]
  refine stepStr 0x1003c94#64 11412 .W32 .xzr (.Offset .sp 0x290#64)
    (sp3 b2 + BitVec.ofNat 64 656) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hG.good (fun _ => rfl) (hne _ (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwW b 656 4 (by omega)) (fun _ => rfl) ?_
  · show ((W b).sp + 0x290#64, none) = _
    rw [hG.sp b]
  have w1 : ∀ b, Wrote (GGA p s b2 fs b) (W b).mem
      ((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64) := fun b =>
    Wrote.then32 _ (Wrote.refl _ _) (H.inA b 656 4 (by omega)) (rwW b 656 4 (by omega))
  have g1 : ∀ b, Code ((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64) := fun b =>
    code_wrote (hG.good b).1 (w1 b) (fun x hx => H.gwI b x hx.1)
  -- mov x27, x6
  refine stepA 0x1003c98#64 11416 (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 27#5 (t.regs.read 6#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b, (hG.good b).2.1, (hG.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- stp q0, q1, [sp, #0x270]
  refine stepStpQ 0x1003c9c#64 11420 0#5 1#5 (.Offset .sp 0x270#64) (sp3 b2 + BitVec.ofNat 64 624)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun _ => rfl) (hne _ (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => (w1 b).rwN (rwW b 624 32 (by omega))) ?_
  · show ((W b).sp + 0x270#64, none) = _
    rw [hG.sp b]
  have w2 : ∀ b, Wrote (GGA p s b2 fs b) (W b).mem
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
        (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64))) := by
    intro b
    refine Wrote.then128 _ (Wrote.then128 _ (w1 b) (H.inA b 624 16 (by omega)) (rwW b 624 16 (by omega))) ?_ ?_
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      exact H.inA b 640 16 (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      exact rwW b 640 16 (by omega)
  have g2 : ∀ b, Code ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
        (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64))) :=
    fun b => code_wrote (hG.good b).1 (w2 b) (fun x hx => H.gwI b x hx.1)
  -- bl memmove
  refine stepA 0x1003ca0#64 11424 (.bl 0x9c64#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x9c64#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g2 b, (hG.good b).2.1, (hG.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { W b with
    regs := (((((((W b).regs.write 8#5 ((W b).sp + (0x270#12).zeroExtend 64)).write 21#5
      ((W b).regs.read 0#5)).write 0#5 ((W b).sp + (0x270#12).zeroExtend 64 +
      (0x024#12).zeroExtend 64)).write 1#5 ((W b).regs.read 6#5)).write 2#5
      ((0x000c#16).zeroExtend 64)).write 27#5 ((W b).regs.read 6#5)).write 30#5 0x1003ca4#64,
    vregs := ((W b).vregs.write 0#5 ((W b).mem.read128 (K))).write 1#5
      ((W b).mem.read128 (K + 16#64)),
    mem := (((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
        (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64)),
    pc := memmoveAddr }) (fun b => rfl) ?_
  have e624 : (0x270#12).zeroExtend 64 = BitVec.ofNat 64 624 := rfl
  have e36 : (0x024#12).zeroExtend 64 = BitVec.ofNat 64 36 := rfl
  -- region writes
  have w3 : ∀ b, Wrote (InRange (sp3 b2 + BitVec.ofNat 64 624) 36) (W b).mem
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
        (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64))) := by
    intro b
    refine Wrote.then128 _ (Wrote.then128 _ (Wrote.then32 _ (Wrote.refl _ _)
      (H.inR (by omega) (by omega) (by omega)) (rwW b 656 4 (by omega)))
      (H.inR (by omega) (by omega) (by omega)) (rwW b 624 16 (by omega))) ?_ ?_
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      exact H.inR (by omega) (by omega) (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      exact rwW b 640 16 (by omega)
  have w4 : ∀ b, Wrote (InRange (sp3 b2 + BitVec.ofNat 64 624) 32)
      ((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64)
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
        (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64))) := by
    intro b
    refine Wrote.then128 _ (Wrote.then128 _ (Wrote.refl _ _)
      (H.inR (by omega) (by omega) (by omega)) ((w1 b).rwN (rwW b 624 16 (by omega)))) ?_ ?_
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      exact H.inR (by omega) (by omega) (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      exact (w1 b).rwN (rwW b 640 16 (by omega))
  have locU : ∀ b, Loc p b2 ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
        (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64))) :=
    fun b => Loc.congr (hloc b) (fun i hi => (w3 b).rd _ (H.nin (by omega) (by omega) (by omega)))
  have zU : ∀ b, Zero ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
        (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64)))
        (sp3 b2 + BitVec.ofNat 64 656) 4 :=
    fun b => zero_congr (zero_write32 (W b).mem _)
      (fun i hi => (w4 b).rd _ (H.nin (by omega) (by omega) (by omega)))
  have hGU : GGen p s Te b2 fs (fun b => { W b with
    regs := (((((((W b).regs.write 8#5 ((W b).sp + (0x270#12).zeroExtend 64)).write 21#5
      ((W b).regs.read 0#5)).write 0#5 ((W b).sp + (0x270#12).zeroExtend 64 +
      (0x024#12).zeroExtend 64)).write 1#5 ((W b).regs.read 6#5)).write 2#5
      ((0x000c#16).zeroExtend 64)).write 27#5 ((W b).regs.read 6#5)).write 30#5 0x1003ca4#64,
    vregs := ((W b).vregs.write 0#5 ((W b).mem.read128 (K))).write 1#5
      ((W b).mem.read128 (K + 16#64)),
    mem := (((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
        (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64)),
    pc := memmoveAddr }) := by
    refine GGen.ofWrote H hG w2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun b i h1 h2 => ?_) (fun _ => rfl) (fun _ => rfl) (fun b => ?_) (fun b => ?_)
      (fun b => ?_)
    · dsimp only
      rw [vread_write_ne _ _ _ _ (by rintro rfl; simp at h1),
        vread_write_ne _ _ _ _ (by rintro rfl; simp at h1)]
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  refine greach_leaf (ChachaPolyCt.memOk k hk).memmove
    ⟨callSec p pr3 (fun _ => False), p.stackLo, ⟨sp3 b2 + BitVec.ofNat 64 660, N, 12⟩⟩
    H hGU (fun _ => rfl) 0x1003ca4#64 (fun b => ?_) (by decide) (by decide) rfl (fun b => ?_) ?_
    (fun h h' => ?_) ?_ (fun T hGT hpcT hpost => ?_)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · have hsb : ∀ a, stackBelow p.stackLo (sp3 b2) a →
        stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := fun a ha => H.sb ha
    refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [copyShape]; omega)⟩, by simp [copyShape],
      by simp [copyShape], by simp [copyShape], fun i hi h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by show (12 : Nat) ≤ 2 ^ 63; omega⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [copyShape] at hi; omega
      rcases this with rfl | rfl | rfl
      · show _ = sp3 b2 + BitVec.ofNat 64 660
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hG.sp b, e624, e36, nfk]
      · show _ = N
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hx6 b
      · show _ = len64 12
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        try rfl
    · simp only [copyShape] at hi
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hi
      · exact h (Or.inl (by omega))
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h (Or.inr rfl)
    · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro x (rfl | rfl)
      · exact ⟨by show 12 < 2 ^ 64; omega, by show N.toNat + 12 ≤ 2 ^ 64; exact hnb⟩
      · refine ⟨by show 12 < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 660).toNat + 12 ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      exact isReadable_congr ⟨(w2 b).perm a, (w2 b).vm a⟩ (hnr b a ha)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
      exact (w2 b).isRw (rwW b 660 12 (by omega) i hi)
    · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro x (rfl | rfl) a ha
      · intro h'
        exact hns a ha (by rw [← hG.sp b]; exact h')
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        show ¬ stackBelow p.stackLo (W b).sp _
        rw [hG.sp b]; exact H.nsb (by omega)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha hf
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
      exact (H.stk b _ (H.frame 660 12 (by omega) i hi).1).2 (frozen_image hf)
    · refine ⟨by show p.stackLo.toNat + 256 ≤ (W b).sp.toNat; rw [hG.sp b]; omega,
        by show (W b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (hsb a ha')
      exact ⟨(w2 b).isRw ((hG.mem b).isRw hS.1), hS.2⟩
  · refine lowEq_callSec pr3 (fun _ => False) H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31 ((hGU.sp false).trans (hGU.sp true).symm) rfl
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl <;> dsimp only <;>
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · rw [hG.sp, hG.sp]
      · rw [hx6, hx6]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · exact h (by simpa [copySecOut, Secrets.afterCall, Secrets.minusMem, callSec] using h')
  · rintro b c ⟨x, hx, hc⟩
    simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) hc
    exact H.inA b 660 12 (by omega) i hi
  · have mf : ∀ b (o i : Nat), o + i < 688 → (o + i < 660 ∨ 672 ≤ o + i) →
        (T b).mem.read8 (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
          = ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 656) 0#64).write128
            (sp3 b2 + BitVec.ofNat 64 624) ((W b).mem.read128 (K))).write128
            (sp3 b2 + BitVec.ofNat 64 624 + 16#64) ((W b).mem.read128 (K + 16#64))).read8
            (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      intro b o i h1 h2
      refine ((hpost b).1.2.1 _ ?_).2.2
      rintro (⟨x, hx, hc⟩ | hs)
      · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact H.nin (o := o) (i := i) (o' := 660) (n := 12) h1 (by omega) h2 hc
      · have : (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = _ := rfl
        exact H.nsb h1 ⟨hs.1, lt_of_lt_of_eq hs.2 (congrArg BitVec.toNat (hG.sp b))⟩
    have hab := fun b => (hpost b).1.1
    refine hcont T ⟨hGT, hpcT, fun b => Loc.congr (locU b) (fun i hi => mf b 96 i (by omega)
      (by omega)), fun b => zero_congr (zU b) (fun i hi => mf b 656 i (by omega) (by omega)),
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx19 b
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx20 b
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx22 b
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx23 b

end XQ791.GSeal.Asm1
end

theorem solution : type_of% @XQ791.GSeal.Asm1.gkeySeg_xclr_oai := @XQ791.GSeal.Asm1.gkeySeg_xclr_oai
