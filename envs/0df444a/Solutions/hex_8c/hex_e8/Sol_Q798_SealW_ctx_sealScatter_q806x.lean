-- Prove2me | solution 1 for Q798.SealW.ctx_sealScatter_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:15.199814+00:00
-- url     : https://prove2.me/submissions/3db95b65-8d8f-4f08-83dd-c564c83386c7

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000
import Theorems.hex_99.hex_f3.Thm_Q789_SealErr_Wrote_refl_q806x
import Theorems.hex_53.hex_17.Thm_Q789_SealErr_Wrote_rwN_q806x
import Theorems.hex_62.hex_2e.Thm_Q789_SealErr_Wrote_then64_q806x
import Theorems.hex_00.hex_87.Thm_Q789_SealErr_aligned_of_q806x
import Theorems.hex_e7.hex_8e.Thm_Q789_SealErr_code_wrote_q806x
import Theorems.hex_34.hex_68.Thm_Q789_SealErr_exec_addfromsp_q806x
import Theorems.hex_c0.hex_fb.Thm_Q789_SealErr_exec_bl_q806x
import Theorems.hex_e1.hex_9f.Thm_Q789_SealErr_exec_movz32_q806x
import Theorems.hex_c2.hex_34.Thm_Q789_SealErr_rd_write_q806x
import Theorems.hex_8e.hex_fb.Thm_Q789_SealErr_toNat_add_of_q806x
import Theorems.hex_40.hex_46.Thm_Q789_code_of_loaded_q806x
import Theorems.hex_72.hex_a5.Thm_Q789_stepA_q806x
import Theorems.hex_53.hex_f3.Thm_Q789_stepStp_q806x
import Theorems.hex_e7.hex_08.Thm_Q789_stepStr_q806x
import Theorems.hex_51.hex_36.Thm_Q791_Ctx_exec_movr0_q806x

section
-- module Solutions.Q806X.Q789.Compose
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

namespace Q789

/-! ## Layout facts -/

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InThreadDesc, InErrno, InVmlock, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem inLive_append {L N : Live} {a : BitVec 64} : InLive (L ++ N) a ↔ InLive L a ∨ InLive N a := by
  unfold InLive; simp [List.mem_append, or_and_right, exists_or]

theorem metaReadable_of_vmMeta {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  split <;> split <;> simp_all

theorem isRw_of_kept {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp ▸ h.1, (metaReadable_of_vmMeta hv) ▸ h.2⟩

theorem pairwise_ne {α : Type} {R : α → α → Prop} : ∀ {L : List α}, L.Pairwise R →
    ∀ {e f : α}, e ∈ L → f ∈ L → e ≠ f → R e f ∨ R f e
  | [], _, _, _, he, _, _ => absurd he List.not_mem_nil
  | x :: xs, h, e, f, he, hf, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 he with rfl | he' <;> rcases List.mem_cons.1 hf with rfl | hf'
    · exact absurd rfl hne
    · exact Or.inl (h.1 f hf')
    · exact Or.inr (h.1 e he')
    · exact pairwise_ne h.2 he' hf' hne

/-! ## Quiet segments -/

/-- A leaf call (`PlainPost`) whose outputs and stack lie in `W` is `Quiet`. -/
theorem quiet_of_plainPost {W : BitVec 64 → Prop} {lo : BitVec 64} {sh : PlainShape} {s₀ s : State}
    (h : PlainPost lo sh s₀ s) (hW : ∀ a, PlainOut sh a ∨ stackBelow lo s₀.sp a → W a) :
    Quiet W s₀ s :=
  ⟨fun a ha => h.2.1 a (fun h' => ha (hW a h')), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

/-- What the write set avoids under `ApiPre`: it lies in caller memory (`others` or a live block),
off the queue's blocks and off the image. -/
theorem gw_facts (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {a : BitVec 64} (ha : GW p sh s₀ a) :
    (env.others a ∨ InLive p.L a) ∧ ¬ InLive p.O a ∧ ¬ InImage a := by
  obtain ⟨hHI, _, hOL, _, _, _, _, _, _, _, _, _, _, hbuf, _, _, _, _, _, _, _, _, _, _, _,
    hstk⟩ := hpre
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2
  have notO_of_others : env.others a → ¬ InLive p.O a := by
    rintro ho ⟨e, he, hin⟩
    exact ((hlive e (hOL e he)).2 a hin).2.1 ho
  rcases ha with hs | ⟨x, hx, hin⟩
  · have ho := hstk a hs
    exact ⟨Or.inl ho, notO_of_others ho, env.others_offImage a ho⟩
  · have hxall : x ∈ sh.all := by
      unfold Shape.all; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
    obtain ⟨hcm, _⟩ := hbuf x hxall a hin
    rcases hcm with ⟨⟨e, he, hine⟩, hnO⟩ | ho
    · exact ⟨Or.inr ⟨e, he, hine⟩, hnO, ((hlive e he).2 a hine).2.2⟩
    · exact ⟨Or.inl ho, notO_of_others ho, env.others_offImage a ho⟩

theorem heapFrame_of_quiet (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {L : Live} (hLL : ∀ a, InLive p.L a → InLive L a)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : HeapFrame env L s s' := by
  obtain ⟨hmf, hpk, hos, htp⟩ := hq
  refine ⟨fun a => hpk a trivial, ?_, by rw [hos], by rw [hos], ?_, htp⟩
  · intro a hL ho _
    by_cases hg : GW p sh s₀ a
    · rcases (gw_facts hH hpre hg).1 with h | h
      · exact absurd h ho
      · exact absurd (hLL a h) hL
    · exact (hmf a hg).2.2
  · show s'.os.physMemAvail = s.os.physMemAvail; rw [hos]

theorem errFrame_of_quiet (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) {N : Live}
    (hN : ∀ a, InLive N a → ¬ env.others a ∧ ¬ InLive p.L a)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : ErrFrame (p.O ++ N) s s' := by
  obtain ⟨hmf, hpk, _, htp'⟩ := hq
  refine ⟨fun a ha => ?_, htp'⟩
  have hng : ¬ GW p sh s₀ a := by
    intro hg
    obtain ⟨hoL, hnO, hni⟩ := gw_facts hH hpre hg
    rcases ha with hs | hl
    · exact hni (errStatic_image hs)
    · rcases inLive_append.1 hl with h | h
      · exact hnO h
      · exact hoL.elim (hN a h).1 (hN a h).2
  exact ⟨(hpk a trivial).1, (hpk a trivial).2, (hmf a hng).2.2⟩

theorem heapCallFp_of_gw {a : BitVec 64} (ha : GW p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- `EnvKept` across a quiet segment. -/
theorem envKept_quiet (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : EnvKept s s' := by
  obtain ⟨hmf, hpk, _, htp⟩ := hq
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => ?_⟩
  exact (hmf a (fun hg => (gw_facts hH hpre hg).2.2 (frozen_image ha))).2.2

theorem envKept_trans {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) :
    EnvKept s₀ s₂ :=
  ⟨by rw [h₂.1, h₁.1], fun a ha => ⟨by rw [(h₂.2.1 a ha).1, (h₁.2.1 a ha).1],
    by rw [(h₂.2.1 a ha).2, (h₁.2.1 a ha).2]⟩, fun a ha => by rw [h₂.2.2 a ha, h₁.2.2 a ha]⟩

/-- The context object is not in the write set. -/
theorem not_gw_ctx (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {a : BitVec 64} (ha : CtxObj p.q a) : ¬ GW p sh s₀ a := by
  obtain ⟨hHI, _, _, _, _, _, _, _, _, _, _, _, _, hbuf, _, _, _, _, _, _, _, _, _, _, _,
    hstk⟩ := hpre
  obtain ⟨_, e, he, _, hine⟩ := hobj
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2
  rintro (hs | ⟨x, hx, hin⟩)
  · exact ((hlive e he).2 a (hine a ha)).2.1 (hstk a hs)
  · have hxall : x ∈ sh.all := by
      unfold Shape.all; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
    exact (hbuf x hxall a hin).2.2.2 ha

theorem objKept_quiet (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {s s' : State} (hq : Quiet (GW p sh s₀) s s') : ObjKept p.q s s' :=
  fun a ha => (hq.1 a (not_gw_ctx hH hpre hobj ha)).2.2

/-- `ERR_put_error`'s precondition at the call, from `ApiPre` at the method's entry. -/
theorem errCallPre_of (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hallocs : sh.allocs = []) {s₁ : State}
    (hq : Quiet (GW p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hneed : p.stackLo.toNat + errStackNeed ≤ s₁.sp.toNat) {sec' : Secrets}
    (hsec : ∀ a, sec'.mem a → p.sec.mem a ∨ GW p sh s₀ a) (h30 : ¬ sec'.regs 30) (lib reason : Nat) :
    ErrCallPre HInv EInv env (putArgs p sec' lib reason) s₁ := by
  have hpre' := hpre
  obtain ⟨hHI, hEI, hOL, hphys, hcount, hbytes, hR, _, _, _, _, _, _, _, _, _, _, _, _,
    hsecm, _, _, _, _, hstkok, hstk⟩ := hpre'
  refine ⟨?_, ?_, hOL, ?_, hR, ?_, h30, ⟨hneed, ?_, ?_⟩, ?_⟩
  · exact hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre (fun a h => h) hq)
  · simpa [putArgs] using hErr.frame _ _ _ _ _ hEI (by
      simpa using errFrame_of_quiet (N := []) hH hpre (fun a h => by
        obtain ⟨e, he, _⟩ := h; simp at he) hq)
  · intro hO
    have hO' : p.O = [] := hO
    simp only [apiPhys, apiCount, apiBytes, apiFirst, hO', hallocs, if_true, List.map_nil,
      List.sum_nil, Nat.one_mul, Nat.add_zero] at hphys hcount hbytes
    exact ⟨hphys, hcount, hbytes⟩
  · intro a ha
    rcases hsec a ha with hs | hg
    · exact hsecm a hs
    · obtain ⟨hoL, hnO, _⟩ := gw_facts hH hpre hg
      rcases hoL with ho | hL
      · exact Or.inr ho
      · exact Or.inl ⟨hL, hnO⟩
  · have := hstkok.2.1; omega
  · intro a ha
    have ha0 : stackBelow p.stackLo s₀.sp a := ⟨ha.1, by have := ha.2; omega⟩
    obtain ⟨hrw, hni⟩ := hstkok.2.2 a ha0
    exact ⟨isRw_of_kept (hq.2.1 a trivial).1 (hq.2.1 a trivial).2 hrw, hni⟩
  · intro a ha
    exact hstk a ⟨ha.1, by have := ha.2; omega⟩

end
end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789

theorem step_det (k : State → State) {s t u : State}
    (h1 : Step (kernelProgram k) s t) (h2 : Step (kernelProgram k) s u) : t = u := by
  cases h1 with
  | exec _ f1 n1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2; rfl
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2; exact absurd rfl n1
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | exec_svc _ f1 v1 =>
    cases h2 with
    | exec _ f2 n2 => rw [f1] at f2; cases f2; exact absurd rfl n2
    | exec_svc _ _ v2 =>
      obtain ⟨r1, a1, e1⟩ := v1
      obtain ⟨r2, a2, e2⟩ := v2
      have a1' : r1 = k s := a1
      have a2' : r2 = k s := a2
      rw [e1, e2, a1', a2']
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | halt_unmapped _ f1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2
    | halt_unmapped _ _ => rfl

theorem runTo_det (k : State → State) {stop : State → Prop} {s t u : State} {a b : List Effect}
    (h1 : RunTo (kernelProgram k) stop s t a) (h2 : RunTo (kernelProgram k) stop s u b) :
    t = u ∧ a = b := by
  induction h1 generalizing u b with
  | here h =>
    cases h2 with
    | here _ => exact ⟨rfl, rfl⟩
    | step hc _ _ => exact absurd h hc
  | step hc hs _ ih =>
    cases h2 with
    | here h => exact absurd h hc
    | step _ hs' hr' =>
      cases step_det k hs hs'
      obtain ⟨e1, e2⟩ := ih hr'
      exact ⟨e1, by rw [e2]⟩

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem reaches_of_runTo (k : State → State) {stop : State → Prop} {s t : State} {a : List Effect}
    (h : RunTo (kernelProgram k) stop s t a) (tr : List Effect) :
    StepReachesTrace (kernelProgram k) (fun s _ => stop s) s tr := by
  induction h generalizing tr with
  | here h => exact .here h
  | step _ hs _ ih =>
    refine .step (step_running hs) ⟨_, hs⟩ (fun s' hs' => ?_)
    cases step_det k hs hs'
    exact ih _

theorem ctRun_of_runs (k : State → State) {entry : BitVec 64} {stop : State → State → Prop}
    {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ stop s₁ s₁ → ¬ stop s₂ s₂ → Pre p s₁ → Pre p s₂ → LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (stop s₁) s₁ s₁' tr₁ ∧
        RunTo (kernelProgram k) (stop s₂) s₂ s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
        ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧ Post p w s₁ s₁' ∧ Post p w s₂ s₂') :
    CtRun (kernelProgram k) entry stop Pre secIn secOut Post := by
  intro p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, ht, i1, i2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨reaches_of_runTo k r1 [], ?_⟩
  intro t₁ t₂ a₁ a₂ q1 q2
  obtain ⟨e1, e2⟩ := runTo_det k r1 q1
  obtain ⟨e3, e4⟩ := runTo_det k r2 q2
  subst e1; subst e2; subst e3; subst e4
  exact ⟨ht, i1, i2, rest⟩

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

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

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Compose
/-!
# q771: composing an inner call, and the missing clause

`CtCall` gives a run of the callee to its own first return `CallStop t`. A caller entered at `s₀`
needs the same states to be no `CallStop s₀`. `CtCall` says nothing about the callee's intermediate
states, so this does not follow from `HeapOk`. `Below prog t` is the clause that is missing: the
callee never raises `sp` above its entry value before it returns. With it, an inner call composes
(`call_compose`) whenever the caller has a non-empty frame.
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running hs)) hs (ih h2)

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q789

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

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q789

namespace Q789

theorem rwN_sub {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

end Q789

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
-- module Solutions.Q806X.Q789.Fw.Exec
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

theorem Reach.done (hs : ∀ b, CallStop (s₀ b) (S b)) (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨fun _ => [], S, fun b => .here (Or.inl (hs b)), hs, ⟨[], rfl, rfl⟩, h⟩

/-- A run to `NStop` that ends at the call's return is a run to `CallStop`. -/
theorem runTo_callStop_of_nstop {prog : Program} {t u v : State} {tr : List Effect}
    (h : RunTo prog (NStop t) u v tr) (hv : CallStop t v) : RunTo prog (CallStop t) u v tr := by
  induction h with
  | here _ => exact .here hv
  | step hc hs _ ih => exact .step (fun h => hc (Or.inl h)) hs (ih hv)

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

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

theorem exec_adrp (s : State) (d : BitVec 5) (off pcv v : BitVec 64) (hd : (d == 31#5) = false)
    (hpc : s.pc = pcv) (h : (pcv &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hpc; subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

/-! ## Loads and stores -/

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

theorem stepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (canRead_rw (hr b)) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (canRead_rw (hr b))

/-- `ldp x_d1, x_d2` of two doublewords, without write-back. -/
theorem stepLdp (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Nest
/-!
# q782: both conjuncts of `CtCallOut` from runs to `NStop`

A call proof gives, for two admissible entry states, runs to `NStop` (the stop of `StaysNested`)
that end at the call's return. Then the `CtRun` conjunct holds (the runs are runs to `CallStop`),
and so does `StaysNested` (take both entry states equal; by determinism the run to `CallStop` is
that run).
-/

open Arm64 ChachaPolyCt

namespace Q789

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

theorem ctCallOut_of_nruns (k : State → State) {entry : BitVec 64} {P W : Type}
    {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ →
      (EnvOk s₁ ∧ s₁.dit = true ∧ s₁.sp.toNat % 16 = 0 ∧ s₁.regs.read 30 ∈ returnSites entry ∧
        Pre p s₁) →
      (EnvOk s₂ ∧ s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧ s₂.regs.read 30 ∈ returnSites entry ∧
        Pre p s₂) →
      LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (NStop s₁) s₁ s₁' tr₁ ∧
        RunTo (kernelProgram k) (NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
        ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧
          (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post p w s₁ s₁') ∧
          (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post p w s₂ s₂')) :
    CtCallOut (kernelProgram k) entry Pre secIn secOut Post := by
  refine ⟨ctRun_of_runs k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun p s h1 h2 h3 h5 h7 => ?_⟩
  · obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, c1, c2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨s₁', s₂', tr₁, tr₂, runTo_callStop_of_nstop r1 c1, runTo_callStop_of_nstop r2 c2, rest⟩
  · obtain ⟨s', -, tr', -, r1, -, c1, -⟩ :=
      H p s s h1 h2 h3 h3 h5 h5 h7 h7 (lowEq_refl _ s)
    intro v tr hv
    obtain ⟨e1, e2⟩ := runTo_det k (runTo_callStop_of_nstop r1 c1) hv
    subst e1; subst e2
    exact r1

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Call
/-!
# q784: a whole inner call inside the lockstep runs

`Q771.Reach` (since q784) relates the two runs' traces by `ctTraceEquiv`, so a callee that meets a
`CtCallOut` contract can be stepped over in one go: both runs enter it at the same public
parameter, and continue from its two stop states, which agree outside the callee's output secrets.
-/

open Arm64 ChachaPolyCt

namespace Q789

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

end Q789
end

section
-- module Solutions.Q806X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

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

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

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
  exact ((((((((Wrote.refl_q806x A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _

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
    rw [toNat_add_of_q806x s i (by omega)]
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
    rw [toNat_add_of_q806x gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    simp only [gotAddr, BitVec.toNat_ofNat]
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

theorem addWC_c (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  show (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb = _
  rw [BitVec.msb_eq_decide]
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_decide]
  omega

theorem addWC_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = _
  have e := addWC_sub x y
  change ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y at e
  rw [e]
  by_cases h : x = y
  · subst h; rw [BitVec.sub_self]; simp only [beq_self_eq_true, decide_true]
  · have : x - y ≠ 0#64 := fun h' => h (by
      have hh := congrArg BitVec.toNat h'
      have := x.isLt
      have := y.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hh
      apply BitVec.eq_of_toNat_eq
      omega)
    simp [this, h]

theorem exec_subsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) s
      = { s with sp := s.sp - imm.zeroExtend 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_sub]

theorem exec_addsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) s
      = { s with sp := s.sp + imm.zeroExtend 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_add]

/-- `cmp xn, xm`. -/
theorem exec_cmp (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := (AddWithCarry64 (s.regs.read n) (~~~(s.regs.read m)) true).snd, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm]

/-- `cmp xn, #imm`. -/
theorem exec_cmpi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).snd, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  show (if _ then _ else _) = _
  split <;> rfl

theorem exec_b (s : State) (off : BitVec 64) :
    execInstPure (.b off) s = { s with pc := s.pc + off } := rfl

/-- `mov wd, wzr`. -/
theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s
    = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

/-! ## Frame slots -/

theorem apart_nat (b : BitVec 64) (o k o' n : Nat) (h : o + k ≤ o' ∨ o' + n ≤ o)
    (ho : o + k < 2 ^ 32) (ho' : o' + n < 2 ^ 32) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') n := by
  intro i hi
  unfold Off
  have e : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 o')
      = BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem r64w64 (m : Memory) (base v : BitVec 64) (o o' : Nat) (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write64 (base + BitVec.ofNat 64 o') v).read64 (base + BitVec.ofNat 64 o)
      = m.read64 (base + BitVec.ofNat 64 o) :=
  read64_write64_apart _ _ _ _ (apart_nat base o 8 o' 8 h (by omega) (by omega))

theorem nf8 (base : BitVec 64) (o : Nat) :
    base + BitVec.ofNat 64 o + 8#64 = base + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end Q789.SealErr
end

section
-- module Solutions.Q806X.Q789.SealErr2Loop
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

theorem exec_ldrpost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with
          regs := (s.regs.write n (s.regs.read n + off)).write d (s.mem.read64 (s.regs.read n)),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

theorem exec_subsi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) s
      = { s with
          regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64),
          pstate := (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).snd,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn,
    addWC_sub]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

theorem rd_ne (r : RegFile) (d i : BitVec 5) (v : BitVec 64) (h : i ≠ d) :
    (r.write d v).read i = r.read i := by
  rw [rd_write_q806x, if_neg h]

theorem rd_same (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write_q806x, if_pos rfl]

theorem ne_flag (m : Nat) (h1 : 24 * (m + 1) < 2 ^ 64) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1)))
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m ≠ 0) := by
  have key : BitVec.ofNat 64 (24 * (m + 1)) = BitVec.ofNat 64 24 ↔ m = 0 := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show 24 < 2 ^ 64 by decide)] at this
      omega
    · rintro rfl; rfl
  simp only [ConditionHolds, addWC_z]
  rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, decide_eq_decide.mpr key]
  by_cases hm : m = 0
  · rw [decide_eq_true hm, decide_eq_false (fun h => h hm)]; rfl
  · rw [decide_eq_false hm, decide_eq_true hm]; rfl

end Q789.SealErr2
end

section
-- module Solutions.Q806X.Q789.SealErr2Path
/-!
# q789 seal method: from the checks to `ERR_put_error` along the "too large" path

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD span; `cbz x2` falls through (at least one iovec); the iovec lengths are summed
(`sum_loop`); the sum is at least `2^38 - 64` (`b.cc` not taken), so the runs reach
`bl ERR_put_error` with `(30, 0, 117, file, 140)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

theorem exec_cbz_nz (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem exec_addlsl1 (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 1) s
      = { s with
          regs := s.regs.write d (s.regs.read n + s.regs.read m <<< 1),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

theorem exec_lsl3 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 3), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem times24 (n : Nat) (h : 24 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show n * 2 ^ 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n + n * 2 ^ 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (n + n * 2 ^ 1) * 2 ^ 3 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 24 * n < 2 ^ 64 by omega)]
  omega

end Q789.SealErr2
end

section
-- module Solutions.Q806X.Q791.CtxInv
/-!
# M16: the context representation `CInv`

`CInv env q c s`: the 576-byte `EVP_AEAD_CTX` at `q` represents `c` in `s`.

* Always: `q ≠ 0` and the object ends below `2^48` (`q.toNat + 576 ≤ 2^48`), so that every byte
  `q + i` (`i < 576`) is a byte of `CtxObj q` and the representation depends only on the object
  (`frame`). Every caller can supply the bound: `ObjOk` puts the object in a live block and
  `HeapOk.live` keeps live blocks below `2^48`; `new` gets it from `FreshBlock`.
* A cleared context (`c.zeroed = true`, after `EVP_AEAD_CTX_zero`'s `memset(ctx, 0, 576)`): the
  `aead` pointer (the first 8 bytes) is `NULL`. Nothing else is recorded: `zero` must map *every*
  represented `c` (any key, AEAD, tag length) to `{c with zeroed := true}` on the same all-zero
  object, so the cleared form cannot mention the key, the AEAD or the tag length. `NULL` is what
  `cleanup` (`ctx->aead == NULL`: return), `free` (`ctx->aead == NULL`: just `OPENSSL_free`) and
  `aead` (returns `NULL` in both runs) need.
* A live context (`c.zeroed = false`): the `aead` pointer is the static `EVP_AEAD` of `c.aead`
  (`aeadAddr`), the 32 key bytes at `q + 8` are `c.key`, the tag-length byte at `q + 568` is
  `c.tagLen`, and `c.tagLen ≤ 16`. These are exactly the bytes the code reads:
  - the API functions load `ctx->aead` and call through its method table (`init` at +8,
    `cleanup` at +24, `sealv` at +40, `openv_detached` at +48, `get_iv` at +56, `tag_len` at +64,
    all from `.rodata`, `ImageLoaded`); since `aeadAddr c.aead` is determined by the public
    `p.ae`, the loaded pointer and every branch on it agree in the two runs although the object's
    bytes may be secret;
  - `EVP_AEAD_CTX_tag_len` loads the tag-length byte and stores `tag_len + extra_in_len` to the
    public result cell: equal in both runs because the byte is the public `p.tagLen`;
  - the methods (M13/M14 `GluePre`) need the byte to be the public `tagLen ≤ 16`, and the open
    verdict reads `ctxOfBytes p.ae m q = ⟨p.ae, key, tagLen, false⟩ = c`.
  `new`/`init`/`init_with_direction` establish it: `aead_chacha20_poly1305_init` (0x1003a94)
  stores the tag-length byte (`effTagLen`) at +568 and the key at +8..+40 (two `q` stores), the
  API stores `ctx->aead` at +0; nothing else of the object is read later.
  `cleanup` writes `NULL` to `ctx->aead` (the ChaCha20 `cleanup` method is a bare `ret`) and
  its contract asks nothing afterwards.
-/

open Arm64 ChachaPolyCt

namespace Q791.Ctx

theorem toNat_add_ofNat (q : BitVec 64) (i : Nat) (h : q.toNat + i < 2 ^ 64) :
    (q + BitVec.ofNat 64 i).toNat = q.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-- Every byte `q + i`, `i < 576`, of an object below `2^48` is a byte of `CtxObj q`. -/
theorem ctxObj_add {q : BitVec 64} (h0 : q ≠ 0#64) (hb : q.toNat + ctxSize ≤ 2 ^ 48) {i : Nat}
    (hi : i < ctxSize) : CtxObj q (q + BitVec.ofNat 64 i) := by
  unfold ctxSize at hb hi
  refine ⟨h0, ?_, ?_⟩ <;> rw [toNat_add_ofNat q i (by omega)] <;> (try unfold ctxSize) <;> omega

theorem readBytes_congr {m m' : Memory} {P : BitVec 64 → Prop}
    (h : ∀ a, P a → m'.read8 a = m.read8 a) (x : BitVec 64) (n : Nat)
    (hx : ∀ j, j < n → P (x + BitVec.ofNat 64 j)) : readBytes m' x n = readBytes m x n := by
  unfold readBytes
  apply List.map_congr_left
  intro j hj
  exact h _ (hx j (List.mem_range.1 hj))

theorem add_add_ofNat (q : BitVec 64) (a j : Nat) :
    q + BitVec.ofNat 64 a + BitVec.ofNat 64 j = q + BitVec.ofNat 64 (a + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxLeaf
/-!
# M16: helpers for the leaf-shaped API functions

`LeafFin s S' v`: the final states `S'` of a run from `s` that only wrote `x0 := v b` (and maybe
scratch registers it does not care about are untouched), and returned to `x30` with the entry
`sp`. From it: `LowEq` with any `Secrets.afterCall sec (x0 public) M`, `LeafPost`, `EnvKept`,
`ImageLoaded`. Also a load from readable (not writable) memory, `stepLdrR`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

/-- As `Q791.Assemble.nruns_of_reach`. -/
theorem nruns_of_reach {k : State → State} {W : Type} {s₁ s₂ : State} {SO : Secrets}
    {Post : W → State → State → Prop}
    (h : Q789.Reach k (pair s₁ s₂) (pair s₁ s₂) (fun S' => (∀ b, ImageLoaded (S' b)) ∧
      ∃ w : W, LowEq SO (S' false) (S' true) ∧
        ∀ b, EnvKept (pair s₁ s₂ b) (S' b) ∧ (S' b).dit = (pair s₁ s₂ b).dit ∧
          Post w (pair s₁ s₂ b) (S' b))) :
    ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (Q789.NStop s₁) s₁ s₁' tr₁ ∧
      RunTo (kernelProgram k) (Q789.NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
      ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
      ∃ w, LowEq SO s₁' s₂' ∧
        (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post w s₁ s₁') ∧
        (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post w s₂ s₂') := by
  obtain ⟨tr, S', hr, hc, he, hil, w, hlow, hp⟩ := h (fun _ => Nat.le_refl _)
  exact ⟨S' false, S' true, tr false, tr true, hr false, hr true, hc false, hc true, he,
    hil false, hil true, w, hlow, hp false, hp true⟩

/-- As `Q791.Assemble.pair_facts`. -/
theorem pair_facts {entry : BitVec 64} {S : Secrets} {Pre : State → Prop} {s₁ s₂ : State}
    (h1 : s₁.pc = entry) (h2 : s₁.status = .Running) (h3 : ImageLoaded s₁)
    (h4 : ImageLoaded s₂) (h5 : ¬ CallStop s₁ s₁) (h6 : ¬ CallStop s₂ s₂) (h7 : Pre s₁)
    (h8 : Pre s₂) (h9 : LowEq S s₁ s₂) :
    (∀ b, (pair s₁ s₂ b).pc = entry) ∧ (∀ b, (pair s₁ s₂ b).status = .Running) ∧
      (∀ b, ImageLoaded (pair s₁ s₂ b)) ∧ (∀ b, ¬ CallStop (pair s₁ s₂ b) (pair s₁ s₂ b)) ∧
      (∀ b, Pre (pair s₁ s₂ b)) ∧ LowEq S (pair s₁ s₂ false) (pair s₁ s₂ true) := by
  have hpc : s₂.pc = entry := h9.2.2.2.2.2.2.2.2.1 ▸ h1
  have hst : s₂.status = .Running := h9.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h2
  refine ⟨?_, ?_, ?_, ?_, ?_, h9⟩ <;> intro b <;> cases b <;> assumption

theorem imageLoaded_of_mem {s s' : State} (h : ImageLoaded s) (e : s'.mem = s.mem) :
    ImageLoaded s' := by
  unfold ImageLoaded at h ⊢; rw [e]; exact h

/-- `ldr` (no write-back) from readable memory. -/
theorem stepLdrR {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- The `.rodata` byte at `a` (inside the first, read-only segment) as loaded. -/
theorem rodata_byte {s : State} (h : ImageLoaded s) (i : Nat) (hi : i < 0x1000) :
    IsReadable s.mem (0x1000000#64 + BitVec.ofNat 64 i) ∧
      s.mem.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨⟨⟨_, h1, rfl⟩, h2⟩, h3⟩

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxApi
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

/-- The object's bytes are read-write. -/
theorem obj_rw (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p sh s) (hobj : ObjOk p)
    (h0 : p.q ≠ 0#64) (hb : p.q.toNat + ctxSize ≤ 2 ^ 48) : RwN s.mem p.q ctxSize := by
  intro i hi
  obtain ⟨_, e, he, _, hine⟩ := hobj
  exact ((hH.live _ _ _ _ _ _ _ (apiPre_parts hA).1).2 e he).2 _
    (hine _ (ctxObj_add h0 hb hi)) |>.1

theorem read64_ctx {c : Ctx} (h : CtxHolds CInv env p c s) : s.mem.read64 p.q = aeadWord p := by
  obtain ⟨⟨_, _, hz, hl⟩, hae, _, hze⟩ := h
  unfold aeadWord
  cases hp : p.zeroed
  · rw [hp] at hze; rw [(hl hze).1, hae]; rfl
  · rw [hp] at hze; rw [hz hze]; rfl

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxFin
/-!
# M16: the end of an API function that wrote its stack frame and its object

`RegFin s S' W`: the final states `S'` of runs from `s` that wrote only bytes of `W` (stack below
the entry `sp`, the context object), restored `sp`, `x0` and the callee-saved registers, and
returned to `x30`. From it: `LowEq` with `Secrets.afterCall sec (x0 public) M` for `W ⊆ M`,
`AbiReturn`, `Quiet`, `ImageLoaded`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789 Q789.SealErr

/-- Two 8-byte ranges apart as numbers (below `2^48`) are `Apart`. -/
theorem apart_of_lt {x a : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 48) (ha : a.toNat + 8 ≤ 2 ^ 48)
    (h : x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat) : Apart x 8 a 8 := by
  intro i hi
  unfold Off
  have e1 : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_of_q806x _ _ (by omega)
  rw [BitVec.toNat_sub, e1]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + (x.toNat + i) = (x.toNat + i - a.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxCleanup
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

theorem exec_blr' (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.blr (.gpr n)) s
      = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.regs.read n } := by
  simp [execInstPure, CpuState.readReg64, CpuState.writeReg64, CpuState.setPC, hn]

theorem exec_cbz_nz' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem exec_cbz_z' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem spAligned_of' {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of_q806x _ h

theorem rodata_canRead {s : State} (h : ImageLoaded s) (i n : Nat) (hi : i + n ≤ 0x1000) :
    s.mem.canRead (0x1000000#64 + BitVec.ofNat 64 i) n = true := by
  apply canRead_r
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (rodata_byte h (i + j) (by omega)).1

theorem rodata_read64 {s : State} (h : ImageLoaded s) (i : Nat) (hi : i + 8 ≤ 0x1000) :
    s.mem.read64 (0x1000000#64 + BitVec.ofNat 64 i) =
      scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i := by
  have k : ∀ j, j < 8 → s.mem.read8 (0x1000000#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
      scriptElfAt (i + j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (rodata_byte h (i + j) (by omega)).2
  unfold Mem.read64
  have k0 := k 0 (by omega)
  rw [BitVec.add_zero, Nat.add_zero] at k0
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, BitVec.add_zero, k0,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, k 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, k 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, k 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, k 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, k 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, k 7 (by omega)]

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxGetIv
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

/-- `CInv` reads only bytes of the object. -/
theorem cinv_of_read8 {env : HeapEnv} {q : BitVec 64} {c : Ctx} {s s' : State}
    (hc : CInv env q c s) (hr : ∀ a, CtxObj q a → s'.mem.read8 a = s.mem.read8 a) :
    CInv env q c s' := by
  obtain ⟨h0, hb, hz, hl⟩ := hc
  have h64 : s'.mem.read64 q = s.mem.read64 q :=
    Q789.read64_congr hr q (fun i hi => ctxObj_add h0 hb (by unfold ctxSize; omega))
  refine ⟨h0, hb, fun h => h64.trans (hz h), fun h => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hl h
  refine ⟨h64.trans e1, ?_, ?_, e4⟩
  · rw [← e2]
    apply readBytes_congr hr
    intro j hj
    have e : q + ctxKeyOff + BitVec.ofNat 64 j = q + BitVec.ofNat 64 (8 + j) :=
      add_add_ofNat q 8 j
    rw [e]; exact ctxObj_add h0 hb (by unfold ctxSize; omega)
  · rw [← e3, show q + ctxTagLenOff = q + BitVec.ofNat 64 568 from rfl]
    rw [hr _ (ctxObj_add h0 hb (by unfold ctxSize; omega))]

theorem reach_named {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (h : ∀ U, U = S → Reach k s₀ U Q) : Reach k s₀ S Q := h S rfl

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q798.SealvAcc
/-!
# q798 `EVP_AEAD_CTX_sealv` (M16 `CtxOk.sealv`): the plan, and `ApiPost` from inner calls

## Plan

`EVP_AEAD_CTX_sealv` (0x10054d8-0x1005687), frame `B = sp - 80` (`[B+16]` x29, `[B+24]` x30,
`[B+32]` x24, `[B+40]` x23, `[B+48]` x22, `[B+56]` x21, `[B+64]` x20, `[B+72]` x19; `x29 = B+16`;
the stack arguments `advAt`, `num_aadvec` at `B+80`), callee-saved copies `x19 = out_tag_len`,
`x20 = max_out_tag_len`, `x21 = out_tag`, `x22 = num_iovec`, `x23 = iovec`, `x24 = 24 num_iovec`.

Paths (all branches are on public data: the argument arrays, lengths, the method's status):
1. prologue (0x10054d8-0x1005508), then `SealvLoop`:
   - loop 1 (0x100551c-0x100552c): `IsValid(iovecs)`, overflow of the length sum exits to
     0x10055b8 (`TOO_LARGE`);
   - loop 2 (0x1005544-0x1005554): the same for the AD chunks;
   - loop 3 (0x1005574-0x1005598): `check_iovec_internal_alias`; under `ApiPre` (each iovec's
     output is disjoint from its input or starts at it) the error exit 0x100559c is never taken.
2. `SealvCall`: 0x1005638 loads `ctx->aead` (`aeadAddr p.ae`, public by `CInv`) and
   `aead->sealv = glueSealAddr p.ae` (`.rodata`, non-null: 0x100566c never taken), stores the AD
   span as the method's stack arguments, `blr x10`: M13's contract `hS env p.ae` with
   `p' = {p with sec := callSec}` (`GluePre` from `CInv` and loops 1-2); its `ApiPost` composes
   (`acc_meth`). `cbz w0`: status 1 goes to the epilogue (`*out_tag_len = tagLen ≤ tag.2`),
   status 0 to the cleanup tail 0x10055d4.
3. `SealvErr`: 0x10055b8 sets up `ERR_put_error(30, 0, 117, file, 336)` (`ErrOk.put`,
   `acc_put`), then the cleanup tail.
4. `SealvTail`: 0x10055d4: `memset(iov[j].out, 0, iov[j].len)` for each nonzero length (loop
   0x10055e0-0x1005600, `MemOk.memset`), `memset(out_tag, 0, max_out_tag_len)` if nonzero,
   `*out_tag_len = 0`, `w0 = 0`; all quiet (`acc_quiet`).
5. `SealvEpi`: 0x1005620 restores x19-x24, x29, x30, `sp`, `ret`: `acc_final` gives `ApiPost`,
   `ObjKept`, `EnvKept`; `CtxKept` from `ObjKept` (`cinv_of_read8`); `LowEq` from the running
   secret bound `CS` and the restored registers.

Order of composition: `Acc` lemmas (this file) → epilogue → tail → error path → method call →
loops → the theorem `ctx_sealv` (`Sealv.lean`).

## This file

`Acc`: `ApiPost` without the return, with `ObjKept` and `EnvKept`, from the entry `s₀` to a
state inside the function after inner calls. `acc_quiet` (own steps and leaf calls),
`acc_put` (one `ERR_put_error`), `acc_meth` (a call of an `ApiPre`/`ApiPost` method on the same
public parameter but its own secrets, with the same outputs and cells), `acc_final`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State} {w : Live × List (BitVec 32)}

theorem acc_final {s : State} (h : Acc HInv EInv env p sh w s₀ s) (hret : AbiReturn s₀ s) :
    ApiPost HInv EInv env p sh [] w s₀ s ∧ ObjKept p.q s₀ s ∧ EnvKept s₀ s :=
  ⟨⟨⟨hret, h.1⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem objKept_trans {q : BitVec 64} {s₁ s₂ s₃ : State} (h₁ : ObjKept q s₁ s₂)
    (h₂ : ObjKept q s₂ s₃) : ObjKept q s₁ s₃ :=
  fun a ha => (h₂ a ha).trans (h₁ a ha)

/-- Own steps and leaf calls after `Acc`. -/
theorem acc_quiet (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) {s₁ s₂ : State}
    (h : Acc HInv EInv env p sh w s₀ s₁) (hq : Quiet (GW p sh s₀) s₁ s₂) :
    Acc HInv EInv env p sh w s₀ s₂ := by
  obtain ⟨⟨hmf, hpk, o1, o2, o3, o4, o5, o6, o7⟩, hON, hfresh, hHI, hEI, hok, hek⟩ := h
  have hq' := hq
  obtain ⟨qmf, qpk, qos, qtp⟩ := hq'
  have hNfacts : ∀ a, InLive w.1 a → ¬ env.others a ∧ ¬ InLive p.L a := by
    rintro a ⟨e, he, hin⟩
    obtain ⟨_, _, _, _, hall⟩ := hfresh e (by simpa using he)
    exact ⟨(hall a hin).2.2.1, (hall a hin).2.1⟩
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, by rw [qos]; exact o1, by rw [qos]; exact o2,
    by rw [qos]; exact o3, by rw [qos]; exact o4, by rw [qos]; exact o5, by rw [qos]; exact o6,
    by rw [qos]; exact o7⟩, hON, fun e he => ?_, ?_, ?_,
    objKept_trans hok (objKept_quiet hH hpre hobj hq), envKept_trans hek (envKept_quiet hH hpre hq)⟩
  · have hg : ¬ GW p sh s₀ a := fun hg => ha (heapCallFp_of_gw hg)
    exact ⟨by rw [(qmf a hg).1, (hmf a ha).1], by rw [(qmf a hg).2.1, (hmf a ha).2.1],
      by rw [(qmf a hg).2.2, (hmf a ha).2.2]⟩
  · exact ⟨by rw [(qpk a trivial).1, (hpk a ha).1], by rw [(qpk a trivial).2, (hpk a ha).2]⟩
  · obtain ⟨h0, hn, hal, hb, hall⟩ := hfresh e he
    refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
    obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
    exact ⟨isRw_of_kept (qpk a trivial).1 (qpk a trivial).2 hrw, hnl, hno, hni⟩
  · exact hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre
      (fun a h => inLive_append.2 (Or.inl (inLive_append.2 (Or.inl h)))) hq)
  · exact hErr.frame _ _ _ _ _ hEI (errFrame_of_quiet hH hpre hNfacts hq)

/-- A quiet segment, then one `ERR_put_error`. -/
theorem acc_put (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ : State} {sec' : Secrets} {lib reason : Nat} {Q' : List (BitVec 32)} {N : Live}
    (hq1 : Quiet (GW p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hput : ErrCallPost HInv EInv env (putArgs p sec' lib reason) Q' N s₁ s₂)
    (henv : EnvKept s₁ s₂) :
    Acc HInv EInv env p sh (N, Q') s₀ s₂ := by
  have hHI0 := hpre.1
  have hq1' := hq1
  obtain ⟨hmf1, hpk1, hos1, htp1⟩ := hq1'
  obtain ⟨hhp, hON, hfresh, hHI2, hEI2⟩ := hput
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  have hfp : ∀ a, HeapCallFp env p.L p.stackLo s₁ (fun a => ErrStatic a ∨ InLive p.O a) a →
      HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
        ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
    intro a h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  refine ⟨⟨?_, ?_, by rw [hbsP, hos1], by rw [hfsP, hos1], by rw [htrP, hos1],
    by rw [hsaP, hos1], by rw [hssP, hos1], by rw [hsmP, hos1], by rw [hspP, hos1]⟩,
    hON, fun e he => hfresh e (by simpa using he), ?_, hEI2, ?_,
    envKept_trans (envKept_quiet hH hpre hq1) henv⟩
  · intro a ha
    have hg : ¬ GW p sh s₀ a := fun hg => ha (heapCallFp_of_gw hg)
    have h1 := hmf1 a hg
    have h2 := hmfP a (fun h => ha (hfp a h))
    exact ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], by rw [h2.2.2, h1.2.2]⟩
  · intro a ha
    have h2 := hpkP a ha
    exact ⟨by rw [h2.1, (hpk1 a trivial).1], by rw [h2.2, (hpk1 a trivial).2]⟩
  · by_cases hN : N = []
    · subst hN; simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using hHI2
    · simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst, hN] using hHI2
  · intro a ha
    have hng := not_gw_ctx hH hpre hobj ha
    obtain ⟨_, e, he, heO, hine⟩ := hobj
    have hlive := hH.live _ _ _ _ _ _ _ hHI0
    have hae := (hlive.2 e he).2 a (hine a ha)
    have hnput : ¬ HeapCallFp env p.L p.stackLo s₁ (fun a => ErrStatic a ∨ InLive p.O a) a := by
      rintro (h | h | h | h | h)
      · exact h.1 ⟨e, he, hine a ha⟩
      · exact hae.2.2 (heapStatic_image h)
      · exact hng (Or.inl ⟨h.1, by have := h.2; omega⟩)
      · exact hae.2.2 (errno_image h)
      · rcases h with h | ⟨f, hf, hinf⟩
        · exact hae.2.2 (errStatic_image h)
        · have hne : e ≠ f := fun h => heO (h ▸ hf)
          rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h | h
          · exact h a (hine a ha) hinf
          · exact h a hinf (hine a ha)
    rw [(hmfP a hnput).2.2, (hmf1 a hng).2.2]

/-- A quiet segment, then a call of a method meeting `ApiPost` for `p'` (the same public
parameter except its secrets) and a shape with the same outputs and cells, keeping the object. -/
theorem acc_meth (hH : HeapOk prog HInv)
    (hpre : ApiPre HInv EInv env p sh s₀)
    {p' : ApiArgs} {sh' : Shape} (hL : p'.L = p.L) (hR : p'.R = p.R) (hb : p'.b = p.b)
    (hn : p'.n = p.n) (ht : p'.t = p.t) (hO : p'.O = p.O) (hq : p'.q = p.q)
    (hlo : p'.stackLo = p.stackLo)
    (hsh : sh'.outs ++ sh'.cells.map cellBuf = sh.outs ++ sh.cells.map cellBuf)
    {s₁ s₂ : State} (hq1 : Quiet (GW p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hpost : ApiPost HInv EInv env p' sh' [] w s₁ s₂) (henv : EnvKept s₁ s₂)
    (hok : ObjOk p → ObjKept p'.q s₁ s₂) (hobj : ObjOk p) :
    Acc HInv EInv env p sh w s₀ s₂ := by
  have hq1' := hq1
  obtain ⟨hmf1, hpk1, hos1, htp1⟩ := hq1'
  obtain ⟨hhp, hON, hfresh, hHI2, hEI2⟩ := hpost
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  rw [hL, hlo, hO, hq, hsh] at hmfP
  rw [hL] at hpkP hfresh
  rw [hO] at hON hEI2
  rw [hL, hR, hb, hn, ht] at hHI2
  have hfp : ∀ a, HeapCallFp env p.L p.stackLo s₁ (fun a => ErrStatic a ∨ InLive p.O a ∨
      CtxObj p.q a ∨ ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a →
      HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
        ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
    intro a h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  refine ⟨⟨?_, ?_, by rw [hbsP, hos1], by rw [hfsP, hos1], by rw [htrP, hos1],
    by rw [hsaP, hos1], by rw [hssP, hos1], by rw [hsmP, hos1], by rw [hspP, hos1]⟩,
    hON, hfresh, hHI2, hEI2, ?_, envKept_trans (envKept_quiet hH hpre hq1) henv⟩
  · intro a ha
    have hg : ¬ GW p sh s₀ a := fun hg => ha (heapCallFp_of_gw hg)
    have h1 := hmf1 a hg
    have h2 := hmfP a (fun h => ha (hfp a h))
    exact ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], by rw [h2.2.2, h1.2.2]⟩
  · intro a ha
    have h2 := hpkP a ha
    exact ⟨by rw [h2.1, (hpk1 a trivial).1], by rw [h2.2, (hpk1 a trivial).2]⟩
  · have h2 := hok hobj
    rw [hq] at h2
    exact objKept_trans (objKept_quiet hH hpre hobj hq1) h2

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvBase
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

theorem returnSites_sealv :
    returnSites ctxSealvAddr = [0x1003390#64, 0x1005490#64, 0x100572c#64] := by decide +kernel

theorem site_put : (0x10055d4#64 : BitVec 64) ∈ returnSites errPutAddr := by decide +kernel
theorem site_set1 : (0x1005600#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel
theorem site_set2 : (0x1005618#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel
theorem site_meth (ae : Aead) : (0x1005660#64 : BitVec 64) ∈ returnSites (glueSealAddr ae) := by
  cases ae <;> decide +kernel

/-- `aead->sealv` of both static `EVP_AEAD`s. -/
theorem sealv_slot (ae : Aead) : ∃ i, i + 8 ≤ 0x1000 ∧
    aeadAddr ae + 0x28#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧
    scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i =
      glueSealAddr ae := by
  cases ae
  · exact ⟨0x348, by omega, by decide, by decide⟩
  · exact ⟨0x390, by omega, by decide, by decide⟩

theorem glueSealAddr_ne (ae : Aead) : glueSealAddr ae ≠ 0#64 := by cases ae <;> decide

/-! ## Secret bounds -/

/-! ## Entry facts -/

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.spn (H : Hyp HInv EInv env p s B) (b : Bool) : (s b).sp.toNat = B.toNat + 80 := by
  rw [H.sp b]; exact toNat_add_of_q806x _ 80 (by have := H.h48; omega)

theorem Hyp.hra (H : Hyp HInv EInv env p s B) (b : Bool) (x : BitVec 64)
    (h1 : 0x10054d8 ≤ x.toNat) (h2 : x.toNat < 0x1005688) : x ≠ (s b).regs.read 30 := by
  intro e
  have hm := H.ra b
  rw [returnSites_sealv, ← e] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> simp at h1 h2

theorem Hyp.x30 (H : Hyp HInv EInv env p s B) : ¬ p.sec.regs 30 :=
  (apiPre_parts (H.A false)).2.2.2

theorem Hyp.stkOk (H : Hyp HInv EInv env p s B) (b : Bool) :
    StackOk p.stackLo 24656 (s b) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h

theorem Hyp.stkO (H : Hyp HInv EInv env p s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + 80#64) a) : env.others a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := H.A b
  exact h a (by rw [H.sp b]; exact ha)

theorem Hyp.stkRw (H : Hyp HInv EInv env p s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + 80#64) a) : IsRw (s b).mem a ∧ ¬ InImage a :=
  (H.stkOk b).2.2 a (by rw [H.sp b]; exact ha)

/-- A byte of the frame. -/
theorem Hyp.frame (H : Hyp HInv EInv env p s B) {a : BitVec 64} (ha : InRange B 80 a) :
    stackBelow p.stackLo (B + 80#64) a := by
  have := H.lo; have := H.h48
  unfold InRange at ha; unfold stackBelow
  rw [toNat_add_of_q806x _ 80 (by omega)]; omega

theorem Hyp.frameB (H : Hyp HInv EInv env p s B) (o : Nat) (ho : o < 80) :
    InRange B 80 (B + BitVec.ofNat 64 o) := by
  have := H.h48
  unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega

theorem Hyp.rwF (H : Hyp HInv EInv env p s B) (b : Bool) (o n : Nat) (h : o + n ≤ 80) :
    RwN (s b).mem (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (H.stkRw b _ (H.frame (H.frameB (o + i) (by omega)))).1

theorem Hyp.inF (H : Hyp HInv EInv env p s B) (o n : Nat) (h : o + n ≤ 80) :
    InSet (InRange B 80) (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact H.frameB (o + i) (by omega)

/-- Off the image: the frame. -/
theorem Hyp.frameImg (H : Hyp HInv EInv env p s B) (a : BitVec 64) (ha : InRange B 80 a) :
    ¬ InImage a := (H.stkRw false a (H.frame ha)).2

/-- The argument registers. -/
theorem Hyp.args (H : Hyp HInv EInv env p s B) (b : Bool) :
    (s b).regs.read 0#5 = p.q ∧ (s b).regs.read 1#5 = p.iovAt ∧
    (s b).regs.read 2#5 = len64 p.iov.length ∧ (s b).regs.read 3#5 = p.tag.1 ∧
    (s b).regs.read 4#5 = p.cell ∧ (s b).regs.read 5#5 = len64 p.tag.2 ∧
    (s b).regs.read 6#5 = p.nonce.1 ∧ (s b).regs.read 7#5 = len64 p.nonce.2 := by
  obtain ⟨_, ⟨ha, _⟩, _, _⟩ := apiPre_parts (H.A b)
  refine ⟨ha 0 (by simp [sealvShapeL, sealvShape]) (by omega) (by simp [sealvShapeL, sealvShape]),
    ha 1 (by simp [sealvShapeL, sealvShape]) (by omega) (by simp [sealvShapeL, sealvShape]),
    ha 2 (by simp [sealvShapeL, sealvShape]) (by omega) (by simp [sealvShapeL, sealvShape]),
    ha 3 (by simp [sealvShapeL, sealvShape]) (by omega) (by simp [sealvShapeL, sealvShape]),
    ha 4 (by simp [sealvShapeL, sealvShape]) (by omega) (by simp [sealvShapeL, sealvShape]),
    ha 5 (by simp [sealvShapeL, sealvShape]) (by omega) (by simp [sealvShapeL, sealvShape]),
    ha 6 (by simp [sealvShapeL, sealvShape]) (by omega) (by simp [sealvShapeL, sealvShape]),
    ha 7 (by simp [sealvShapeL, sealvShape]) (by omega) (by simp [sealvShapeL, sealvShape])⟩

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

/-- The stack arguments. -/
theorem Hyp.stackArgs (H : Hyp HInv EInv env p s B) (b : Bool) :
    (s b).mem.read64 (B + 80#64) = p.advAt ∧
    (s b).mem.read64 (B + 80#64 + 8#64) = len64 p.adv.length := by
  obtain ⟨_, ⟨_, ha⟩, _, _⟩ := apiPre_parts (H.A b)
  have h0 := ha 0 (by simp [sealvShapeL, sealvShape])
  have h1 := ha 1 (by simp [sealvShapeL, sealvShape])
  simp only [sealvShapeL, sealvShape] at h0 h1
  rw [H.sp b] at h0 h1
  refine ⟨?_, ?_⟩
  · have := read64_of_readLe h0
    rw [BitVec.add_zero] at this
    rw [this]
    simp
  · have := read64_of_readLe h1
    rw [this]
    apply BitVec.eq_of_toNat_eq
    simp [len64]

theorem Hyp.cinv (H : Hyp HInv EInv env p s B) (b : Bool) :
    ∃ c, Q791.Ctx.CInv env p.q c (s b) ∧ c.aead = p.ae ∧ c.tagLen = p.tagLen ∧
      c.zeroed = false := by
  obtain ⟨c, h1, h2, h3, h4⟩ := H.ctx b
  exact ⟨c, h1, h2, h3, h4.trans H.z⟩

end

/-! ## The invariant before any call -/

/-- `G` across own steps that write only scratch registers and the flags. -/
theorem G.regs {p : ApiArgs} {s : Bool → State} {B : BitVec 64} {X X' : Bool → State}
    (h : G p s B X) (hg : Good X')
    (hm : ∀ b, (X' b).mem = (X b).mem) (hsp : ∀ b, (X' b).sp = (X b).sp)
    (hos : ∀ b, (X' b).os = (X b).os) (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0)
    (hv : ∀ b, (X' b).vregs = (X b).vregs) (hf : ∀ b, (X' b).fpsr = (X b).fpsr)
    (he : ∀ b, (X' b).exclFails = (X b).exclFails)
    (hr : ∀ b i, GReg i → (X' b).regs.read i = (X b).regs.read i) : G p s B X' := by
  refine ⟨hg, fun b => (hsp b).trans (h.sp b), fun b => by rw [hm b]; exact h.mem b,
    fun b => by rw [hm b]; exact h.slot b, fun b => (hos b).trans (h.os b),
    fun b => (htp b).trans (h.tp b), fun b => (hv b).trans (h.vregs b),
    fun b => (hf b).trans (h.fpsr b), fun b => (he b).trans (h.excl b),
    fun b => (hr b _ (Or.inl rfl)).trans (h.r0 b),
    fun b => (hr b _ (Or.inr (Or.inl rfl))).trans (h.r6 b),
    fun b => (hr b _ (Or.inr (Or.inr (Or.inl rfl)))).trans (h.r7 b),
    fun b => (hr b _ (Or.inr (Or.inr (Or.inr (by decide))))).trans (h.r19 b),
    fun b => (hr b _ (Or.inr (Or.inr (Or.inr (by decide))))).trans (h.r20 b),
    fun b => (hr b _ (Or.inr (Or.inr (Or.inr (by decide))))).trans (h.r21 b),
    fun b => (hr b _ (Or.inr (Or.inr (Or.inr (by decide))))).trans (h.r22 b),
    fun b => (hr b _ (Or.inr (Or.inr (Or.inr (by decide))))).trans (h.r23 b),
    fun b => (hr b _ (Or.inr (Or.inr (Or.inr (by decide))))).trans (h.r24 b),
    fun b => (hr b _ (Or.inr (Or.inr (Or.inr (by decide))))).trans (h.r29 b),
    fun b i hi => ?_⟩
  have : GReg i := by
    right; right; right
    rcases hi with ⟨h1, -⟩ | rfl | rfl
    · omega
    · decide
    · decide
  exact (hr b i this).trans (h.keep b i hi)

/-! ## The invariant after an inner call -/

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvEpi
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

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}

/-- The frame stays read-write after inner calls. -/
theorem Hc.rwF (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) (b : Bool) (o n : Nat) (h : o + n ≤ 80) :
    RwN (T b).mem (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf := H.frame (H.frameB (o + i) (by omega))
  have hk := (hT.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
  exact isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1

theorem lowEq_mono {S T : Secrets} (h : Secrets.Sub S T) {s₁ s₂ : State} (hl : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hvl, hvh, hf, hm⟩ := h
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, rest⟩ := hl
  exact ⟨fun i hi => lreg i (fun h' => hi (hr i h')), fun i hi => lvlo i (fun h' => hi (hvl i h')),
    fun i hi => lvhi i (fun h' => hi (hvh i h')), fun hi => lfl (fun h' => hi (hf h')), lperm, lvm,
    fun a ha => lmem a (fun h' => ha (hm a h')), rest⟩

end

set_option maxHeartbeats 4000000 in
/-- The epilogue. -/
theorem epi {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : Hc HInv EInv env p s B w T)
    (hpc : ∀ b, (T b).pc = 0x1005620#64) {v : BitVec 64} (h0 : ∀ b, (T b).regs.read 0#5 = v)
    (hv : v.setWidth 32 ≠ 0#32 → ∀ b, readLe (T b).mem p.cell 8 ≤ p.tag.2) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hal := H.al
  have h48 := H.h48
  have e72 : B + 0x40#64 + 8#64 = B + 72#64 := by rw [BitVec.add_assoc]; rfl
  have e56 : B + 0x30#64 + 8#64 = B + 56#64 := by rw [BitVec.add_assoc]; rfl
  have e40 : B + 0x20#64 + 8#64 = B + 40#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : B + 0x10#64 + 8#64 = B + 24#64 := by rw [BitVec.add_assoc]; rfl
  have rw8 := fun b o (h : o + 8 ≤ 80) => Hc.rwF H hT b o 8 h
  -- ldp x20, x19, [sp, #0x40]
  refine stepLdp 0x1005620#64 0x4620 20#5 19#5 (.Offset .sp 0x40#64) (B + 0x40#64)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl hT.good hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x40#64) (fun b => ea_sp (hT.sp b) 0x40#64) (fun b => rw8 b 64 (by omega))
    (fun b => by rw [e72]; exact rw8 b 72 (by omega)) (fun b => (hT.slot b).2.2.2.2.2.2.1)
    (fun b => by rw [e72]; exact (hT.slot b).2.2.2.2.2.2.2) ?_
  -- ldp x22, x21, [sp, #0x30]
  refine stepLdp 0x1005624#64 0x4624 22#5 21#5 (.Offset .sp 0x30#64) (B + 0x30#64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x30#64) (fun b => ea_sp (hT.sp b) 0x30#64) (fun b => rw8 b 48 (by omega))
    (fun b => by rw [e56]; exact rw8 b 56 (by omega)) (fun b => (hT.slot b).2.2.2.2.1)
    (fun b => by rw [e56]; exact (hT.slot b).2.2.2.2.2.1) ?_
  -- ldp x24, x23, [sp, #0x20]
  refine stepLdp 0x1005628#64 0x4628 24#5 23#5 (.Offset .sp 0x20#64) (B + 0x20#64)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x20#64) (fun b => ea_sp (hT.sp b) 0x20#64) (fun b => rw8 b 32 (by omega))
    (fun b => by rw [e40]; exact rw8 b 40 (by omega)) (fun b => (hT.slot b).2.2.1)
    (fun b => by rw [e40]; exact (hT.slot b).2.2.2.1) ?_
  -- ldp x29, x30, [sp, #0x10]
  refine stepLdp 0x100562c#64 0x462c 29#5 30#5 (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x10#64) (fun b => ea_sp (hT.sp b) 0x10#64) (fun b => rw8 b 16 (by omega))
    (fun b => by rw [e24]; exact rw8 b 24 (by omega)) (fun b => (hT.slot b).1)
    (fun b => by rw [e24]; exact (hT.slot b).2.1) ?_
  -- add sp, sp, #0x50
  have hspA : ∀ b, ((T b).sp + (0x050#12 : BitVec 12).zeroExtend 64).toNat ≤ (s b).sp.toNat := by
    intro b
    rw [hT.sp b, H.spn b,
      show (0x050#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 80 from rfl,
      toNat_add_of_q806x _ _ (by omega)]; exact Nat.le_refl _
  refine stepA_q806x 0x1005630#64 0x4630 (.addSubImm .W64 .ADD .sp .sp 0x050#12 false)
    (fun _ t => { t with sp := t.sp + (0x050#12 : BitVec 12).zeroExtend 64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_addsp _ _) ?_ (hspf := fun b _ => hspA b)
  -- ret
  refine stepA_q806x 0x1005634#64 0x4634 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sM : ∀ b, (S' b).mem = (T b).mem := fun b => by subst hS'; rfl
  have sS : ∀ b, (S' b).sp = (s b).sp := fun b => by
    subst hS'; show (T b).sp + _ = _; rw [hT.sp b, H.sp b]; rfl
  have sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = true ∧ (S' b).os = (T b).os ∧
      (S' b).tpidrEl0 = (T b).tpidrEl0 ∧ (S' b).vregs = (T b).vregs ∧
      (S' b).fpsr = (T b).fpsr ∧ (S' b).exclFails = (T b).exclFails ∧
      (S' b).pstate = (T b).pstate := fun b => by
    subst hS'; exact ⟨(hT.good b).2.1, (hT.good b).2.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sP : ∀ b, (S' b).pc = (s b).regs.read 30#5 := fun b => by
    subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have sR : ∀ b (i : BitVec 5), (19 ≤ i.toNat ∧ i.toNat ≤ 24) ∨ i = 29#5 ∨ i = 30#5 →
      (S' b).regs.read i = (s b).regs.read i := by
    intro b i hi
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 29#5 ∨
        i = 30#5 := by
      rcases hi with ⟨h1, h2⟩ | h | h
      · have : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
            i.toNat = 24 := by omega
        rcases this with h | h | h | h | h | h
        · left; bv_omega
        · right; left; bv_omega
        · right; right; left; bv_omega
        · right; right; right; left; bv_omega
        · right; right; right; right; left; bv_omega
        · right; right; right; right; right; left; bv_omega
      · right; right; right; right; right; right; left; exact h
      · right; right; right; right; right; right; right; exact h
    subst hS'
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have sK : ∀ b (i : BitVec 5), (i.toNat ≤ 18 ∨ (25 ≤ i.toNat ∧ i.toNat ≤ 28) ∨ i = 31#5) →
      (S' b).regs.read i = (T b).regs.read i := by
    intro b i hi
    have n : ∀ j : BitVec 5, (19 ≤ j.toNat ∧ j.toNat ≤ 24) ∨ j = 29#5 ∨ j = 30#5 → i ≠ j := by
      rintro j hj rfl
      rcases hj with ⟨h1, h2⟩ | h1 | h1 <;> rcases hi with h | ⟨h3, h4⟩ | h <;> bv_omega
    subst hS'
    simp only [rd_write_q806x, n 19#5 (by decide), n 20#5 (by decide), n 21#5 (by decide),
      n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide), n 29#5 (by decide),
      n 30#5 (by decide), ↓reduceIte]
  have hret : ∀ b, AbiReturn (s b) (S' b) := by
    intro b
    refine ⟨(sF b).1, sP b, sS b, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
    · by_cases hc : (19 ≤ i.toNat ∧ i.toNat ≤ 24) ∨ i = 29#5 ∨ i = 30#5
      · exact sR b i hc
      · have h29 : i.toNat ≠ 29 := fun e => hc (Or.inr (Or.inl (by bv_omega)))
        have h19 : ¬ (19 ≤ i.toNat ∧ i.toNat ≤ 24) := fun e => hc (Or.inl e)
        rw [sK b i (Or.inr (Or.inl ⟨by omega, by omega⟩))]
        exact hT.keep b i (by omega) (by omega)
    · rw [(sF b).2.2.2.2.1]; exact hT.vlo b i h1 h2
  have hacc := fun b => acc_final (acc_quiet hH hErr (H.A b) H.obj (hT.acc b)
    ⟨fun a _ => by rw [sM b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [sM b]; exact ⟨rfl, rfl⟩,
      (sF b).2.2.1, (sF b).2.2.2.1⟩) (hret b)
  have hlT := hT.low
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩) ⟨fun b => imageLoaded_of_mem
    (hT.il b) (sM b), w, ?_, fun b => ⟨?_, by rw [(sF b).2.1, H.dit b], (hacc b).1,
      fun c h => cinv_of_read8 h (hacc b).2.1, (hacc b).2.1, fun hr => ?_⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [sS, sS]; exact lsp,
      by rw [sP, sP]; exact lreg 30 H.x30, by rw [(sF false).2.2.2.1, (sF true).2.2.2.1]; exact ttp,
      by rw [(sF false).2.2.2.2.2.1, (sF true).2.2.2.2.2.1]; exact tfpsr,
      by rw [(sF false).2.1, (sF true).2.1],
      by rw [(sF false).2.2.2.2.2.2.1, (sF true).2.2.2.2.2.2.1]; exact texcl,
      by rw [(sF false).1, (sF true).1],
      by rw [(sF false).2.2.1, (sF true).2.2.1]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0; rw [sK false _ (Or.inl (by decide)), sK true _ (Or.inl (by decide)), h0, h0]
      by_cases hc : (19 ≤ i.toNat ∧ i.toNat ≤ 24) ∨ i = 29#5 ∨ i = 30#5
      · rw [sR false i hc, sR true i hc]; exact lreg i hs
      rcases (by omega : i.toNat ≤ 18 ∨ (25 ≤ i.toNat ∧ i.toNat ≤ 28) ∨ i.toNat = 29 ∨
          i.toNat = 30 ∨ i.toNat = 31) with h | h | h | h | h
      · exact absurd (Or.inr ⟨h, h0⟩) hi
      · rw [sK false i (Or.inr (Or.inl h)), sK true i (Or.inr (Or.inl h)),
          hT.keep false i h.1 h.2, hT.keep true i h.1 h.2]
        exact lreg i hs
      · exact absurd (Or.inr (Or.inl (by bv_omega))) hc
      · exact absurd (Or.inr (Or.inr (by bv_omega))) hc
      · have e : i = 31#5 := by bv_omega
        rw [sK false i (Or.inr (Or.inr e)), sK true i (Or.inr (Or.inr e))]
        exact treg i (by rintro (h' | h'); exact hs h'; omega)
    · rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1]; exact tvlo i hi
    · rw [sM, sM]; exact tperm a
    · rw [sM, sM]; exact tvm a
    · rw [sM, sM]
      refine tmem a ?_
      intro h
      apply ha
      show p.sec.mem a ∨ ((∃ x ∈ (sealvShape p).outs, InBuf x a) ∨
        stackBelow p.stackLo (s false).sp a ∨ CtxObj p.q a ∨ False)
      rw [H.sp false]; exact h
  · exact (hacc b).2.2
  · rw [sM b]
    have e : retInt (S' b) = v.setWidth 32 := by
      unfold retInt
      rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, sK b _ (Or.inl (by decide)),
        h0 b]
    rw [e] at hr
    exact hv hr b

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvMem
/-!
# q798 `EVP_AEAD_CTX_sealv`: memory facts

What `ApiPre` gives about the buffers of `sealvShape`, and what survives inner calls (`Acc`):
the argument arrays are unchanged, caller memory keeps its permissions. Stores of the same value
in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

theorem read8_write64_cong (m m' : Memory) (a v x : BitVec 64)
    (h : (∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) → m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  by_cases h0 : x = a + 0#64; · simp [h0]
  by_cases h1 : x = a + 1#64; · simp [h1]
  by_cases h2 : x = a + 2#64; · simp [h2]
  by_cases h3 : x = a + 3#64; · simp [h3]
  by_cases h4 : x = a + 4#64; · simp [h4]
  by_cases h5 : x = a + 5#64; · simp [h5]
  by_cases h6 : x = a + 6#64; · simp [h6]
  by_cases h7 : x = a + 7#64; · simp [h7]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, if_false]
  apply h
  intro i hi e
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 e
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e
  · exact h5 e
  · exact h6 e
  · exact h7 e

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-! ## `ApiPre` of `sealvShape` -/

theorem Hyp.lt48 (H : Hyp HInv EInv env p s B) {x : Buf} (hx : x ∈ (sealvShape p).all) :
    x.1.toNat + x.2 ≤ 2 ^ 48 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h x hx

theorem Hyp.bufs (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (sealvShape p).all) {a : BitVec 64} (ha : InBuf x a) :
    CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo (s b).sp a ∧
      ¬ StackArgBytes (s b) ((sealvShape p).args.length - 8) a ∧ ¬ CtxObj p.q a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.rdIn (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (sealvShape p).ins ++ (sealvShape p).arrays) {a : BitVec 64} (ha : InBuf x a) :
    IsReadable (s b).mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.rwOut (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (sealvShape p).outs ++ (sealvShape p).cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (s b).mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.dis (H : Hyp HInv EInv env p s B) {o x : Buf}
    (ho : o ∈ (sealvShape p).outs ++ (sealvShape p).ins)
    (hx : x ∈ (sealvShape p).cells.map cellBuf ++ (sealvShape p).arrays) : BufDisjoint o x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h o ho x hx

theorem Hyp.disCA (H : Hyp HInv EInv env p s B) {c : BitVec 64}
    (hc : c ∈ (sealvShape p).cells) {x : Buf} (hx : x ∈ (sealvShape p).arrays) :
    BufDisjoint (cellBuf c) x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h c hc x hx

theorem mem_all_of_outs {x : Buf} (hx : x ∈ (sealvShape p).outs) : x ∈ (sealvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hx))

theorem mem_all_of_ins {x : Buf} (hx : x ∈ (sealvShape p).ins) : x ∈ (sealvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))

theorem mem_all_of_arrays {x : Buf} (hx : x ∈ (sealvShape p).arrays) :
    x ∈ (sealvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inr hx

theorem mem_all_cell : cellBuf p.cell ∈ (sealvShape p).all := by
  unfold Shape.all; simp [sealvShape]

theorem mem_outs_iov {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).outBuf ∈ (sealvShape p).outs := by
  simp only [sealvShape, List.mem_append, List.mem_map]
  exact Or.inl ⟨_, List.getElem_mem hj, rfl⟩

theorem mem_outs_tag : p.tag ∈ (sealvShape p).outs := by simp [sealvShape]

theorem mem_arr_iov : (p.iovAt, 24 * p.iov.length) ∈ (sealvShape p).arrays := by
  simp [sealvShape, vecArrays]

theorem mem_arr_adv : (p.advAt, 16 * p.adv.length) ∈ (sealvShape p).arrays := by
  simp [sealvShape, vecArrays]

/-- Caller memory: off the image, off the queue's blocks. -/
theorem callerMem_facts (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (h : CallerMem env p.L p.O a) :
    ¬ InImage a ∧ ¬ InLive p.O a ∧ (env.others a ∨ InLive p.L a) := by
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  have hOL := (H.A false).2.2.1
  rcases h with ⟨⟨e, he, hin⟩, hnO⟩ | ho
  · exact ⟨((hlive e he).2 a hin).2.2, hnO, Or.inr ⟨e, he, hin⟩⟩
  · refine ⟨env.others_offImage a ho, ?_, Or.inl ho⟩
    rintro ⟨e, he, hin⟩
    exact ((hlive e (hOL e he)).2 a hin).2.1 ho

/-- The argument arrays are outside every inner call's footprint. -/
theorem Hyp.notFpArr (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) (b : Bool)
    {x : Buf} (hx : x ∈ (sealvShape p).arrays) {a : BitVec 64} (ha : InBuf x a) :
    ¬ HeapCallFp env p.L p.stackLo (s b) (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ y ∈ (sealvShape p).outs ++ (sealvShape p).cells.map cellBuf, InBuf y a) a := by
  obtain ⟨hcm, hns, -, hnc⟩ := H.bufs b (mem_all_of_arrays hx) ha
  obtain ⟨hni, hnO, hoL⟩ := callerMem_facts hH H hcm
  rintro (⟨h1, h2, -⟩ | h | h | h | h | h | h | ⟨y, hy, hiny⟩)
  · rcases hoL with h | h
    · exact h2 h
    · exact h1 h
  · exact hni (heapStatic_image h)
  · exact hns h
  · exact hni (errno_image h)
  · exact hni (errStatic_image h)
  · exact hnO h
  · exact hnc h
  · rcases List.mem_append.1 hy with hy | hy
    · exact H.dis (List.mem_append_left _ hy) (List.mem_append_right _ hx) a hiny ha
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      exact H.disCA hc hx a hiny ha

end

/-! ## After inner calls -/

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}

theorem Hc.permC (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) (b : Bool) {a : BitVec 64} (h : CallerMem env p.L p.O a) :
    (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
  (hT.acc b).1.2.1 a (by
    rcases (callerMem_facts hH H h).2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, id⟩)

theorem Hc.rwOut (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) (b : Bool) {x : Buf}
    (hx : x ∈ (sealvShape p).outs ++ (sealvShape p).cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (T b).mem a := by
  have hall : x ∈ (sealvShape p).all := by
    rcases List.mem_append.1 hx with h | h
    · exact mem_all_of_outs h
    · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h)
  have hk := hT.permC hH H b (H.bufs b hall ha).1
  exact isRw_of_kept hk.1 hk.2 (H.rwOut b hx ha)

theorem Hc.arr (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) (b : Bool) {x : Buf} (hx : x ∈ (sealvShape p).arrays)
    {a : BitVec 64} (ha : InBuf x a) :
    (T b).mem.read8 a = (s b).mem.read8 a ∧ IsReadable (T b).mem a := by
  have hk := (hT.acc b).1.1 a (H.notFpArr hH b hx ha)
  exact ⟨hk.2.2, isReadable_congr ⟨hk.1, hk.2.1⟩
    (H.rdIn b (List.mem_append_right _ hx) ha)⟩

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvSet
/-!
# q798 `EVP_AEAD_CTX_sealv`: own steps and `memset` calls after an inner call

`Hc.step`: `Hc` across own steps writing scratch registers and flags. `reach_set`: a `memset` of
an output buffer (`MemOk.memset`) from `Hc` states, back in `Hc` states.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

theorem inImage_of_writable {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  simp only [InWritableImage, InRange, InImage, BitVec.toNat_ofNat] at h ⊢
  omega

theorem envOk_kept {s s' : State} (h : EnvOk s) (hk : EnvKept s s') : EnvOk s' :=
  envOk_of h hk.1
    (fun a ha hrw => isRw_of_kept (hk.2.1 a (inImage_of_writable ha)).1
      (hk.2.1 a (inImage_of_writable ha)).2 hrw)
    (fun a ha => hk.2.2 a (Or.inr (Or.inr (Or.inl ha))))

theorem slots_congr' {s : State} {B : BitVec 64} {m m' : Memory}
    (h : Slots s B m) (hb : B.toNat + 80 ≤ 2 ^ 64)
    (hm : ∀ a, InRange B 80 a → m'.read8 a = m.read8 a) : Slots s B m' := by
  have r : ∀ o : Nat, o + 8 ≤ 80 →
      m'.read64 (B + BitVec.ofNat 64 o) = m.read64 (B + BitVec.ofNat 64 o) := by
    intro o ho
    refine read64_congr (P := InRange B 80) hm _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InRange
    rw [toNat_add_of_q806x _ _ (by omega)]
    omega
  obtain ⟨h16, h24, h32, h40, h48, h56, h64, h72⟩ := h
  exact ⟨(r 16 (by omega)).trans h16, (r 24 (by omega)).trans h24, (r 32 (by omega)).trans h32,
    (r 40 (by omega)).trans h40, (r 48 (by omega)).trans h48, (r 56 (by omega)).trans h56,
    (r 64 (by omega)).trans h64, (r 72 (by omega)).trans h72⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}

theorem Hc.envOk (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) (b : Bool) : EnvOk (T b) :=
  envOk_kept (H.env b) (hT.acc b).2.2.2.2.2.2

theorem Hc.x30 (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) : (T false).regs.read 30#5 = (T true).regs.read 30#5 :=
  hT.low.1 30#5 (fun h => h.elim H.x30 (by decide))

theorem cs_pub {top : BitVec 64} {i : BitVec 5} (h : ¬ (CS p top).regs i) :
    i = 30#5 ∨ i = 31#5 := by
  have : ¬ i.toNat ≤ 29 := fun h' => h (Or.inr h')
  have := i.isLt
  rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
  · left; bv_omega
  · right; bv_omega

/-- `Hc` across own steps that write registers other than `x19`–`x28` and `x31`. -/
theorem Hc.step (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : Hc HInv EInv env p s B w T)
    (hg : Good T') (hm : ∀ b, (T' b).mem = (T b).mem) (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (hr : ∀ b (i : BitVec 5), i ≠ 22#5 → i ≠ 24#5 → 19 ≤ i.toNat → i.toNat ≤ 28 →
      (T' b).regs.read i = (T b).regs.read i)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : Hc HInv EInv env p s B w T' := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨hg, fun b => imageLoaded_of_mem (h.il b) (hm b), fun b => (hsp b).trans (h.sp b),
    fun b => acc_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a _ => by rw [hm b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hm b]; exact ⟨rfl, rfl⟩,
        hos b, htp b⟩,
    fun b => by rw [hm b]; exact h.slot b, ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi, fun a => by rw [hm, hm]; exact lperm a,
      fun a => by rw [hm, hm]; exact lvm a, fun a ha => by rw [hm, hm]; exact lmem a ha,
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [(hg false).2.2, (hg true).2.2], by rw [he, he]; exact lexcl,
      by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2,
    fun b i h1 h2 => (hr b i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1) (by omega)
      h2).trans (h.keep b i h1 h2),
    fun b => (hr b _ (by decide) (by decide) (by decide) (by decide)).trans (h.r19 b),
    fun b => (hr b _ (by decide) (by decide) (by decide) (by decide)).trans (h.r20 b),
    fun b => (hr b _ (by decide) (by decide) (by decide) (by decide)).trans (h.r21 b),
    fun b => (hr b _ (by decide) (by decide) (by decide) (by decide)).trans (h.r23 b)⟩
  rcases cs_pub hi with rfl | rfl
  · exact h30
  · rw [h31, h31]; exact lreg _ hi

end

set_option maxHeartbeats 1000000 in
/-- A `memset(dst, 0, n)` of an output buffer from `Hc` states. -/
theorem reach_set {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hU : Hc HInv EInv env p s B w U) (hpc : ∀ b, (U b).pc = memsetAddr) {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites memsetAddr)
    (hne : memsetAddr ≠ ret) {dst : BitVec 64} {n : Nat} (hdst : (dst, n) ∈ (sealvShape p).outs)
    (hx0 : ∀ b, (U b).regs.read 0#5 = dst) (hx1 : ∀ b, (U b).regs.read 1#5 = 0#64)
    (hx2 : ∀ b, (U b).regs.read 2#5 = len64 n)
    (hcont : ∀ T : Bool → State, Hc HInv EInv env p s B w T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hall := mem_all_of_outs hdst
  have hlt : dst.toNat + n ≤ 2 ^ 48 := H.lt48 hall
  have hB : B.toNat + 80 < 2 ^ 64 := by omega
  have hsb : ∀ a, stackBelow p.stackLo B a → stackBelow p.stackLo (B + 80#64) a := by
    intro a ha; unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hsbs : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (s b).sp a := by
    intro b a ha; rw [H.sp b]; exact hsb a ha
  have hframeNS : ∀ a, InRange B 80 a → ¬ stackBelow p.stackLo B a := by
    intro a ha h; unfold InRange at ha; unfold stackBelow at h; omega
  refine reach_call hM.memset (setArgs p B dst n) hpc (fun b => (hU.good b).2.1) hU.il
    (fun b => ?_) (fun b => ?_) ?_ (fun b => ?_) (fun b w s' h => h.1.1.1)
    (fun T w' hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc b, hx30 b] at h; exact hne h
    · rw [(hU.good b).2.1] at h; cases h
    · rw [(hU.good b).2.1] at h; cases h
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, ?_, ?_⟩
    · refine ⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [setShape])⟩, by simp [setShape],
        by simp [setShape], by simp [setShape], fun i hi h => ?_, fun h => ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · have : i = 0 := by simp [setShape, setArgs] at hi; omega
        subst this
        exact hx0 b
      · have : i.toNat < 3 := by simpa [setShape] using hi
        exact absurd h.1 (by omega)
      · rcases h.2 with h | h
        · exact absurd h (by decide)
        · exact H.x30 h
      · intro x hx
        simp [setShape, setArgs] at hx
        subst hx
        exact ⟨by show n < 2 ^ 64; have := hlt; omega, by show dst.toNat + n ≤ 2 ^ 64; omega⟩
      · intro x hx; simp [setShape] at hx
      · intro x hx a ha
        simp [setShape, setArgs] at hx; subst hx
        exact hU.rwOut hH H b (List.mem_append_left _ hdst) ha
      · intro x hx a ha hs
        simp [setShape, setArgs] at hx
        subst hx
        rw [hU.sp b] at hs
        exact (H.bufs b hall ha).2.1 (hsbs b a hs)
      · intro x hx a ha hf
        simp [setShape, setArgs] at hx; subst hx
        exact (callerMem_facts hH H (H.bufs b hall ha).1).1 (frozen_image hf)
      · refine ⟨by show p.stackLo.toNat + 256 ≤ (U b).sp.toNat; rw [hU.sp b]; omega,
          by rw [hU.sp b]; omega, fun a ha => ?_⟩
        rw [hU.sp b] at ha
        have hf := hsb a ha
        have hk := (hU.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
        exact ⟨isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1, (H.stkRw b _ hf).2⟩
    · refine ⟨?_, hx2 b⟩
      show ((U b).regs.read 1#5).setWidth 8 = 0#8
      rw [hx1 b]; rfl
  · obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hU.low
    refine ⟨fun i hi => ?_, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl,
      lst, los⟩
    by_cases h3 : 3 ≤ i.toNat
    · exact lreg i (fun h => hi ⟨h3, h.symm⟩)
    · have := i.isLt
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2) with e | e | e
      · have : i = 0#5 := by bv_omega
        subst this; rw [hx0, hx0]
      · have : i = 1#5 := by bv_omega
        subst this; rw [hx1, hx1]
      · have : i = 2#5 := by bv_omega
        subst this; rw [hx2, hx2]
  · rw [hU.sp b, H.spn b]; omega
  · have pp := fun b => (hpT b).2.2.1
    have hfr : ∀ b a, InRange B 80 a → (T b).mem.read8 a = (U b).mem.read8 a := by
      intro b a ha
      refine ((pp b).2.1 a ?_).2.2
      rintro (⟨x, hx, hin⟩ | hs)
      · simp [setShape, setArgs] at hx; subst hx
        exact (H.bufs b hall hin).2.1 (by rw [H.sp b]; exact H.frame ha)
      · rw [hU.sp b] at hs; exact hframeNS a ha hs
    have hc : Hc HInv EInv env p s B w T := by
      refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (pp b).1.1, (hpT b).2.1.trans (hU.good b).2.2⟩,
        hilT, fun b => (pp b).1.2.2.1.trans (hU.sp b), fun b => ?_,
        fun b => slots_congr' (hU.slot b) (by omega) (hfr b), lowEq_mono ?_ hlT,
        fun b i h1 h2 => ((pp b).1.2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2),
        fun b i h1 h2 => ((pp b).1.2.2.2.1 i (by omega) (by omega)).trans (hU.keep b i h1 h2),
        fun b => ((pp b).1.2.2.2.1 _ (by decide) (by decide)).trans (hU.r19 b),
        fun b => ((pp b).1.2.2.2.1 _ (by decide) (by decide)).trans (hU.r20 b),
        fun b => ((pp b).1.2.2.2.1 _ (by decide) (by decide)).trans (hU.r21 b),
        fun b => ((pp b).1.2.2.2.1 _ (by decide) (by decide)).trans (hU.r23 b)⟩
      · refine acc_quiet hH hErr (H.A b) H.obj (hU.acc b) (quiet_of_plainPost (pp b) ?_)
        rintro a (⟨x, hx, hin⟩ | hs)
        · simp [setShape, setArgs] at hx; subst hx
          exact Or.inr ⟨_, List.mem_append_left _ hdst, hin⟩
        · rw [hU.sp b] at hs
          exact Or.inl (hsbs b a hs)
      · refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
          · exact h2.symm
          · exact Or.inr (by omega)
        · rcases h with (h | h) | h
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inr h
        · rcases h with ⟨h, -⟩ | h
          · exact h
          · rw [hU.sp false] at h
            exact Or.inr (Or.inr (Or.inl (hsb a h)))
    exact hcont T hc (fun b => (pp b).1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (pp b).1.2.2.2.1 i h1 h2)

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvTail
/-!
# q798 `EVP_AEAD_CTX_sealv`: the end of the failure path (0x1005604-0x100561c)

```
1005604 cbz x20, 1005618          ; max_out_tag_len == 0
1005608 mov x0, x21
100560c mov w1, wzr
1005610 mov x2, x20
1005614 bl memset                 ; memset(out_tag, 0, max_out_tag_len)
1005618 mov w0, wzr
100561c str xzr, [x19]            ; *out_tag_len = 0
```
then the epilogue (`epi`) with `x0 = 0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem lo_ne {i : BitVec 5} (h : 19 ≤ i.toNat) {d : BitVec 5} (hd : d.toNat < 19) : i ≠ d := by
  rintro rfl; omega

theorem hi_ne {i : BitVec 5} (h : i.toNat ≤ 28) {d : BitVec 5} (hd : 28 < d.toNat) : i ≠ d := by
  rintro rfl; omega

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}

theorem cell_inSet (H : Hyp HInv EInv env p s B) : InSet (InBuf (cellBuf p.cell)) p.cell 8 := by
  have hcb : p.cell.toNat + 8 ≤ 2 ^ 48 := H.lt48 mem_all_cell
  intro i hi
  unfold InBuf cellBuf InRange
  dsimp only
  rw [toNat_add_of_q806x _ _ (by omega)]; omega

theorem cell_mem : cellBuf p.cell ∈ (sealvShape p).outs ++ (sealvShape p).cells.map cellBuf := by
  simp [sealvShape]

/-- `Hc` across the store `*out_tag_len = 0`. -/
theorem Hc.cell0 (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : Hc HInv EInv env p s B w T)
    (hm : ∀ b, (T' b).mem = (T b).mem.write64 p.cell 0#64) (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (hst : ∀ b, (T' b).status = (T b).status) (hdit : ∀ b, (T' b).dit = (T b).dit)
    (hr : ∀ b (i : BitVec 5), i ≠ 22#5 → i ≠ 24#5 → 19 ≤ i.toNat → i.toNat ≤ 28 →
      (T' b).regs.read i = (T b).regs.read i)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : Hc HInv EInv env p s B w T' := by
  have h48 := H.h48
  have hcI := cell_inSet H
  have hrw : ∀ b, RwN (T b).mem p.cell 8 := fun b i hi =>
    h.rwOut hH H b cell_mem (hcI i hi)
  have wr : ∀ b, Wrote (InBuf (cellBuf p.cell)) (T b).mem (T' b).mem := fun b => by
    rw [hm b]; exact Wrote.w64 _ hcI (hrw b)
  have notImg : ∀ x, InBuf (cellBuf p.cell) x → ¬ InImage x := fun x hx =>
    (callerMem_facts hH H (H.bufs false mem_all_cell hx).1).1
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨fun b => ⟨code_wrote_q806x (h.good b).1 (wr b) notImg, by rw [hst]; exact (h.good b).2.1,
      by rw [hdit]; exact (h.good b).2.2⟩,
    fun b => imageLoaded_wrote (h.il b) (wr b) notImg, fun b => (hsp b).trans (h.sp b),
    fun b => acc_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a ha => ⟨(wr b).perm a, (wr b).vm a, (wr b).rd a (fun hc =>
        ha (Or.inr ⟨_, cell_mem, hc⟩))⟩, fun a _ => ⟨(wr b).perm a, (wr b).vm a⟩, hos b, htp b⟩,
    fun b => slots_congr' (h.slot b) (by omega) (fun a ha => (wr b).rd a (fun hc =>
      (H.bufs b mem_all_cell hc).2.1 (by rw [H.sp b]; exact H.frame ha))),
    ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi,
      fun a => by rw [(wr false).perm, (wr true).perm]; exact lperm a,
      fun a => by rw [(wr false).vm, (wr true).vm]; exact lvm a,
      fun a ha => by rw [hm, hm]; exact read8_write64_cong _ _ _ _ _ (fun _ => lmem a ha),
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [hdit, hdit]; exact ldit, by rw [he, he]; exact lexcl,
      by rw [hst, hst]; exact lst, by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2,
    fun b i h1 h2 => (hr b i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1) (by omega)
      h2).trans (h.keep b i h1 h2),
    fun b => (hr b _ (by decide) (by decide) (by decide) (by decide)).trans (h.r19 b),
    fun b => (hr b _ (by decide) (by decide) (by decide) (by decide)).trans (h.r20 b),
    fun b => (hr b _ (by decide) (by decide) (by decide) (by decide)).trans (h.r21 b),
    fun b => (hr b _ (by decide) (by decide) (by decide) (by decide)).trans (h.r23 b)⟩
  rcases cs_pub hi with rfl | rfl
  · exact h30
  · rw [h31, h31]; exact lreg _ hi

end

set_option maxHeartbeats 2000000 in
/-- 0x1005618: `mov w0, wzr; str xzr, [x19]`, then the epilogue. -/
theorem fin0 {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : Hc HInv EInv env p s B w T)
    (hpc : ∀ b, (T b).pc = 0x1005618#64) : Reach k s T (FinQ HInv EInv env p s) := by
  have hcI := cell_inSet H
  -- mov w0, wzr
  refine stepA_q806x 0x1005618#64 0x4618 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- str xzr, [x19]
  refine stepStr_q806x 0x100561c#64 0x461c .X64 .xzr (.Offset (.gpr 19#5) 0#64) p.cell (fun _ => 0#64)
    (by rfl) rfl (by omega) (by omega) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b i hi => hT.rwOut hH H b cell_mem (hcI i hi)) (fun _ => rfl) ?_
  · rw [ea_reg (by rfl) 0#64]
    show (((T b).regs.write 0#5 0#64).read 19#5 + 0#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), hT.r19 b, BitVec.add_zero]
  refine epi hH hErr H (Hc.cell0 hH hErr H hT (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i h22 h24 h1 h2 => rd_ne _ _ _ _ (lo_ne h1 (by decide)))
    (by show ((T false).regs.write 0#5 0#64).read 30#5 = ((T true).regs.write 0#5 0#64).read 30#5
        rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hT.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) rfl)
    (fun b => rfl) (v := 0#64) (fun b => rd_same _ _ _) (fun h => absurd (by decide) h)

set_option maxHeartbeats 4000000 in
/-- 0x1005604: the tag `memset` (unless `max_out_tag_len` is zero), then `fin0`. -/
theorem tail_end {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : Hc HInv EInv env p s B w T)
    (hpc : ∀ b, (T b).pc = 0x1005604#64) : Reach k s T (FinQ HInv EInv env p s) := by
  have htb : p.tag.1.toNat + p.tag.2 ≤ 2 ^ 48 := H.lt48 (mem_all_of_outs mem_outs_tag)
  by_cases hz : p.tag.2 = 0
  · refine stepA_q806x 0x1005604#64 0x4604 (.cbz .W64 false (.gpr 20#5) 0x14#64)
      (fun _ t => { t with pc := t.pc + 0x14#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hra b _ (by decide) (by decide)) (fun b => _root_.Q791.Ctx.exec_cbz_z' _ _ _ rfl (by
        rw [hT.r20 b, hz]; rfl)) ?_
    exact fin0 hH hErr H (Hc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ _ _ => rfl) (hT.x30 H) (fun b => rfl)
      (by show (T false).pc + 0x14#64 = (T true).pc + 0x14#64; rw [hpc, hpc])) (fun b => by show (T b).pc + 0x14#64 = _; rw [hpc b]; rfl)
  have hnz : len64 p.tag.2 ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [len64, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x1005604#64 0x4604 (.cbz .W64 false (.gpr 20#5) 0x14#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cbz_nz' _ _ _ rfl (by
      rw [hT.r20 b]; exact hnz)) ?_
  -- mov x0, x21
  refine stepA_q806x 0x1005608#64 0x4608 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 21#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov w1, wzr
  refine stepA_q806x 0x100560c#64 0x460c (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov x2, x20
  refine stepA_q806x 0x1005610#64 0x4610 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 20#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- bl memset
  refine stepA_q806x 0x1005614#64 0x4614 (.bl 0x81ec#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x81ec#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  have e30 : ∀ b, (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = 0x1005618#64 := fun b => by
    rw [hpc b]; rfl
  refine reach_set hH hErr hM H (Hc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i h22 h24 h1 h2 => by
      simp only [rd_write_q806x, lo_ne h1 (d := 0#5) (by decide), lo_ne h1 (d := 1#5) (by decide),
        lo_ne h1 (d := 2#5) (by decide), hi_ne h2 (d := 30#5) (by decide), if_false])
    (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (by simp only [hpc]))
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 0x81ec#64 = _; rw [hpc b]; rfl)
    (ret := 0x1005618#64)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    site_set2 (by decide) mem_outs_tag
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hT.r21 b])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hT.r20 b])
    (fun T' hT' hpc' _ => fin0 hH hErr H hT' hpc')

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvTailLoop
/-!
# q798 `EVP_AEAD_CTX_sealv`: the failure path's output loop (0x10055d4-0x1005600)

```
10055d4 cbz x22, 1005604          ; num_iovec == 0
10055d8 add x22, x23, #0x10       ; &iovec[0].len
10055dc b 10055ec
10055e0 subs x24, x24, #0x18      ; latch
10055e4 add x22, x22, #0x18
10055e8 b.eq 1005604
10055ec ldr x2, [x22]             ; iovec[j].len
10055f0 cbz x2, 10055e0
10055f4 ldur x0, [x22, #-0x10]    ; iovec[j].out
10055f8 mov w1, wzr
10055fc bl memset
1005600 b 10055e0
```
`tail`: from `Hc` states at 0x10055d4 to `FinQ`, by induction on the iovecs left.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem eq_flag (m : Nat) (h1 : 24 * (m + 1) < 2 ^ 64) :
    ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1)))
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m = 0) := by
  have h := ne_flag m h1
  unfold ConditionHolds at h ⊢
  revert h
  cases (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1))) (~~~((0x018#12).zeroExtend 64)) true).snd.z
    <;> by_cases hm : m = 0 <;> simp [hm]

theorem exec_bcond_t' (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = true) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + off } := by
  rw [exec_bcond, h]; rfl

theorem exec_bcond_f' (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = false) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + 4#64 } := by
  rw [exec_bcond, h]; rfl

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}

/-- The iovec array after inner calls: readable, as at entry. -/
theorem Hc.iov (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) (b : Bool) {j o : Nat} (hj : j < p.iov.length)
    (ho : o + 8 ≤ 24) :
    (T b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + o)) 8 = true ∧
    (T b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) =
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hin : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + o) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InBuf InRange; dsimp only
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  exact ⟨canRead_r (fun i hi => (hT.arr hH H b mem_arr_iov (hin i hi)).2),
    read64_congr (P := InBuf (p.iovAt, 24 * p.iov.length))
      (fun a ha => (hT.arr hH H b mem_arr_iov ha).1) _ hin⟩

theorem Hyp.iovLen (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.iov.length) :
    (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) =
      BitVec.ofNat 64 (p.iov[j]'hj).2.2 :=
  read64_of_readLe (H.iov b j hj).2.2

theorem Hyp.iovOut (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.iov.length) :
    (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 0)) = (p.iov[j]'hj).1 := by
  rw [Nat.add_zero, read64_of_readLe (H.iov b j hj).1]; simp

end

set_option maxHeartbeats 4000000 in
/-- The latch at 0x10055e0. -/
theorem latch {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {m j : Nat}
    (hjm : j + (m + 1) = p.iov.length) {T : Bool → State} (hT : Hc HInv EInv env p s B w T)
    (hpc : ∀ b, (T b).pc = 0x10055e0#64)
    (h22 : ∀ b, (T b).regs.read 22#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16))
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * (m + 1)))
    (hnext : ∀ T' : Bool → State, Hc HInv EInv env p s B w T' → (∀ b, (T' b).pc = 0x10055ec#64) →
      (∀ b, (T' b).regs.read 22#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) →
      (∀ b, (T' b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) → 0 < m →
      Reach k s T' (FinQ HInv EInv env p s)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  -- subs x24, x24, #0x18
  refine stepA_q806x 0x10055e0#64 0x45e0 (.addSubImm .W64 .SUBS (.gpr 24#5) (.gpr 24#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 24#5 (t.regs.read 24#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 24#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x22, x22, #0x18
  refine stepA_q806x 0x10055e4#64 0x45e4 (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 22#5 (t.regs.read 22#5 + (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .EQ (AddWithCarry64 ((T b).regs.read 24#5)
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m = 0) := fun b => by
    rw [h24 b]; exact eq_flag m (by omega)
  have v24 : ∀ b, (T b).regs.read 24#5 - (0x018#12).zeroExtend 64 = BitVec.ofNat 64 (24 * m) :=
    fun b => by
      rw [h24 b, show 24 * (m + 1) = 24 * m + 24 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
  have v22 : ∀ b, (T b).regs.read 22#5 + (0x018#12).zeroExtend 64 =
      p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16) := fun b => by
    rw [h22 b, BitVec.add_assoc, show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, show 24 * j + 16 + 24 = 24 * (j + 1) + 16 by omega]
  have hS : ∀ (T' : Bool → State), (∀ b, T' b = { T b with
      regs := ((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).write 22#5
        (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).read 22#5 +
          (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 ((T b).regs.read 24#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := (T' b).pc }) → (T' false).pc = (T' true).pc → Hc HInv EInv env p s B w T' := by
    intro T' e hpc'
    refine Hc.step hH hErr H hT (fun b => by rw [e b]; exact hT.good b) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b i h22 h24 _ _ => by
        rw [e b]; simp only [rd_write_q806x, h22, h24, if_false])
      (by rw [e false, e true]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
          exact hT.x30 H)
      (fun b => by rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      hpc'
  by_cases hm : m = 0
  · -- b.eq taken: to 0x1005604
    refine stepA_q806x 0x10055e8#64 0x45e8 (.bCond .EQ 0x1c#64)
      (fun _ t => { t with pc := t.pc + 0x1c#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 0x1c#64 = 0x1005604#64 := fun b => by rw [hpc b]; rfl
    exact tail_end hH hErr hM H (hS _ (fun b => rfl) (by simp only [ep]))
      (fun b => ep b)
  · refine stepA_q806x 0x10055e8#64 0x45e8 (.bCond .EQ 0x1c#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 4#64 = 0x10055ec#64 := fun b => by rw [hpc b]; rfl
    exact hnext _ (hS _ (fun b => rfl) (by simp only [ep])) (fun b => ep b)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v22 b)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v24 b)
      (by omega)

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvTailBody
/-!
# q798 `EVP_AEAD_CTX_sealv`: the failure path's loop body and entry (0x10055d4-0x1005600)

`body`: one iovec (its `memset` unless its length is zero), then the latch. `tail_loop`: by
induction on the iovecs left. `tail`: from `Hc` states at 0x10055d4 to `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

set_option maxHeartbeats 4000000 in
/-- The body at 0x10055ec for the iovec `j`. -/
theorem body {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {m j : Nat}
    (hjm : j + (m + 1) = p.iov.length) {T : Bool → State} (hT : Hc HInv EInv env p s B w T)
    (hpc : ∀ b, (T b).pc = 0x10055ec#64)
    (h22 : ∀ b, (T b).regs.read 22#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16))
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * (m + 1)))
    (hnext : ∀ T' : Bool → State, Hc HInv EInv env p s B w T' → (∀ b, (T' b).pc = 0x10055ec#64) →
      (∀ b, (T' b).regs.read 22#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) →
      (∀ b, (T' b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) → 0 < m →
      Reach k s T' (FinQ HInv EInv env p s)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hj : j < p.iov.length := by omega
  have hob := H.lt48 (mem_all_of_outs (mem_outs_iov hj))
  change (p.iov[j]'hj).1.toNat + (p.iov[j]'hj).2.2 ≤ 2 ^ 48 at hob
  -- ldr x2, [x22]
  refine stepLdrR 0x10055ec#64 0x45ec .W64 .X64 2#5 (.Offset (.gpr 22#5) 0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2)
    (by rfl) rfl (by omega) (by omega) rfl hT.good hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg (by rfl), h22 b, BitVec.add_zero])
    (fun b => (hT.iov hH H b hj (o := 16) (by omega)).1) (fun b => ?_) ?_
  · simp only [ldVal, Mem.readSized]
    rw [(hT.iov hH H b hj (o := 16) (by omega)).2, H.iovLen b hj]
  have r22 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 22#5 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 16) := fun b => by rw [rd_ne _ _ _ _ (by decide), h22 b]
  have r24 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 24#5 =
      BitVec.ofNat 64 (24 * (m + 1)) := fun b => by rw [rd_ne _ _ _ _ (by decide), h24 b]
  by_cases hz : (p.iov[j]'hj).2.2 = 0
  · -- cbz x2 taken: the latch
    refine stepA_q806x 0x10055f0#64 0x45f0 (.cbz .W64 false (.gpr 2#5) 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => _root_.Q791.Ctx.exec_cbz_z' _ _ _ rfl (by rw [rd_same, hz])) ?_
    refine latch hH hErr hM H hjm (Hc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ h1 _ => rd_ne _ _ _ _ (lo_ne h1 (by decide)))
      (by rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hT.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) rfl)
      (fun b => by show (0x10055ec#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64) = 0x10055e0#64; decide)
      r22 r24 hnext
  have hnz : BitVec.ofNat 64 (p.iov[j]'hj).2.2 ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x10055f0#64 0x45f0 (.cbz .W64 false (.gpr 2#5) 0xfffffffffffffff0#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz' _ _ _ rfl (by rw [rd_same]; exact hnz)) ?_
  -- ldur x0, [x22, #-0x10]
  have e16 : p.iovAt + BitVec.ofNat 64 (24 * j + 16) + 0xfffffffffffffff0#64 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 0) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 0 by decide]
    simp
  refine stepLdrR 0x10055f4#64 0x45f4 .W64 .X64 0#5
    (.UnscaledOffset (.gpr 22#5) 0xfffffffffffffff0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 0)) (fun _ => (p.iov[j]'hj).1)
    (by rfl) rfl (by omega) (by omega) rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => rfl) (fun b => ?_)
    (fun b => (hT.iov hH H b hj (o := 0) (by omega)).1) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show (((T b).regs.write 2#5 _).read 22#5 + _, none) = _
    rw [r22 b, e16]
  · simp only [ldVal, Mem.readSized]
    rw [(hT.iov hH H b hj (o := 0) (by omega)).2, H.iovOut b hj]
  -- mov w1, wzr
  refine stepA_q806x 0x10055f8#64 0x45f8 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- bl memset
  refine stepA_q806x 0x10055fc#64 0x45fc (.bl 0x8204#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x8204#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_set hH hErr hM H (Hc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i h22 h24 h1 h2 => by
      simp only [rd_write_q806x, lo_ne h1 (d := 0#5) (by decide), lo_ne h1 (d := 1#5) (by decide),
        lo_ne h1 (d := 2#5) (by decide), hi_ne h2 (d := 30#5) (by decide), if_false])
    (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    rfl)
    (fun b => rfl) (ret := 0x1005600#64)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    site_set1 (by decide) (dst := (p.iov[j]'hj).1) (n := (p.iov[j]'hj).2.2) (mem_outs_iov hj)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rfl)
    (fun T' hT' hpc' hk => ?_)
  -- b 0x10055e0
  refine stepA_q806x 0x1005600#64 0x4600 (.b 0xffffffffffffffe0#64)
    (fun _ t => { t with pc := t.pc + 0xffffffffffffffe0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT'.good hpc'
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  have ep : ∀ b, (T' b).pc + 0xffffffffffffffe0#64 = 0x10055e0#64 := fun b => by rw [hpc' b]; rfl
  refine latch hH hErr hM H hjm (Hc.step hH hErr H hT' (fun b => hT'.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i _ _ _ _ => rfl) (hT'.x30 H) (fun b => rfl) (by simp only [ep])) ep
    (fun b => ?_) (fun b => ?_) hnext
  · show (T' b).regs.read 22#5 = _
    rw [hk b 22#5 (by decide) (by decide)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h22 b
  · show (T' b).regs.read 24#5 = _
    rw [hk b 24#5 (by decide) (by decide)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h24 b

/-- The loop, by induction on the number `m` of iovecs left. -/
theorem tail_loop {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) :
    ∀ (m j : Nat) (T : Bool → State), j + m = p.iov.length → 0 < m →
      Hc HInv EInv env p s B w T → (∀ b, (T b).pc = 0x10055ec#64) →
      (∀ b, (T b).regs.read 22#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16)) →
      (∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) →
      Reach k s T (FinQ HInv EInv env p s) := by
  intro m
  induction m with
  | zero => intro j T _ h; omega
  | succ m ih =>
    intro j T hjm _ hT hpc h22 h24
    exact body hH hErr hM H hjm hT hpc h22 h24 (fun T' hT' hpc' h22' h24' hm =>
      ih (j + 1) T' (by omega) hm hT' hpc' h22' h24')

set_option maxHeartbeats 2000000 in
/-- 0x10055d4: the failure path's cleanup, from `Hc` states. -/
theorem tail {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) (hpc : ∀ b, (T b).pc = 0x10055d4#64)
    (h22 : ∀ b, (T b).regs.read 22#5 = len64 p.iov.length)
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  by_cases hz : p.iov.length = 0
  · refine stepA_q806x 0x10055d4#64 0x45d4 (.cbz .W64 false (.gpr 22#5) 0x30#64)
      (fun _ t => { t with pc := t.pc + 0x30#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hra b _ (by decide) (by decide)) (fun b => _root_.Q791.Ctx.exec_cbz_z' _ _ _ rfl (by
        rw [h22 b, hz]; rfl)) ?_
    have ep : ∀ b, (T b).pc + 0x30#64 = 0x1005604#64 := fun b => by rw [hpc b]; rfl
    exact tail_end hH hErr hM H (Hc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ _ _ => rfl) (hT.x30 H) (fun b => rfl) (by simp only [ep])) ep
  have hnz : len64 p.iov.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [len64, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x10055d4#64 0x45d4 (.cbz .W64 false (.gpr 22#5) 0x30#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cbz_nz' _ _ _ rfl (by
      rw [h22 b]; exact hnz)) ?_
  -- add x22, x23, #0x10
  refine stepA_q806x 0x10055d8#64 0x45d8 (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 23#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 22#5 (t.regs.read 23#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- b 0x10055ec
  refine stepA_q806x 0x10055dc#64 0x45dc (.b 0x10#64)
    (fun _ t => { t with pc := t.pc + 0x10#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 0x10#64 = 0x10055ec#64 := fun b => by rw [hpc b]; rfl
  refine tail_loop hH hErr hM H p.iov.length 0 _ (by omega) (by omega)
    (Hc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i h22 _ _ _ => by simp only [rd_write_q806x, h22, if_false])
      (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hT.x30 H)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      (by simp only [ep])) ep (fun b => ?_) (fun b => ?_)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hT.r23 b]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact h24 b

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvErr
/-!
# q798 `EVP_AEAD_CTX_sealv`: the `CIPHER_R_TOO_LARGE` error (0x10055b8-0x10055d0)

```
10055b8 adrp x3, 0x1000000
10055bc add x3, x3, #0x280
10055c0 mov w0, #0x1e
10055c4 mov w1, wzr
10055c8 mov w2, #0x75
10055cc mov w4, #0x150
10055d0 bl ERR_put_error          ; ErrOk.put, lib 30, reason 117
```
then the cleanup (`tail`). `G.low`: `LowEq` from `G` states for a secret bound that covers the
caller's and is public only where the frame holds equal bytes.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- `LowEq` from `G` states (registers and `pc` given). -/
theorem G.low (H : Hyp HInv EInv env p s B) {X X' : Bool → State} (hG : G p s B X)
    (hg : Good X') (hW : ∀ b, Wrote (InRange B 80) (s b).mem (X' b).mem)
    (hsp : ∀ b, (X' b).sp = (X b).sp)
    (hos : ∀ b, (X' b).os = (X b).os) (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0)
    (hv : ∀ b, (X' b).vregs = (X b).vregs) (hf : ∀ b, (X' b).fpsr = (X b).fpsr)
    (he : ∀ b, (X' b).exclFails = (X b).exclFails) {S : Secrets}
    (hr : ∀ i, ¬ S.regs i → (X' false).regs.read i = (X' true).regs.read i)
    (hvl : ∀ i, p.sec.vlo i → S.vlo i) (hvh : ∀ i, p.sec.vhi i → S.vhi i) (hfl : S.flags)
    (hsm : ∀ a, ¬ InRange B 80 a → p.sec.mem a → S.mem a)
    (hmF : ∀ a, ¬ S.mem a → InRange B 80 a → (X' false).mem.read8 a = (X' true).mem.read8 a)
    (hpc : (X' false).pc = (X' true).pc) : LowEq S (X' false) (X' true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  refine ⟨hr, fun i hi => ?_, fun i hi => ?_, fun h => absurd hfl h, fun a => ?_, fun a => ?_,
    fun a ha => ?_, by rw [hsp, hsp, hG.sp, hG.sp], hpc,
    by rw [htp, htp, hG.tp, hG.tp]; exact ltp, by rw [hf, hf, hG.fpsr, hG.fpsr]; exact lfpsr,
    by rw [(hg false).2.2, (hg true).2.2], by rw [he, he, hG.excl, hG.excl]; exact lexcl,
    by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos, hG.os, hG.os]; exact los⟩
  · rw [hv, hv, hG.vregs, hG.vregs]; exact lvlo i (fun h => hi (hvl i h))
  · rw [hv, hv, hG.vregs, hG.vregs]; exact lvhi i (fun h => hi (hvh i h))
  · rw [(hW false).perm, (hW true).perm]; exact lperm a
  · rw [(hW false).vm, (hW true).vm]; exact lvm a
  · by_cases hF : InRange B 80 a
    · exact hmF a ha hF
    · rw [(hW false).rd a hF, (hW true).rd a hF]
      exact lmem a (fun h => ha (hsm a hF h))

/-- Own steps from the entry to a `G` state are quiet. -/
theorem G.quiet (H : Hyp HInv EInv env p s B) {X X' : Bool → State} (hG : G p s B X)
    (hm : ∀ b, (X' b).mem = (X b).mem) (hos : ∀ b, (X' b).os = (X b).os)
    (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0) (b : Bool) :
    Quiet (GW p (sealvShape p) (s b)) (s b) (X' b) :=
  ⟨fun a ha => by
    rw [hm b]
    exact ⟨(hG.mem b).perm a, (hG.mem b).vm a, (hG.mem b).rd a (fun hF =>
      ha (Or.inl (by rw [H.sp b]; exact H.frame hF)))⟩,
    fun a _ => by rw [hm b]; exact ⟨(hG.mem b).perm a, (hG.mem b).vm a⟩,
    by rw [hos b, hG.os b], by rw [htp b, hG.tp b]⟩

/-- Frame bytes are outside an inner call's footprint at `sp = B`. -/
theorem notFp_frame (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {U : State}
    (hU : U.sp = B) {extra : BitVec 64 → Prop} (hx : ∀ a, extra a → ErrStatic a ∨ InLive p.O a)
    {a : BitVec 64} (ha : InRange B 80 a) : ¬ HeapCallFp env p.L p.stackLo U extra a := by
  have hoth := H.stkO false a (H.frame ha)
  have himg := H.frameImg a ha
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  have hOL := (H.A false).2.2.1
  rintro (⟨-, h, -⟩ | h | h | h | h)
  · exact h hoth
  · exact himg (Q789.heapStatic_image h)
  · unfold stackBelow at h; rw [hU] at h; unfold InRange at ha; omega
  · exact himg (Q789.errno_image h)
  · rcases hx a h with h | ⟨e, he, hin⟩
    · exact himg (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth

end

set_option maxHeartbeats 4000000 in
/-- 0x10055b8: `ERR_put_error(30, 0, 117, ...)`, then the cleanup. -/
theorem err_path {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {X : Bool → State}
    (hG : G p s B X) (hpc : ∀ b, (X b).pc = 0x10055b8#64) :
    Reach k s X (FinQ HInv EInv env p s) := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  -- adrp x3, 0x1000000; add x3, x3, #0x280
  refine stepA_q806x 0x10055b8#64 0x45b8 (.adr true (.gpr 3#5) 0xffffffffffffb000#64)
    (fun _ t => { t with regs := t.regs.write 3#5 0x1000000#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_adrp _ _ _ 0x10055b8#64 _ rfl (hpc b) (by decide)) ?_
  refine stepA_q806x 0x10055bc#64 0x45bc (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 3#5 + BitVec.zeroExtend 64 (0x280#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x10055c0#64 0x45c0 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x10055c4#64 0x45c4 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA_q806x 0x10055c8#64 0x45c8 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0075#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0075#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x10055cc#64 0x45cc (.moveWide .W32 .MOVZ (.gpr 4#5) 0x0150#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x0150#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x10055d0#64 0x45d0 (.bl 0xfffffffffffff968#64)
    (fun _ t => { t with
      regs := t.regs.write 30#5 (t.pc + 4#64),
      pc := t.pc + 0xfffffffffffff968#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  -- the state at the call
  refine reach_named fun U hU => ?_
  have uF : ∀ b, (U b).mem = (X b).mem ∧ (U b).sp = (X b).sp ∧ (U b).os = (X b).os ∧
      (U b).tpidrEl0 = (X b).tpidrEl0 ∧ (U b).vregs = (X b).vregs ∧ (U b).fpsr = (X b).fpsr ∧
      (U b).exclFails = (X b).exclFails ∧ (U b).status = (X b).status ∧ (U b).dit = (X b).dit :=
    fun b => by subst hU; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have uM : ∀ b, (U b).mem = (X b).mem := fun b => (uF b).1
  have uS : ∀ b, (U b).sp = B := fun b => (uF b).2.1.trans (hG.sp b)
  have uP : ∀ b, (U b).pc = errPutAddr := fun b => by subst hU; dsimp only; rw [hpc b]; rfl
  have u30 : ∀ b, (U b).regs.read 30#5 = 0x10055d4#64 := fun b => by
    subst hU; dsimp only; rw [rd_same, hpc b]; rfl
  have uLo : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 30#5 → (U b).regs.read i = (X b).regs.read i := by
    intro b i h5 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    subst hU; dsimp only
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, h30, ↓reduceIte]
  have uPub : ∀ (i : BitVec 5), i.toNat < 5 → (U false).regs.read i = (U true).regs.read i := by
    intro i hi
    subst hU; dsimp only
    have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4) with
        h | h | h | h | h
      · left; bv_omega
      · right; left; bv_omega
      · right; right; left; bv_omega
      · right; right; right; left; bv_omega
      · right; right; right; right; bv_omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have hgU : Good U := fun b => ⟨by rw [uM b]; exact (hG.good b).1,
    by rw [(uF b).2.2.2.2.2.2.2.1]; exact (hG.good b).2.1, by rw [(uF b).2.2.2.2.2.2.2.2]; exact (hG.good b).2.2⟩
  have hq1 := fun b => G.quiet H hG (X' := U) uM (fun b => (uF b).2.2.1) (fun b => (uF b).2.2.2.1) b
  have hspU : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [uS b, H.spn b]; omega
  have h30s := H.x30
  have h30' : ¬ (secG p (B + 80#64)).regs 30 := by
    rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact h30s h
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secG p (B + 80#64)).regs i := by
    rintro i hi ⟨h, -⟩; omega
  have hsec' : ∀ b a, (secG p (B + 80#64)).mem a →
      p.sec.mem a ∨ GW p (sealvShape p) (s b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [H.sp b]; exact h))
  refine reach_call (hErr.put env) (putArgs p (secG p (B + 80#64)) 30 117)
    uP (fun b => (hgU b).2.1) (fun b => imageLoaded_of_mem
      (imageLoaded_wrote (H.il b) (hG.mem b) (fun x hx => H.frameImg x hx)) (uM b)) ?_
    (fun b => ?_) ?_ (fun b => by rw [uS b, H.spn b]; omega) (fun b w s' h => h.1.1.1)
    (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [uP b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, u30 b] at h
      exact absurd h (by decide)
    · rw [(hgU b).2.1] at h; cases h
    · rw [(hgU b).2.1] at h; cases h
  · refine ⟨Wrote.envOk (s' := U b) (by rw [uM b]; exact hG.mem b) (fun x hx => H.frameImg x hx)
      ((uF b).2.2.2.1.trans (hG.tp b)) (H.env b),
      (hgU b).2.2, by rw [uS b]; exact hal, by
        show (U b).regs.read 30#5 ∈ _
        rw [u30 b]; exact site_put,
      errCallPre_of hH hErr (H.A b) rfl (hq1 b) (hspU b) (by rw [uS b]; unfold errStackNeed; omega)
        (hsec' b) h30' 30 117, ?_, ?_, (show (30 : Nat) < 2 ^ 32 by decide),
      (show (117 : Nat) < 2 ^ 32 by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
    · show ((U b).regs.read 0#5).setWidth 32 = _
      subst hU; dsimp only
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rfl
    · show ((U b).regs.read 2#5).setWidth 32 = _
      subst hU; dsimp only
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rfl
  · refine G.low H hG hgU (fun b => by rw [uM b]; exact hG.mem b) (fun b => (uF b).2.1) (fun b => (uF b).2.2.1)
      (fun b => (uF b).2.2.2.1) (fun b => (uF b).2.2.2.2.1) (fun b => (uF b).2.2.2.2.2.1)
      (fun b => (uF b).2.2.2.2.2.2.1) (fun i hi => ?_)
      (fun i h => h) (fun i h => h) trivial (fun a _ h => Or.inl h)
      (fun a ha hF => absurd (Or.inr (H.frame hF)) ha) (by rw [uP, uP])
    have hlt := i.isLt
    rcases Nat.lt_or_ge i.toNat 5 with h | h
    · exact uPub i h
    · have hs : ¬ p.sec.regs i := fun h' => hi ⟨h, Or.inr h'⟩
      have h29 : 29 < i.toNat := by
        rcases Nat.lt_or_ge 29 i.toNat with h' | h'
        · exact h'
        · exact absurd ⟨h, Or.inl h'⟩ hi
      rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
      · have : i = 30#5 := by bv_omega
        subst this; rw [u30, u30]
      · have e31 : i = 31#5 := by bv_omega
        have n30 : i ≠ 30#5 := by rw [e31]; decide
        rw [uLo false i h n30, uLo true i h n30, hG.keep false i (Or.inr (Or.inr e31)),
          hG.keep true i (Or.inr (Or.inr e31))]
        exact H.low.1 i hs
  -- after the put
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have tS : ∀ b, (T b).sp = B := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = 0x10055d4#64 := fun b => ((habi b).2.1).trans (u30 b)
  have tK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (X b).regs.read i := fun b i h1 h2 =>
    ((habi b).2.2.2.1 i h1 h2).trans (uLo b i (by omega) (by rintro rfl; simp at h2))
  have tF : ∀ b a, InRange B 80 a → (T b).mem.read8 a = (X b).mem.read8 a := fun b a ha => by
    rw [← uM b]
    exact ((hpost b).1.2.1 a (notFp_frame hH H (uS b) (fun a h => h) ha)).2.2
  have hc : Hc HInv EInv env p s B (N, errPush p.Q (errPack 30 117)) T := by
    refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (habi b).1, (hpT b).2.1.trans (hgU b).2.2⟩, hilT,
      tS, fun b => acc_put hH hErr (H.A b) H.obj (hq1 b) (hspU b) (hpost b) (hpT b).1,
      fun b => slots_congr' (hG.slot b) (by omega) (tF b), lowEq_mono ?_ hlT,
      fun b i h1 h2 => ((habi b).2.2.2.2 i h1 h2).trans (by rw [(uF b).2.2.2.2.1, hG.vregs b]),
      fun b i h1 h2 => (tK b i (by omega) (by omega)).trans (hG.keep b i (Or.inl ⟨h1, h2⟩)),
      fun b => (tK b _ (by decide) (by decide)).trans (hG.r19 b),
      fun b => (tK b _ (by decide) (by decide)).trans (hG.r20 b),
      fun b => (tK b _ (by decide) (by decide)).trans (hG.r21 b),
      fun b => (tK b _ (by decide) (by decide)).trans (hG.r23 b)⟩
    refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
    · rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h.symm
      · exact Or.inr (by omega)
    · exact h
    · rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · rw [uS false] at h
        refine Or.inr (Or.inr (Or.inl ?_))
        unfold stackBelow at h ⊢
        rw [toNat_add_of_q806x _ _ (by omega)]
        exact ⟨h.1, by omega⟩
  exact tail hH hErr hM H hc tP
    (fun b => (tK b _ (by decide) (by decide)).trans (hG.r22 b))
    (fun b => (tK b _ (by decide) (by decide)).trans (hG.r24 b))

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvPre
/-!
# q798 `EVP_AEAD_CTX_sealv`: the method's precondition

At the `blr` to `aead->sealv` (`sp = B`, only the frame written, the AD span stored at `[B, B+16)`),
`ApiPre` of `glueSealShape` and `GluePre` hold for the public parameter `callP p B` (the caller's
with the secrets `callSec p B`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem readLe_keep {m m' : Memory} {x : BitVec 64} (P : BitVec 64 → Prop)
    (h : ∀ a, P a → m'.read8 a = m.read8 a) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) :
    readLe m' x 8 = readLe m x 8 := by
  rw [← readLe_read64, ← readLe_read64, read64_congr h x hx]

theorem inBuf_add {base : BitVec 64} {len k : Nat} (hl : base.toNat + len ≤ 2 ^ 48)
    (hk : k + 8 ≤ len) : ∀ i, i < 8 → InBuf (base, len) (base + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold InBuf InRange; dsimp only
  rw [toNat_add_of_q806x _ _ (by omega)]; omega

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

theorem hook_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at h ⊢
  omega

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.arrNF (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (sealvShape p).arrays) {a : BitVec 64} (ha : InBuf x a) : ¬ InRange B 80 a :=
  fun hF => (H.bufs b (mem_all_of_arrays hx) ha).2.1 (by rw [H.sp b]; exact H.frame hF)

/-- The object is not in the frame. -/
theorem Hyp.objNF (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (ha : CtxObj p.q a) : ¬ InRange B 80 a := by
  intro hF
  obtain ⟨-, e, he, _, hine⟩ := H.obj
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  exact ((hlive e he).2 a (hine a ha)).2.1 (H.stkO false a (H.frame hF))

set_option maxHeartbeats 4000000 in
/-- `ApiPre` and `GluePre` of the method at the call. -/
theorem meth_pre (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) (b : Bool) {U : State}
    (hw : Wrote (InRange B 80) (s b).mem U.mem) (hsp : U.sp = B) (hos : U.os = (s b).os)
    (htp : U.tpidrEl0 = (s b).tpidrEl0)
    (hr : ∀ i (h : i < 8), U.regs.read (BitVec.ofNat 5 i) =
      (glueSealShape p).args[i]'(by simp [glueSealShape]; omega))
    (hst0 : U.mem.read64 B = p.advAt) (hst1 : U.mem.read64 (B + 8#64) = len64 p.adv.length)
    (hsz1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hsz2 : sizesValid (p.adv.map Prod.snd) = true) :
    ApiPre HInv EInv env (callP p B) (glueSealShape (callP p B)) U ∧ (callP p B).ae = p.ae ∧
      GluePre (callP p B) U := by
  have hlo := H.lo
  have h48 := H.h48
  have hq : Quiet (GW p (sealvShape p) (s b)) (s b) U :=
    ⟨fun a ha => ⟨hw.perm a, hw.vm a, hw.rd a (fun hF =>
      ha (Or.inl (by rw [H.sp b]; exact H.frame hF)))⟩,
      fun a _ => ⟨hw.perm a, hw.vm a⟩, hos, htp⟩
  have hsb : ∀ a, stackBelow p.stackLo B a → stackBelow p.stackLo (B + 80#64) a := by
    intro a ha; unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hpre := H.A b
  obtain ⟨hHI, hEI, hOL, hphys, hcount, hbytes, hR, hal, hook, hargs, hl48, hrd, hrw, hbuf, hpw,
    halias, hdis, hcp, hca, hsecm, hsecca, hstkarg, hregs, h30, hstk, hstko⟩ := H.A b
  have eall : (glueSealShape (callP p B)).all = (sealvShape p).all := rfl
  refine ⟨⟨?_, ?_, hOL, hphys, hcount, hbytes, hR, by simp [glueSealShape], fun a ha => ?_,
    ⟨fun i h h8 _ => hr i h8, fun j hj => ?_⟩, by rw [eall]; exact hl48,
    fun x hx a ha => isReadable_congr ⟨hw.perm a, hw.vm a⟩ (hrd x hx a ha),
    fun x hx a ha => hw.isRw (hrw x hx a ha), fun x hx a ha => ?_, hpw, halias, hdis, hcp, hca,
    fun a ha => ?_, fun x hx a ha => ?_, fun a ha => ?_, fun i hi _ h => ?_, ?_, ?_,
    fun a ha => H.stkO b a (hsb a (by rw [hsp] at ha; exact ha))⟩, rfl, ?_⟩
  · exact hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre (fun a h => h) hq)
  · exact (show EInv env p.O p.Q U by
      simpa using hErr.frame _ _ _ _ _ hEI (by
        simpa using errFrame_of_quiet (N := []) hH hpre (fun a h => by
          obtain ⟨e, he, _⟩ := h; simp at he) hq))
  · have hi := hook_image ha
    have hnF : ¬ InRange B 80 a := fun hF => H.frameImg a hF hi
    obtain ⟨h1, h2⟩ := hook a ha
    exact ⟨isReadable_congr ⟨hw.perm a, hw.vm a⟩ h1, by rw [hw.rd a hnF]; exact h2⟩
  · have : j = 0 ∨ j = 1 := by simp [glueSealShape] at hj; omega
    rcases this with rfl | rfl
    · rw [← readLe_read64, hsp]
      show (U.mem.read64 (B + 0#64)).toNat = p.advAt.toNat
      rw [BitVec.add_zero, hst0]
    · rw [← readLe_read64, hsp]
      show (U.mem.read64 (B + 8#64)).toNat = (len64 p.adv.length).toNat
      rw [hst1]
  · obtain ⟨h1, h2, h3, h4⟩ := hbuf x hx a ha
    refine ⟨h1, fun h => h2 (by rw [H.sp b]; exact hsb a (by rw [hsp] at h; exact h)), fun h => ?_, h4⟩
    have h' : InRange B 16 a := by unfold StackArgBytes at h; rw [hsp] at h; exact h
    exact h2 (by rw [H.sp b]; exact H.frame (by unfold InRange at h' ⊢; omega))
  · rcases ha with ⟨h | h, -⟩
    · exact hsecm a h
    · exact Or.inr (H.stkO b a h)
  · rintro ⟨h | h, -⟩
    · exact hsecca x hx a ha h
    · have hall : x ∈ (sealvShape p).all := by
        rcases List.mem_append.1 hx with h' | h'
        · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h')
        · exact mem_all_of_arrays h'
      exact (hbuf x hall a ha).2.1 (by rw [H.sp b]; exact h)
  · have h' : InRange B 16 a := by unfold StackArgBytes at ha; rw [hsp] at ha; exact ha
    have hF : InRange B 80 a := by unfold InRange at h' ⊢; omega
    exact ⟨fun h => h.2 h', isReadable_of_rw (hw.isRw (H.stkRw b a (H.frame hF)).1)⟩
  · have : i.toNat < 8 := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    exact absurd h.1 (by omega)
  · rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact h30 h
  · refine ⟨by rw [hsp]; show p.stackLo.toNat + glueStackNeed ≤ B.toNat; unfold glueStackNeed; omega, by rw [hsp]; omega, fun a ha => ?_⟩
    rw [hsp] at ha
    have := H.stkRw b a (hsb a ha)
    exact ⟨hw.isRw this.1, this.2⟩
  · obtain ⟨c, hc, -, htl, hz⟩ := H.cinv b
    obtain ⟨h0, hb, -, hl⟩ := hc
    obtain ⟨-, -, e3, e4⟩ := hl hz
    have hobj : CtxObj p.q (p.q + ctxTagLenOff) := ctxObj_add h0 hb (i := 568) (by decide)
    refine ⟨H.obj, ?_, by show p.tagLen ≤ 16; rw [← htl]; exact e4.1, fun i hi => ?_, fun i hi => ?_, hsz1, hsz2⟩
    · show (U.mem.read8 (p.q + ctxTagLenOff)).toNat = p.tagLen
      rw [hw.rd _ (H.objNF hH hobj), e3, htl]
    · have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 :=
        H.lt48 (mem_all_of_arrays mem_arr_iov)
      have key : ∀ k, k + 8 ≤ 24 * p.iov.length →
          readLe U.mem (p.iovAt + BitVec.ofNat 64 k) 8 =
            readLe (s b).mem (p.iovAt + BitVec.ofNat 64 k) 8 := fun k hk =>
        readLe_keep (InBuf (p.iovAt, 24 * p.iov.length))
          (fun a ha => hw.rd a (H.arrNF b mem_arr_iov ha)) (inBuf_add hl hk)
      have hi' : i < p.iov.length := hi
      obtain ⟨e1, e2, e3⟩ := H.iov b i hi'
      exact ⟨(key _ (by omega)).trans e1, (key _ (by omega)).trans e2, (key _ (by omega)).trans e3⟩
    · have hl : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 :=
        H.lt48 (mem_all_of_arrays mem_arr_adv)
      have key : ∀ k, k + 8 ≤ 16 * p.adv.length →
          readLe U.mem (p.advAt + BitVec.ofNat 64 k) 8 =
            readLe (s b).mem (p.advAt + BitVec.ofNat 64 k) 8 := fun k hk =>
        readLe_keep (InBuf (p.advAt, 16 * p.adv.length))
          (fun a ha => hw.rd a (H.arrNF b mem_arr_adv ha)) (inBuf_add hl hk)
      have hi' : i < p.adv.length := hi
      obtain ⟨e1, e2⟩ := H.adv b i hi'
      exact ⟨(key _ (by omega)).trans e1, (key _ (by omega)).trans e2⟩

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvCall
/-!
# q798 `EVP_AEAD_CTX_sealv`: the method call (0x1005638-0x1005668)

```
1005638 ldr x10, [x0]             ; ctx->aead
100563c ldr x10, [x10, #0x28]     ; aead->sealv (.rodata)
1005640 cbz x10, 100566c          ; never: both AEADs have one
1005644 mov x1, x23
1005648 mov x2, x22
100564c mov x3, x21
1005650 mov x4, x20
1005654 mov x5, x19
1005658 stp x8, x9, [sp]          ; the AD span on the stack
100565c blr x10                   ; GlueSealOk
1005660 cbz w0, 10055d4           ; failure: the cleanup
1005664 mov w0, #1
1005668 b 1005620                 ; the epilogue
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem exec_cbz32' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.cbz .W32 false (.gpr n) off) s
      = { s with pc := if (s.regs.read n).setWidth 32 = 0#32 then s.pc + off else s.pc + 4#64 } := by
  have e : ((s.readReg .W32 (.gpr n)) == 0#64) = decide ((s.regs.read n).setWidth 32 = 0#32) := by
    simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hn]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate_eq_setWidth]
    generalize (s.regs.read n).setWidth 32 = x
    by_cases hx : x = 0#32
    · subst hx; decide
    · rw [decide_eq_false hx]
      apply beq_false_of_ne
      intro h'
      apply hx
      have := congrArg (BitVec.setWidth 32) h'
      simpa using this
  by_cases h : (s.regs.read n).setWidth 32 = 0#32
  · rw [if_pos h]
    simp only [execInstPure, e, h, decide_true, Bool.false_eq_true, ↓reduceIte, CpuState.setPC]
  · rw [if_neg h]
    simp only [execInstPure, e, h, decide_false, Bool.false_eq_true, ↓reduceIte, CpuState.advancePC]

theorem tagLen_of_ok {p : ApiArgs} (h : glueSealOk p = true) : p.tagLen ≤ p.tag.2 := by
  unfold glueSealOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxHeartbeats 4000000 in
/-- 0x1005660: the method's status. -/
theorem after {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : Hc HInv EInv env p s B w T) (hpc : ∀ b, (T b).pc = 0x1005660#64) {ok : Bool}
    (hret : ∀ b, retInt (T b) = boolInt ok)
    (hcell : ok = true → ∀ b, readLe (T b).mem p.cell 8 = p.tagLen)
    (htl : ok = true → p.tagLen ≤ p.tag.2)
    (h22 : ∀ b, (T b).regs.read 22#5 = len64 p.iov.length)
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  refine stepA_q806x 0x1005660#64 0x4660 (.cbz .W32 false (.gpr 0#5) 0xffffffffffffff74#64)
    (fun _ t => { t with pc := if (t.regs.read 0#5).setWidth 32 = 0#32 then
      t.pc + 0xffffffffffffff74#64 else t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cbz32' _ _ _ rfl) ?_
  have hr0 : ∀ b, ((T b).regs.read 0#5).setWidth 32 = boolInt ok := hret
  cases ok
  · have e : ∀ b, (if ((T b).regs.read 0#5).setWidth 32 = 0#32 then
        (T b).pc + 0xffffffffffffff74#64 else (T b).pc + 4#64) = 0x10055d4#64 := fun b => by
      rw [hr0 b, hpc b]; rfl
    exact tail hH hErr hM H (Hc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ _ _ => rfl) (hT.x30 H) (fun b => rfl) (by simp only [e])) e h22 h24
  · have e : ∀ b, (if ((T b).regs.read 0#5).setWidth 32 = 0#32 then
        (T b).pc + 0xffffffffffffff74#64 else (T b).pc + 4#64) = 0x1005664#64 := fun b => by
      rw [hr0 b, hpc b]; rfl
    refine stepA_q806x 0x1005664#64 0x4664 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      e (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
    refine stepA_q806x 0x1005668#64 0x4668 (.b 0xffffffffffffffb8#64)
      (fun _ t => { t with pc := t.pc + 0xffffffffffffffb8#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => by dsimp only; rw [e b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_b _ _) ?_
    have ep : ∀ b, (if ((T b).regs.read 0#5).setWidth 32 = 0#32 then
        (T b).pc + 0xffffffffffffff74#64 else (T b).pc + 4#64) + 4#64 + 0xffffffffffffffb8#64 =
        0x1005620#64 := fun b => by rw [e b]; rfl
    refine epi hH hErr H (Hc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i h22 h24 h1 h2 => rd_ne _ _ _ _ (lo_ne h1 (by decide)))
      (by rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hT.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) (by simp only [ep])) ep (v := (0x0001#16).zeroExtend 64)
      (fun b => rd_same _ _ _) (fun _ b => ?_)
    rw [hcell rfl b]; exact htl rfl

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvMeth
/-!
# q798 `EVP_AEAD_CTX_sealv`: the method call (0x1005638-0x100565c), from `G` states

`meth_call`: load `aead->sealv`, pass the arguments (the AD span on the stack), call the method
through `GlueSealOk` with `callP p B`, and continue with `after`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem inRange16 {B a : BitVec 64} (hB : B.toNat + 16 < 2 ^ 64) (h : InRange B 16 a) :
    (∃ i, i < 8 ∧ a = B + BitVec.ofNat 64 i) ∨ (∃ i, i < 8 ∧ a = B + 8#64 + BitVec.ofNat 64 i) := by
  unfold InRange at h
  rcases Nat.lt_or_ge a.toNat (B.toNat + 8) with h8 | h8
  · left
    refine ⟨a.toNat - B.toNat, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  · right
    refine ⟨a.toNat - B.toNat - 8, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of_q806x _ _ (by omega)]; omega

theorem inRange_B16 {B : BitVec 64} (hB : B.toNat + 16 < 2 ^ 64) :
    InSet (InRange B 16) B 8 ∧ InSet (InRange B 16) (B + 8#64) 8 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  · unfold InRange; rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of_q806x _ _ (by omega)]; omega

theorem slots16 {s : State} {B : BitVec 64} {m m' : Memory}
    (h : Slots s B m) (hb : B.toNat + 80 ≤ 2 ^ 64)
    (hm : ∀ a, InRange B 80 a → B.toNat + 16 ≤ a.toNat → m'.read8 a = m.read8 a) :
    Slots s B m' := by
  have r : ∀ o : Nat, 16 ≤ o → o + 8 ≤ 80 →
      m'.read64 (B + BitVec.ofNat 64 o) = m.read64 (B + BitVec.ofNat 64 o) := by
    intro o h1 ho
    refine read64_congr (P := fun a => InRange B 80 a ∧ B.toNat + 16 ≤ a.toNat)
      (fun a ha => hm a ha.1 ha.2) _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InRange
    rw [toNat_add_of_q806x _ _ (by omega)]
    omega
  obtain ⟨h16, h24, h32, h40, h48, h56, h64, h72⟩ := h
  exact ⟨(r 16 (by omega) (by omega)).trans h16, (r 24 (by omega) (by omega)).trans h24,
    (r 32 (by omega) (by omega)).trans h32, (r 40 (by omega) (by omega)).trans h40,
    (r 48 (by omega) (by omega)).trans h48, (r 56 (by omega) (by omega)).trans h56,
    (r 64 (by omega) (by omega)).trans h64, (r 72 (by omega) (by omega)).trans h72⟩

/-- Frame bytes are outside the method's footprint at `sp = B`. -/
theorem notFp_frame2 {prog : Program}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {U : State}
    (hU : U.sp = B) {a : BitVec 64} (ha : InRange B 80 a) :
    ¬ HeapCallFp env p.L p.stackLo U (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ (sealvShape p).outs ++ (sealvShape p).cells.map cellBuf, InBuf x a) a := by
  intro h
  rcases h with h | h | h | h | h | h | h | ⟨x, hx, hin⟩
  · exact notFp_frame hH H hU (extra := fun _ => False) (fun a h => h.elim) ha (Or.inl h)
  · exact notFp_frame hH H hU (extra := fun _ => False) (fun a h => h.elim) ha (Or.inr (Or.inl h))
  · exact notFp_frame hH H hU (extra := fun _ => False) (fun a h => h.elim) ha
      (Or.inr (Or.inr (Or.inl h)))
  · exact notFp_frame hH H hU (extra := fun _ => False) (fun a h => h.elim) ha
      (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact notFp_frame hH H hU (extra := ErrStatic) (fun a h => Or.inl h) ha
      (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact notFp_frame hH H hU (extra := InLive p.O) (fun a h => Or.inr h) ha
      (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact H.objNF hH h ha
  · have hall : x ∈ (sealvShape p).all := by
      rcases List.mem_append.1 hx with h' | h'
      · exact mem_all_of_outs h'
      · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h')
    exact (H.bufs false hall hin).2.1 (by rw [H.sp false]; exact H.frame ha)

set_option maxHeartbeats 8000000 in
/-- 0x1005638: the method call, then `after`. -/
theorem meth_call {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : G p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005638#64) (h8 : ∀ b, (X b).regs.read 8#5 = p.advAt)
    (h9 : ∀ b, (X b).regs.read 9#5 = len64 p.adv.length)
    (hsz1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hsz2 : sizesValid (p.adv.map Prod.snd) = true) :
    Reach k s X (FinQ HInv EInv env p s) := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  obtain ⟨c0, hc0, -, -, -⟩ := H.cinv false
  have h0 : p.q ≠ 0#64 := hc0.1
  have hb : p.q.toNat + ctxSize ≤ 2 ^ 48 := hc0.2.1
  have ilX : ∀ b, ImageLoaded (X b) := fun b =>
    imageLoaded_wrote (H.il b) (hG.mem b) (fun x hx => H.frameImg x hx)
  -- ldr x10, [x0]
  refine stepLdr 0x1005638#64 0x4638 .W64 .X64 10#5 (.Offset (.gpr 0#5) 0#64) p.q
    (fun _ => aeadAddr p.ae) (by rfl) rfl (by omega) (by omega) rfl hG.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), hG.r0 b, BitVec.add_zero]) (fun b => ?_) (fun b => ?_) ?_
  · have := rwN_sub (obj_rw hH (H.A b) H.obj h0 hb) 0 8 (by unfold ctxSize; omega)
    rw [BitVec.add_zero] at this
    exact (hG.mem b).rwN_q806x this
  · simp only [ldVal, Mem.readSized]
    rw [read64_congr (P := fun a => ¬ InRange B 80 a) (fun a ha => (hG.mem b).rd a ha) p.q
      (fun i hi => H.objNF hH (ctxObj_add h0 hb (i := i) (by unfold ctxSize; omega)))]
    obtain ⟨c, hc⟩ := H.ctx b
    rw [read64_ctx hc]
    unfold aeadWord; rw [H.z]; rfl
  -- ldr x10, [x10, #0x28]
  obtain ⟨si, hsi, hsa, hsv⟩ := sealv_slot p.ae
  refine stepLdrR 0x100563c#64 0x463c .W64 .X64 10#5 (.Offset (.gpr 10#5) 0x28#64)
    (aeadAddr p.ae + 0x28#64) (fun _ => glueSealAddr p.ae) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => hG.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg (by rfl), rd_same]) (fun b => ?_) (fun b => ?_) ?_
  · rw [hsa]; exact rodata_canRead (ilX b) si 8 hsi
  · simp only [ldVal, Mem.readSized]
    rw [hsa, rodata_read64 (ilX b) si hsi, hsv]
  -- cbz x10
  refine stepA_q806x 0x1005640#64 0x4640 (.cbz .W64 false (.gpr 10#5) 0x2c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz' _ _ _ rfl (by rw [rd_same]; exact glueSealAddr_ne p.ae)) ?_
  -- mov x1, x23; mov x2, x22; mov x3, x21; mov x4, x20; mov x5, x19
  refine stepA_q806x 0x1005644#64 0x4644 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 23#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 23#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005648#64 0x4648 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 22#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x100564c#64 0x464c (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.regs.read 21#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005650#64 0x4650 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 4#5 (t.regs.read 20#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005654#64 0x4654 (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 5#5 (t.regs.read 19#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- stp x8, x9, [sp]
  have hrw0 : ∀ b, RwN (X b).mem B 8 := fun b => by
    have := H.rwF b 0 8 (by omega)
    rw [show B + BitVec.ofNat 64 0 = B from BitVec.add_zero _] at this
    exact (hG.mem b).rwN_q806x this
  have hrw8 : ∀ b, RwN (X b).mem (B + 8#64) 8 := fun b => (hG.mem b).rwN_q806x (H.rwF b 8 8 (by omega))
  refine stepStp_q806x 0x1005658#64 0x4658 (.gpr 8#5) (.gpr 9#5) (.Offset .sp 0#64) B
    (fun _ => p.advAt) (fun _ => len64 p.adv.length) (by rfl) rfl (by omega) (by omega)
    (fun b => hG.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0#64)
    (fun b => (ea_sp (hG.sp b) 0#64).trans (by rw [BitVec.add_zero]))
    hrw0 hrw8 (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
    exact h8 b
  · simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
    exact h9 b
  -- blr x10
  refine stepA_q806x 0x100565c#64 0x465c (.blr (.gpr 10#5))
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.regs.read 10#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hG.good b).1 ((Wrote.refl_q806x (InRange B 80) _).then64_q806x _ (H.inF 0 8 (by omega) |>
        fun h => by rw [show B + BitVec.ofNat 64 0 = B from BitVec.add_zero _] at h; exact h)
        (hrw0 b) |>.then64_q806x _ (H.inF 8 8 (by omega)) (hrw8 b)) (fun x hx => H.frameImg x hx),
      (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_blr' _ _ rfl) ?_
  refine reach_named fun U hU => ?_
  have hB16 : B.toNat + 16 < 2 ^ 64 := by omega
  have uF : ∀ b, (U b).mem = ((X b).mem.write64 B p.advAt).write64 (B + 8#64)
        (len64 p.adv.length) ∧
      (U b).sp = (X b).sp ∧ (U b).os = (X b).os ∧ (U b).tpidrEl0 = (X b).tpidrEl0 ∧
      (U b).vregs = (X b).vregs ∧ (U b).fpsr = (X b).fpsr ∧ (U b).exclFails = (X b).exclFails ∧
      (U b).status = (X b).status ∧ (U b).dit = (X b).dit := fun b => by
    subst hU; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have uS : ∀ b, (U b).sp = B := fun b => (uF b).2.1.trans (hG.sp b)
  have uP : ∀ b, (U b).pc = glueSealAddr p.ae := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have u30 : ∀ b, (U b).regs.read 30#5 = 0x1005660#64 := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have uR : ∀ b (i : BitVec 5), i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 10#5 →
      i ≠ 30#5 → (U b).regs.read i = (X b).regs.read i := by
    intro b i n1 n2 n3 n4 n5 n10 n30
    subst hU; simp only [rd_write_q806x, n1, n2, n3, n4, n5, n10, n30, ↓reduceIte]
  have ua : ∀ b, (U b).regs.read 0#5 = p.q ∧ (U b).regs.read 1#5 = p.iovAt ∧
      (U b).regs.read 2#5 = len64 p.iov.length ∧ (U b).regs.read 3#5 = p.tag.1 ∧
      (U b).regs.read 4#5 = len64 p.tag.2 ∧ (U b).regs.read 5#5 = p.cell ∧
      (U b).regs.read 6#5 = p.nonce.1 ∧ (U b).regs.read 7#5 = len64 p.nonce.2 := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact ⟨hG.r0 b, hG.r23 b, hG.r22 b, hG.r21 b, hG.r20 b, hG.r19 b, hG.r6 b, hG.r7 b⟩
  have hrr : ∀ b i (h : i < 8), (U b).regs.read (BitVec.ofNat 5 i) =
      (glueSealShape p).args[i]'(by simp [glueSealShape]; omega) := by
    intro b i hi
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := ua b
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
  have hin0 : InSet (InRange B 80) B 8 := by
    have := H.inF 0 8 (by omega)
    rwa [show B + BitVec.ofNat 64 0 = B from BitVec.add_zero _] at this
  have hrs0 : ∀ b, RwN (s b).mem B 8 := fun b => by
    have := H.rwF b 0 8 (by omega)
    rwa [show B + BitVec.ofNat 64 0 = B from BitVec.add_zero _] at this
  have hwU : ∀ b, Wrote (InRange B 80) (s b).mem (U b).mem := fun b => by
    rw [(uF b).1]
    exact ((hG.mem b).then64_q806x _ hin0 (hrs0 b)).then64_q806x _ (H.inF 8 8 (by omega)) (H.rwF b 8 8 (by omega))
  have hw16 : ∀ b, Wrote (InRange B 16) (X b).mem (U b).mem := fun b => by
    rw [(uF b).1]
    exact ((Wrote.refl_q806x _ _).then64_q806x _ (inRange_B16 hB16).1 (hrw0 b)).then64_q806x _
      (inRange_B16 hB16).2 (hrw8 b)
  have ilU : ∀ b, ImageLoaded (U b) := fun b =>
    imageLoaded_wrote (H.il b) (hwU b) (fun x hx => H.frameImg x hx)
  have hgU : Good U := fun b => ⟨code_of_loaded_q806x (ilU b),
    by rw [(uF b).2.2.2.2.2.2.2.1]; exact (hG.good b).2.1,
    by rw [(uF b).2.2.2.2.2.2.2.2]; exact (hG.good b).2.2⟩
  have hq1 : ∀ b, Quiet (GW p (sealvShape p) (s b)) (s b) (U b) := fun b =>
    ⟨fun a ha => ⟨(hwU b).perm a, (hwU b).vm a, (hwU b).rd a (fun hF =>
      ha (Or.inl (by rw [H.sp b]; exact H.frame hF)))⟩,
      fun a _ => ⟨(hwU b).perm a, (hwU b).vm a⟩, (uF b).2.2.1.trans (hG.os b),
      (uF b).2.2.2.1.trans (hG.tp b)⟩
  have hspU : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [uS b, H.spn b]; omega
  have a08 : Apart B 8 (B + 8#64) 8 :=
    apart_of_lt (by omega) (by rw [toNat_add_of_q806x _ _ (by omega)]; omega)
      (Or.inl (by rw [toNat_add_of_q806x _ _ (by omega)]; omega))
  have hst0 : ∀ b, (U b).mem.read64 B = p.advAt := fun b => by
    rw [(uF b).1, read64_write64_apart _ _ _ _ a08, read64_write64_same]
  have hst1 : ∀ b, (U b).mem.read64 (B + 8#64) = len64 p.adv.length := fun b => by
    rw [(uF b).1, read64_write64_same]
  -- the secrets at the call
  have hlowU : LowEq (callSec p B) (U false) (U true) := by
    refine G.low H hG hgU hwU (fun b => (uF b).2.1) (fun b => (uF b).2.2.1)
      (fun b => (uF b).2.2.2.1) (fun b => (uF b).2.2.2.2.1) (fun b => (uF b).2.2.2.2.2.1)
      (fun b => (uF b).2.2.2.2.2.2.1) (fun i hi => ?_) (fun i h => h) (fun i h => h) trivial
      (fun a hF h => ⟨Or.inl h, fun h16 => hF (by unfold InRange at h16 ⊢; omega)⟩)
      (fun a ha hF => ?_) (by rw [uP, uP])
    · have hlt := i.isLt
      rcases Nat.lt_or_ge i.toNat 8 with h | h
      · have e : i = BitVec.ofNat 5 i.toNat := by simp
        rw [e, hrr false i.toNat h, hrr true i.toNat h]
      · have hs : ¬ p.sec.regs i := fun h' => hi ⟨h, Or.inr h'⟩
        have h29 : 29 < i.toNat := by
          rcases Nat.lt_or_ge 29 i.toNat with h' | h'
          · exact h'
          · exact absurd ⟨h, Or.inl h'⟩ hi
        rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
        · have : i = 30#5 := by bv_omega
          subst this; rw [u30, u30]
        · have e31 : i = 31#5 := by bv_omega
          subst e31
          rw [uR false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide),
            uR true _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide),
            hG.keep false _ (Or.inr (Or.inr rfl)), hG.keep true _ (Or.inr (Or.inr rfl))]
          exact H.low.1 _ hs
    · by_cases h16 : InRange B 16 a
      · rw [(uF false).1, (uF true).1]
        rcases inRange16 hB16 h16 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · apply read8_write64_cong
          intro hne
          apply read8_write64_cong
          intro hne'
          exact absurd rfl (hne' i hi)
        · apply read8_write64_cong
          intro hne
          exact absurd rfl (hne i hi)
      · exact absurd ⟨Or.inr (H.frame hF), h16⟩ ha
  have hpre : ∀ b, EnvOk (U b) ∧ (U b).dit = true ∧ (U b).sp.toNat % 16 = 0 ∧
      (U b).regs.read 30 ∈ returnSites (glueSealAddr p.ae) ∧
      (ApiPre HInv EInv env (callP p B) (glueSealShape (callP p B)) (U b) ∧ (callP p B).ae = p.ae ∧
        GluePre (callP p B) (U b)) := fun b =>
    ⟨Wrote.envOk (s' := U b) (hwU b) (fun x hx => H.frameImg x hx)
      ((uF b).2.2.2.1.trans (hG.tp b)) (H.env b), (hgU b).2.2, by rw [uS b]; exact hal,
      by show (U b).regs.read 30#5 ∈ _; rw [u30 b]; exact site_meth p.ae,
      meth_pre hH hErr H b (hwU b) (uS b) ((uF b).2.2.1.trans (hG.os b))
        ((uF b).2.2.2.1.trans (hG.tp b)) (hrr b) (hst0 b) (hst1 b) hsz1 hsz2⟩
  refine reach_call (hS env p.ae) (callP p B) uP (fun b => (hgU b).2.1) ilU (fun b => ?_) hpre
    hlowU (fun b => by rw [uS b, H.spn b]; omega) (fun b w s' h => h.1.1.1.1)
    (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [uP b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, u30 b] at h
      revert h; cases p.ae <;> decide
    · rw [(hgU b).2.1] at h; cases h
    · rw [(hgU b).2.1] at h; cases h
  -- after the method
  have hpost := fun b => (hpT b).2.2.1
  have habi := fun b => (hpost b).1.1
  have tS : ∀ b, (T b).sp = B := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = 0x1005660#64 := fun b => ((habi b).2.1).trans (u30 b)
  have tK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (X b).regs.read i := fun b i h1 h2 =>
    ((habi b).2.2.2.1 i h1 h2).trans (uR b i (lo_ne h1 (by decide)) (lo_ne h1 (by decide))
      (lo_ne h1 (by decide)) (lo_ne h1 (by decide)) (lo_ne h1 (by decide)) (lo_ne h1 (by decide))
      (by rintro rfl; simp at h2))
  have tF : ∀ b a, InRange B 80 a → B.toNat + 16 ≤ a.toNat → (T b).mem.read8 a = (X b).mem.read8 a := by
    intro b a ha h16
    rw [((hpost b).1.2.1 a (notFp_frame2 hH H (uS b) ha)).2.2]
    exact (hw16 b).rd a (fun h => by unfold InRange at h; omega)
  have hc : Hc HInv EInv env p s B w T := by
    refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (habi b).1,
        (hpT b).2.1.trans (hgU b).2.2⟩, hilT,
      tS, fun b => acc_meth hH (H.A b) rfl rfl rfl rfl rfl rfl rfl rfl rfl (hq1 b) (hspU b)
        (hpost b) (hpT b).1 (fun _ => (hpT b).2.2.2.1) H.obj,
      fun b => slots16 (hG.slot b) (by omega) (tF b), lowEq_mono ?_ hlT,
      fun b i h1 h2 => ((habi b).2.2.2.2 i h1 h2).trans (by rw [(uF b).2.2.2.2.1, hG.vregs b]),
      fun b i h1 h2 => (tK b i (by omega) (by omega)).trans (hG.keep b i (Or.inl ⟨h1, h2⟩)),
      fun b => (tK b _ (by decide) (by decide)).trans (hG.r19 b),
      fun b => (tK b _ (by decide) (by decide)).trans (hG.r20 b),
      fun b => (tK b _ (by decide) (by decide)).trans (hG.r21 b),
      fun b => (tK b _ (by decide) (by decide)).trans (hG.r23 b)⟩
    refine ⟨fun i h => ?_, fun i h => h, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
    · rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h.symm
      · exact Or.inr (by omega)
    · rcases h with ⟨h | h, -⟩ | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · rw [uS false] at h
        refine Or.inr (Or.inr (Or.inl ?_))
        unfold stackBelow at h ⊢
        rw [toNat_add_of_q806x _ _ (by omega)]
        exact ⟨h.1, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact h.elim
  exact after hH hErr hM H hc tP (fun b => (hpT b).2.2.2.2.1)
    (fun h b => (hpT b).2.2.2.2.2 h) (fun h => tagLen_of_ok h)
    (fun b => (tK b _ (by decide) (by decide)).trans (hG.r22 b))
    (fun b => (tK b _ (by decide) (by decide)).trans (hG.r24 b))

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvAlias
/-!
# q798 `EVP_AEAD_CTX_sealv`: the in-place check over the iovecs (0x1005558-0x1005598)

```
1005558 cbz x22, 1005638          ; num_iovec == 0
100555c add x10, x23, #0x10       ; &iovec[0].len
1005560 mov x11, x22
1005564 b 1005574
1005568 subs x11, x11, #1         ; latch
100556c add x10, x10, #0x18
1005570 b.eq 1005638              ; the method call
1005574 ldp x13, x12, [x10, #-0x10]   ; out, in
1005578 cmp x12, x13
100557c b.eq 1005568              ; in place
1005580 ldr x14, [x10]            ; len
1005584 add x15, x14, x12
1005588 cmp x15, x13
100558c b.ls 1005568              ; in + len <= out
1005590 add x13, x14, x13
1005594 cmp x13, x12
1005598 b.ls 1005568              ; out + len <= in
100559c ...                       ; never: ApiPre's aliasing clause
```
`al_entry`: from `G` states at 0x1005558 (with `x8`, `x9` the AD span) to `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem exec_cbz_z' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem cond_eqB (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).snd = decide (x = y) := addWC_z x y

theorem cond_lsB (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).snd = decide (x.toNat ≤ y.toNat) := by
  show (!((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z)) = _
  rw [addWC_c, addWC_z]
  by_cases h2 : x = y
  · subst h2; simp
  · have h3 : x.toNat ≠ y.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
    by_cases h1 : y.toNat ≤ x.toNat
    · rw [decide_eq_true h1, decide_eq_false h2,
        decide_eq_false (show ¬ x.toNat ≤ y.toNat by omega)]; rfl
    · rw [decide_eq_false h1, decide_eq_true (show x.toNat ≤ y.toNat by omega)]; rfl

theorem cond_ccB (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).snd = decide (x.toNat < y.toNat) := by
  show (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [addWC_c]
  by_cases h1 : y.toNat ≤ x.toNat
  · rw [decide_eq_true h1, decide_eq_false (show ¬ x.toNat < y.toNat by omega)]; rfl
  · rw [decide_eq_false h1, decide_eq_true (show x.toNat < y.toNat by omega)]; rfl

theorem toNat_lenAdd (x : BitVec 64) (n : Nat) (h : x.toNat + n < 2 ^ 64) :
    (BitVec.ofNat 64 n + x).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem mid_ne {i : BitVec 5} (h : i.toNat < 12 ∨ 19 ≤ i.toNat) {d : BitVec 5}
    (h1 : 12 ≤ d.toNat) (h2 : d.toNat < 19) : i ≠ d := by
  rintro rfl; omega

theorem mids {i : BitVec 5} (hi : i.toNat < 12 ∨ 19 ≤ i.toNat) :
    i ≠ 12#5 ∧ i ≠ 13#5 ∧ i ≠ 14#5 ∧ i ≠ 15#5 :=
  ⟨mid_ne hi (by decide) (by decide), mid_ne hi (by decide) (by decide),
    mid_ne hi (by decide) (by decide), mid_ne hi (by decide) (by decide)⟩

theorem greg_lo {i : BitVec 5} (hi : GReg i) : i.toNat < 8 ∨ 19 ≤ i.toNat := by
  rcases hi with rfl | rfl | rfl | h
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr h

theorem scr_ne {i : BitVec 5} (hi : i.toNat < 8 ∨ 19 ≤ i.toNat) {d : BitVec 5}
    (h1 : 8 ≤ d.toNat) (h2 : d.toNat < 19) : i ≠ d := by
  rintro rfl; omega

theorem mem_ins_iov {p : ApiArgs} {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).inBuf ∈ (sealvShape p).ins := by
  simp only [sealvShape, List.mem_append, List.mem_map]
  exact Or.inr ⟨_, List.getElem_mem hj, rfl⟩

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem G.arr (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : G p s B X) (b : Bool)
    {x : Buf} (hx : x ∈ (sealvShape p).arrays) {a : BitVec 64} (ha : InBuf x a) :
    (X b).mem.read8 a = (s b).mem.read8 a ∧ IsReadable (X b).mem a :=
  ⟨(hG.mem b).rd a (H.arrNF b hx ha), isReadable_congr ⟨(hG.mem b).perm a, (hG.mem b).vm a⟩
    (H.rdIn b (List.mem_append_right _ hx) ha)⟩

theorem G.iov (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : G p s B X) (b : Bool)
    {j o : Nat} (hj : j < p.iov.length) (ho : o + 8 ≤ 24) :
    (X b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + o)) 8 = true ∧
    (X b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) =
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hin : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + o) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InBuf InRange; dsimp only
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  exact ⟨canRead_r (fun i hi => (hG.arr H b mem_arr_iov (hin i hi)).2),
    read64_congr (P := InBuf (p.iovAt, 24 * p.iov.length))
      (fun a ha => (hG.arr H b mem_arr_iov ha).1) _ hin⟩

theorem G.adv (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : G p s B X) (b : Bool)
    {j o : Nat} (hj : j < p.adv.length) (ho : o + 8 ≤ 16) :
    (X b).mem.canRead (p.advAt + BitVec.ofNat 64 (16 * j + o)) 8 = true ∧
    (X b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + o)) =
      (s b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + o)) := by
  have hl : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_adv)
  have hin : ∀ i, i < 8 → InBuf (p.advAt, 16 * p.adv.length)
      (p.advAt + BitVec.ofNat 64 (16 * j + o) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InBuf InRange; dsimp only
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  exact ⟨canRead_r (fun i hi => (hG.arr H b mem_arr_adv (hin i hi)).2),
    read64_congr (P := InBuf (p.advAt, 16 * p.adv.length))
      (fun a ha => (hG.arr H b mem_arr_adv ha).1) _ hin⟩

theorem Hyp.iovIn (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.iov.length) :
    (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 8)) = (p.iov[j]'hj).2.1 := by
  rw [read64_of_readLe (H.iov b j hj).2.1]; simp

/-- ApiPre's aliasing clause for an iovec: in place, or the two spans apart. -/
theorem Hyp.iovAlias (H : Hyp HInv EInv env p s B) {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).2.1 = (p.iov[j]'hj).1 ∨
    (p.iov[j]'hj).2.1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).1.toNat ∨
    (p.iov[j]'hj).1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).2.1.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  have hj1 : j < (sealvShapeL p).outs.length := by simp [sealvShapeL, sealvShape]; omega
  have hk1 : (p.adv.length + j) + 1 < (sealvShapeL p).ins.length := by simp [sealvShapeL, sealvShape]; omega
  have e1 : (sealvShapeL p).outs[j]'hj1 = (p.iov[j]'hj).outBuf := by
    simp [sealvShapeL, sealvShape, List.getElem_append_left, hj]
  have e2 : (sealvShapeL p).ins[(p.adv.length + j) + 1]'hk1 = (p.iov[j]'hj).inBuf := by
    simp [sealvShapeL, sealvShape, List.getElem_append_right]
  have lo := H.lt48 (mem_all_of_outs (mem_outs_iov hj))
  have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
  simp only [Iovec.outBuf, Iovec.inBuf] at lo li
  rcases h j hj1 _ hk1 with hd | ⟨-, he⟩
  · rw [e1, e2] at hd
    right
    by_cases c1 : (p.iov[j]'hj).2.1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).1.toNat
    · exact Or.inl c1
    by_cases c2 : (p.iov[j]'hj).1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).2.1.toNat
    · exact Or.inr c2
    exfalso
    by_cases c3 : (p.iov[j]'hj).2.1.toNat ≤ (p.iov[j]'hj).1.toNat
    · exact hd (p.iov[j]'hj).1
        (by unfold InBuf InRange Iovec.outBuf; dsimp only; constructor <;> omega)
        (by unfold InBuf InRange Iovec.inBuf; dsimp only; constructor <;> omega)
    · exact hd (p.iov[j]'hj).2.1
        (by unfold InBuf InRange Iovec.outBuf; dsimp only; constructor <;> omega)
        (by unfold InBuf InRange Iovec.inBuf; dsimp only; constructor <;> omega)
  · rw [e1, e2] at he
    exact Or.inl he.symm

theorem L3.scr {X X' : Bool → State} {j m : Nat} (h : L3 p s B X j m) (hg : Good X')
    (hm : ∀ b, (X' b).mem = (X b).mem) (hsp : ∀ b, (X' b).sp = (X b).sp)
    (hos : ∀ b, (X' b).os = (X b).os) (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0)
    (hv : ∀ b, (X' b).vregs = (X b).vregs) (hf : ∀ b, (X' b).fpsr = (X b).fpsr)
    (he : ∀ b, (X' b).exclFails = (X b).exclFails)
    (hr : ∀ b (i : BitVec 5), i.toNat < 12 ∨ 19 ≤ i.toNat →
      (X' b).regs.read i = (X b).regs.read i) : L3 p s B X' j m := by
  refine ⟨h.g.regs hg hm hsp hos htp hv hf he (fun b i hi => hr b i ?_),
    fun b => (hr b _ (Or.inl (by decide))).trans (h.r8 b),
    fun b => (hr b _ (Or.inl (by decide))).trans (h.r9 b),
    fun b => (hr b _ (Or.inl (by decide))).trans (h.r10 b),
    fun b => (hr b _ (Or.inl (by decide))).trans (h.r11 b)⟩
  rcases hi with rfl | rfl | rfl | h
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr h

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

set_option maxHeartbeats 4000000 in
/-- 0x1005574: load `out`, `in`; in place goes to the latch. -/
theorem al_head (H : Hyp HInv EInv env p s B) {j m : Nat} (hjm : j + (m + 1) = p.iov.length)
    {X : Bool → State} (hX : L3 p s B X j m) (hpc : ∀ b, (X b).pc = 0x1005574#64)
    (hL : ∀ X', L3 p s B X' j m → (∀ b, (X' b).pc = 0x1005568#64) → Reach k s X' Q)
    (hK : (p.iov[j]'(by omega)).2.1 ≠ (p.iov[j]'(by omega)).1 → ∀ X', L3 p s B X' j m →
      (∀ b, (X' b).pc = 0x1005580#64) →
      (∀ b, (X' b).regs.read 12#5 = (p.iov[j]'(by omega)).2.1) →
      (∀ b, (X' b).regs.read 13#5 = (p.iov[j]'(by omega)).1) → Reach k s X' Q) :
    Reach k s X Q := by
  have hj : j < p.iov.length := by omega
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have ea0 : ∀ b, (X b).regs.read 10#5 + 0xfffffffffffffff0#64 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 0) := fun b => by
    rw [hX.r10 b, BitVec.add_assoc, show 24 * j + 16 = (24 * j + 0) + 16 from rfl,
      BitVec.ofNat_add, BitVec.add_assoc,
      show (BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 : BitVec 64) = 0#64 by decide,
      BitVec.add_zero]
  have ea8 : p.iovAt + BitVec.ofNat 64 (24 * j + 0) + 8#64 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have i0 := fun b => G.iov H hX.g b hj (o := 0) (by omega)
  have i8 := fun b => G.iov H hX.g b hj (o := 8) (by omega)
  -- ldp x13, x12, [x10, #-0x10]
  refine stepLdpR 0x1005574#64 0x4574 13#5 12#5 (.Offset (.gpr 10#5) 0xfffffffffffffff0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 0)) (fun _ => (p.iov[j]'hj).1)
    (fun _ => (p.iov[j]'hj).2.1) (by rfl) rfl (by omega) (by omega) rfl rfl hX.g.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), ea0 b]) (fun b => (i0 b).1)
    (fun b => by rw [ea8]; exact (i8 b).1)
    (fun b => by rw [(i0 b).2, H.iovOut b hj])
    (fun b => by rw [ea8, (i8 b).2, H.iovIn b hj]) ?_
  -- cmp x12, x13
  refine stepA_q806x 0x1005578#64 0x4578 (.addSubShift .W64 .SUBS .xzr (.gpr 12#5) (.gpr 13#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 12#5) (~~~(t.regs.read 13#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x1005574#64 + 4#64 : BitVec 64) = 0x1005578#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .EQ (AddWithCarry64
      ((((X b).regs.write 13#5 (p.iov[j]'hj).1).write 12#5 (p.iov[j]'hj).2.1).read 12#5)
      (~~~((((X b).regs.write 13#5 (p.iov[j]'hj).1).write 12#5 (p.iov[j]'hj).2.1).read 13#5))
      true).snd = decide ((p.iov[j]'hj).2.1 = (p.iov[j]'hj).1) := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact cond_eqB _ _
  have hsc : ∀ (X' : Bool → State), (∀ b, X' b = { X b with
      regs := ((X b).regs.write 13#5 (p.iov[j]'hj).1).write 12#5 (p.iov[j]'hj).2.1,
      pstate := (AddWithCarry64
        ((((X b).regs.write 13#5 (p.iov[j]'hj).1).write 12#5 (p.iov[j]'hj).2.1).read 12#5)
        (~~~((((X b).regs.write 13#5 (p.iov[j]'hj).1).write 12#5 (p.iov[j]'hj).2.1).read 13#5))
        true).snd,
      pc := (X' b).pc }) → L3 p s B X' j m := by
    intro X' e
    refine hX.scr (fun b => by rw [e b]; exact hX.g.good b) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b i hi => ?_)
    rw [e b]
    exact (rd_ne _ _ _ _ (mid_ne hi (by decide) (by decide))).trans
      (rd_ne _ _ _ _ (mid_ne hi (by decide) (by decide)))
  by_cases heq : (p.iov[j]'hj).2.1 = (p.iov[j]'hj).1
  · refine stepA_q806x 0x100557c#64 0x457c (.bCond .EQ 0xffffffffffffffec#64)
      (fun _ t => { t with pc := t.pc + 0xffffffffffffffec#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by show (0x1005574#64 + 4#64 + 4#64 : BitVec 64) = 0x100557c#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp [heq])) ?_
    exact hL _ (hsc _ (fun b => rfl)) (fun b => by
      show (0x1005574#64 + 4#64 + 4#64 + 0xffffffffffffffec#64 : BitVec 64) = 0x1005568#64; decide)
  · refine stepA_q806x 0x100557c#64 0x457c (.bCond .EQ 0xffffffffffffffec#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by show (0x1005574#64 + 4#64 + 4#64 : BitVec 64) = 0x100557c#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; simp [heq])) ?_
    exact hK heq _ (hsc _ (fun b => rfl)) (fun b => by
      show (0x1005574#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005580#64; decide)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])


set_option maxHeartbeats 4000000 in
/-- 0x1005580: not in place, so `in + len ≤ out` or `out + len ≤ in` (ApiPre): the latch. -/
theorem al_body (H : Hyp HInv EInv env p s B) {j m : Nat} (hjm : j + (m + 1) = p.iov.length)
    {X : Bool → State} (hX : L3 p s B X j m) (hpc : ∀ b, (X b).pc = 0x1005580#64)
    (hne : (p.iov[j]'(by omega)).2.1 ≠ (p.iov[j]'(by omega)).1)
    (h12 : ∀ b, (X b).regs.read 12#5 = (p.iov[j]'(by omega)).2.1)
    (h13 : ∀ b, (X b).regs.read 13#5 = (p.iov[j]'(by omega)).1)
    (hL : ∀ X', L3 p s B X' j m → (∀ b, (X' b).pc = 0x1005568#64) → Reach k s X' Q) :
    Reach k s X Q := by
  have hj : j < p.iov.length := by omega
  have i16 := fun b => G.iov H hX.g b hj (o := 16) (by omega)
  have lo := H.lt48 (mem_all_of_outs (mem_outs_iov hj))
  have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
  simp only [Iovec.outBuf, Iovec.inBuf] at lo li
  have hal := H.iovAlias hj
  -- ldr x14, [x10]
  refine stepLdrR 0x1005580#64 0x4580 .W64 .X64 14#5 (.Offset (.gpr 10#5) 0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2)
    (by rfl) rfl (by omega) (by omega) rfl hX.g.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), hX.r10 b, BitVec.add_zero]) (fun b => (i16 b).1)
    (fun b => by simp only [ldVal, Mem.readSized]; rw [(i16 b).2, H.iovLen b hj]) ?_
  -- add x15, x14, x12
  refine stepA_q806x 0x1005584#64 0x4584 (.addSubShift .W64 .ADD (.gpr 15#5) (.gpr 14#5) (.gpr 12#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 15#5 (t.regs.read 14#5 + t.regs.read 12#5),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x1005580#64 + 4#64 : BitVec 64) = 0x1005584#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- cmp x15, x13
  refine stepA_q806x 0x1005588#64 0x4588 (.addSubShift .W64 .SUBS .xzr (.gpr 15#5) (.gpr 13#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 15#5) (~~~(t.regs.read 13#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x1005580#64 + 4#64 + 4#64 : BitVec 64) = 0x1005588#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  have sc : ∀ b (i : BitVec 5), i.toNat < 12 ∨ 19 ≤ i.toNat → ∀ (v w u : BitVec 64),
      ((((X b).regs.write 14#5 v).write 15#5 w).write 13#5 u).read i = (X b).regs.read i ∧
      (((X b).regs.write 14#5 v).write 15#5 w).read i = (X b).regs.read i := by
    intro b i hi v w u
    obtain ⟨n12, n13, n14, n15⟩ := mids hi
    simp only [rd_write_q806x, n13, n14, n15, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  by_cases c1 : (p.iov[j]'hj).2.1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).1.toNat
  · refine stepA_q806x 0x100558c#64 0x458c (.bCond .LS 0xffffffffffffffdc#64)
      (fun _ t => { t with pc := t.pc + 0xffffffffffffffdc#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by show (0x1005580#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x100558c#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by
        simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
        rw [h12 b, h13 b, cond_lsB, toNat_lenAdd _ _ (by omega)]
        exact decide_eq_true c1)) ?_
    exact hL _ (hX.scr (fun b => hX.g.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ 0).2)) (fun b => by
        show (0x1005580#64 + 4#64 + 4#64 + 4#64 + 0xffffffffffffffdc#64 : BitVec 64) =
          0x1005568#64; decide)
  have c2 : (p.iov[j]'hj).1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).2.1.toNat := by
    rcases hal with h | h | h
    · exact absurd h hne
    · exact absurd h c1
    · exact h
  refine stepA_q806x 0x100558c#64 0x458c (.bCond .LS 0xffffffffffffffdc#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x1005580#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x100558c#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_f' _ _ _ (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      rw [h12 b, h13 b, cond_lsB, toNat_lenAdd _ _ (by omega)]
      exact decide_eq_false c1)) ?_
  -- add x13, x14, x13
  refine stepA_q806x 0x1005590#64 0x4590 (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 14#5) (.gpr 13#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 13#5 (t.regs.read 14#5 + t.regs.read 13#5),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x1005580#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005590#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- cmp x13, x12
  refine stepA_q806x 0x1005594#64 0x4594 (.addSubShift .W64 .SUBS .xzr (.gpr 13#5) (.gpr 12#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 13#5) (~~~(t.regs.read 12#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by
      show (0x1005580#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005594#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005598#64 0x4598 (.bCond .LS 0xffffffffffffffd0#64)
    (fun _ t => { t with pc := t.pc + 0xffffffffffffffd0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by
      show (0x1005580#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005598#64
      decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_t' _ _ _ (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      rw [h12 b, h13 b, cond_lsB, toNat_lenAdd _ _ (by omega)]
      exact decide_eq_true c2)) ?_
  exact hL _ (hX.scr (fun b => hX.g.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i hi => (sc b i hi _ _ _).1)) (fun b => by
      show (0x1005580#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 0xffffffffffffffd0#64 :
        BitVec 64) = 0x1005568#64
      decide)

set_option maxHeartbeats 4000000 in
/-- 0x1005568: the latch; out to the method call after the last iovec. -/
theorem al_latch (H : Hyp HInv EInv env p s B) {j m : Nat} (hjm : j + (m + 1) = p.iov.length)
    {X : Bool → State} (hX : L3 p s B X j m) (hpc : ∀ b, (X b).pc = 0x1005568#64)
    (hexit : m = 0 → ∀ X', G p s B X' → (∀ b, (X' b).pc = 0x1005638#64) →
      (∀ b, (X' b).regs.read 8#5 = p.advAt) →
      (∀ b, (X' b).regs.read 9#5 = len64 p.adv.length) → Reach k s X' Q)
    (hnext : ∀ m', m = m' + 1 → ∀ X', L3 p s B X' (j + 1) m' →
      (∀ b, (X' b).pc = 0x1005574#64) → Reach k s X' Q) :
    Reach k s X Q := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  -- subs x11, x11, #1
  refine stepA_q806x 0x1005568#64 0x4568 (.addSubImm .W64 .SUBS (.gpr 11#5) (.gpr 11#5) 0x001#12 false)
    (fun _ t => { t with
      regs := t.regs.write 11#5 (t.regs.read 11#5 - (0x001#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 11#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hX.g.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x10, x10, #0x18
  refine stepA_q806x 0x100556c#64 0x456c (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 10#5 + (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .EQ (AddWithCarry64 ((X b).regs.read 11#5)
      (~~~((0x001#12).zeroExtend 64)) true).snd = decide (m = 0) := fun b => by
    rw [hX.r11 b, cond_eqB]
    have e : BitVec.ofNat 64 (m + 1) = (0x001#12).zeroExtend 64 ↔ m = 0 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m + 1 < 2 ^ 64 by omega)] at this
        have h1 : ((0x001#12).zeroExtend 64 : BitVec 64).toNat = 1 := by decide
        omega
      · rintro rfl; rfl
    exact decide_eq_decide.mpr e
  have v11 : ∀ b, (X b).regs.read 11#5 - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 m :=
    fun b => by
      rw [hX.r11 b, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
  have v10 : ∀ b, (X b).regs.read 10#5 + (0x018#12).zeroExtend 64 =
      p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16) := fun b => by
    rw [hX.r10 b, BitVec.add_assoc, show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, show 24 * j + 16 + 24 = 24 * (j + 1) + 16 by omega]
  have hG : ∀ X' : Bool → State, (∀ b, X' b = { X b with
      regs := ((X b).regs.write 11#5 ((X b).regs.read 11#5 - (0x001#12).zeroExtend 64)).write
        10#5 (((X b).regs.write 11#5 ((X b).regs.read 11#5 - (0x001#12).zeroExtend 64)).read
          10#5 + (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 ((X b).regs.read 11#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
      pc := (X' b).pc }) → G p s B X' ∧ (∀ b, (X' b).regs.read 8#5 = p.advAt) ∧
        (∀ b, (X' b).regs.read 9#5 = len64 p.adv.length) ∧
        (∀ b, (X' b).regs.read 10#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) ∧
        (∀ b, (X' b).regs.read 11#5 = BitVec.ofNat 64 m) := by
    intro X' e
    refine ⟨hX.g.regs (fun b => by rw [e b]; exact hX.g.good b) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b i hi => ?_), fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_⟩
    · rw [e b]
      have n10 := scr_ne (greg_lo hi) (d := 10#5) (by decide) (by decide)
      have n11 := scr_ne (greg_lo hi) (d := 11#5) (by decide) (by decide)
      simp only [rd_write_q806x, n10, n11, ↓reduceIte]
    · rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r8 b
    · rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r9 b
    · rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v10 b
    · rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v11 b
  by_cases hm : m = 0
  · refine stepA_q806x 0x1005570#64 0x4570 (.bCond .EQ 0xc8#64)
      (fun _ t => { t with pc := t.pc + 0xc8#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (X b).pc + 4#64 + 4#64 + 0xc8#64 = 0x1005638#64 := fun b => by
      rw [hpc b]; rfl
    refine hexit hm _ ?_ ep ?_ ?_
    · exact (hG _ (fun b => rfl)).1
    · exact (hG _ (fun b => rfl)).2.1
    · exact (hG _ (fun b => rfl)).2.2.1
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine stepA_q806x 0x1005570#64 0x4570 (.bCond .EQ 0xc8#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (X b).pc + 4#64 + 4#64 + 4#64 = 0x1005574#64 := fun b => by
      rw [hpc b]; rfl
    refine hnext m' rfl _ ?_ ep
    exact ⟨(hG _ (fun b => rfl)).1, (hG _ (fun b => rfl)).2.1, (hG _ (fun b => rfl)).2.2.1,
      (hG _ (fun b => rfl)).2.2.2.1, (hG _ (fun b => rfl)).2.2.2.2⟩

/-- The in-place loop, by induction on the iovecs left. -/
theorem al_loop (H : Hyp HInv EInv env p s B)
    (hexit : ∀ X', G p s B X' → (∀ b, (X' b).pc = 0x1005638#64) →
      (∀ b, (X' b).regs.read 8#5 = p.advAt) →
      (∀ b, (X' b).regs.read 9#5 = len64 p.adv.length) → Reach k s X' Q) :
    ∀ m j (X : Bool → State), j + (m + 1) = p.iov.length → L3 p s B X j m →
      (∀ b, (X b).pc = 0x1005574#64) → Reach k s X Q := by
  intro m
  induction m with
  | zero =>
    intro j X hjm hX hpc
    have hL : ∀ X', L3 p s B X' j 0 → (∀ b, (X' b).pc = 0x1005568#64) → Reach k s X' Q :=
      fun X' hX' hpc' => al_latch H hjm hX' hpc' (fun _ => hexit)
        (fun m' h => absurd h (by omega))
    exact al_head H hjm hX hpc hL
      (fun hne X' hX' hpc' h12 h13 => al_body H hjm hX' hpc' hne h12 h13 hL)
  | succ m ih =>
    intro j X hjm hX hpc
    have hL : ∀ X', L3 p s B X' j (m + 1) → (∀ b, (X' b).pc = 0x1005568#64) →
        Reach k s X' Q :=
      fun X' hX' hpc' => al_latch H hjm hX' hpc' (fun h => absurd h (by omega))
        (fun m' h X'' hX'' hpc'' => by
          have e : m' = m := by omega
          subst e
          exact ih (j + 1) X'' (by omega) hX'' hpc'')
    exact al_head H hjm hX hpc hL
      (fun hne X' hX' hpc' h12 h13 => al_body H hjm hX' hpc' hne h12 h13 hL)

set_option maxHeartbeats 4000000 in
/-- 0x1005558: the in-place check over the iovecs, then the method call. -/
theorem al_entry (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : G p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005558#64) (h8 : ∀ b, (X b).regs.read 8#5 = p.advAt)
    (h9 : ∀ b, (X b).regs.read 9#5 = len64 p.adv.length)
    (hsz1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hsz2 : sizesValid (p.adv.map Prod.snd) = true) :
    Reach k s X (FinQ HInv EInv env p s) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hexit : ∀ X', G p s B X' → (∀ b, (X' b).pc = 0x1005638#64) →
      (∀ b, (X' b).regs.read 8#5 = p.advAt) →
      (∀ b, (X' b).regs.read 9#5 = len64 p.adv.length) → Reach k s X' (FinQ HInv EInv env p s) :=
    fun X' hG' hpc' h8' h9' => meth_call hH hErr hS hM H hG' hpc' h8' h9' hsz1 hsz2
  by_cases hn : p.iov.length = 0
  · refine stepA_q806x 0x1005558#64 0x4558 (.cbz .W64 false (.gpr 22#5) 0xe0#64)
      (fun _ t => { t with pc := t.pc + 0xe0#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_cbz_z' _ _ _ rfl (by rw [hG.r22 b, hn]; rfl)) ?_
    exact hexit _ (hG.regs (fun b => hG.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b i _ => rfl))
      (fun b => by show (X b).pc + 0xe0#64 = _; rw [hpc b]; rfl) h8 h9
  have hne : len64 p.iov.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hn this
  refine stepA_q806x 0x1005558#64 0x4558 (.cbz .W64 false (.gpr 22#5) 0xe0#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz _ _ _ rfl (by rw [hG.r22 b]; exact hne)) ?_
  -- add x10, x23, #0x10
  refine stepA_q806x 0x100555c#64 0x455c (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 23#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 23#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x11, x22
  refine stepA_q806x 0x1005560#64 0x4560 (.logicalShift .W64 .ORR (.gpr 11#5) .xzr (.gpr 22#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 11#5 (t.regs.read 22#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- b 1005574
  refine stepA_q806x 0x1005564#64 0x4564 (.b 0x10#64) (fun _ t => { t with pc := t.pc + 0x10#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  obtain ⟨m, hm⟩ : ∃ m, p.iov.length = m + 1 := ⟨p.iov.length - 1, by omega⟩
  refine al_loop H hexit m 0 _ (by omega) ⟨hG.regs (fun b => hG.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i hi => ?_), fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 0x10#64 = _; rw [hpc b]; rfl)
  · have n10 := scr_ne (greg_lo hi) (d := 10#5) (by decide) (by decide)
    have n11 := scr_ne (greg_lo hi) (d := 11#5) (by decide) (by decide)
    simp only [rd_write_q806x, n10, n11, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h8 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h9 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.r23 b]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.r22 b, hm]; rfl

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvSum1
/-!
# q798 `EVP_AEAD_CTX_sealv`: the iovec length sum (0x100550c-0x100552c)

```
100550c cbz x2, 1005530           ; num_iovec == 0
1005510 add x8, x23, #0x10        ; &iovec[0].len
1005514 mov x9, #-1               ; SIZE_MAX
1005518 mov x10, x24              ; 24 num_iovec
100551c ldr x11, [x8], #0x18
1005520 subs x9, x9, x11
1005524 b.lo 10055b8              ; the lengths overflow: TOO_LARGE
1005528 subs x10, x10, #0x18
100552c b.ne 100551c
```
`s1_entry`: from `G` states at 0x100550c either to 0x10055b8 or to 0x1005530 with
`sizesValid` of the iovec lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem exec_subsr' (s : State) (d x y : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (x == 31#5) = false) (hm : (y == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS (.gpr d) (.gpr x) (.gpr y) .LSL 0) s
      = { s with
          regs := s.regs.write d (s.regs.read x - s.regs.read y),
          pstate := (AddWithCarry64 (s.regs.read x) (~~~(s.regs.read y)) true).snd,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn, hm,
    addWC_sub]

theorem exec_movn' (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVN (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (~~~(imm.zeroExtend 64)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem sum_take_succ' (l : List Nat) (d : Nat) (h : d < l.length) :
    (l.take (d + 1)).sum = (l.take d).sum + l[d] := by
  rw [← List.take_concat_get h, List.concat_eq_append, List.sum_append, List.sum_singleton]

theorem los {i : BitVec 5} (hi : i.toNat < 8 ∨ 19 ≤ i.toNat) :
    i ≠ 8#5 ∧ i ≠ 9#5 ∧ i ≠ 10#5 ∧ i ≠ 11#5 ∧ i ≠ 12#5 ∧ i ≠ 13#5 :=
  ⟨scr_ne hi (by decide) (by decide), scr_ne hi (by decide) (by decide),
    scr_ne hi (by decide) (by decide), scr_ne hi (by decide) (by decide),
    scr_ne hi (by decide) (by decide), scr_ne hi (by decide) (by decide)⟩

theorem ones_toNat : (~~~((0x0000#16).zeroExtend 64) : BitVec 64).toNat = 2 ^ 64 - 1 := by
  decide

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- `G` across own steps writing scratch registers `x1`-`x18` and the flags only. -/
theorem G.scr {X X' : Bool → State} (h : G p s B X) (hg : Good X')
    (hm : ∀ b, (X' b).mem = (X b).mem) (hsp : ∀ b, (X' b).sp = (X b).sp)
    (hos : ∀ b, (X' b).os = (X b).os) (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0)
    (hv : ∀ b, (X' b).vregs = (X b).vregs) (hf : ∀ b, (X' b).fpsr = (X b).fpsr)
    (he : ∀ b, (X' b).exclFails = (X b).exclFails)
    (hr : ∀ b (i : BitVec 5), i.toNat < 8 ∨ 19 ≤ i.toNat →
      (X' b).regs.read i = (X b).regs.read i) : G p s B X' :=
  h.regs hg hm hsp hos htp hv hf he (fun b i hi => hr b i (greg_lo hi))

theorem Hyp.iovLenLt (H : Hyp HInv EInv env p s B) {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).2.2 < 2 ^ 64 := by
  rw [← (H.iov false j hj).2.2, ← readLe_read64]; exact BitVec.isLt _

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

set_option maxHeartbeats 8000000 in
/-- One iteration of the first loop (0x100551c). -/
theorem s1_body (H : Hyp HInv EInv env p s B) {d m : Nat} (hdm : d + (m + 1) = p.iov.length)
    {X : Bool → State} (hX : L1 p s B X d m) (hpc : ∀ b, (X b).pc = 0x100551c#64)
    (herr : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x10055b8#64) → Reach k s Y Q)
    (hexit : m = 0 → ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x1005530#64) →
      ((p.iov.map fun v => v.2.2).take (d + 1)).sum ≤ 2 ^ 64 - 1 → Reach k s Y Q)
    (hnext : ∀ m', m = m' + 1 → ∀ Y, L1 p s B Y (d + 1) m' →
      (∀ b, (Y b).pc = 0x100551c#64) → Reach k s Y Q) :
    Reach k s X Q := by
  have hd : d < p.iov.length := by omega
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have i16 := fun b => G.iov H hX.g b hd (o := 16) (by omega)
  have hlen := H.iovLenLt hd
  have hdl : d < (p.iov.map fun v => v.2.2).length := by simp; omega
  have hS := sum_take_succ' (p.iov.map fun v => v.2.2) d hdl
  simp only [List.getElem_map] at hS
  -- ldr x11, [x8], #0x18
  refine step 0x100551c#64 0x451c (.ldr .W64 .X64 false (.gpr 11#5) (.PostIndex (.gpr 8#5) 0x18#64))
    [.memRead (p.iovAt + BitVec.ofNat 64 (24 * d + 16)) 8]
    (fun _ t => { t with
      regs := (t.regs.write 8#5 (p.iovAt + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (p.iov[d]'hd).2.2),
      pc := 0x100551c#64 + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by simp) hX.g.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrpost _ _ _ _ rfl rfl (by rw [hX.r8 b]; exact (i16 b).1), hX.r8 b, (i16 b).2,
      H.iovLen b hd, hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hX.g.good b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hX.r8 b]) (i16 b).1
  -- subs x9, x9, x11
  refine stepA_q806x 0x1005520#64 0x4520 (.addSubShift .W64 .SUBS (.gpr 9#5) (.gpr 9#5) (.gpr 11#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 9#5 - t.regs.read 11#5),
      pstate := (AddWithCarry64 (t.regs.read 9#5) (~~~(t.regs.read 11#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x100551c#64 + 4#64 : BitVec 64) = 0x1005520#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsr' _ _ _ _ rfl rfl rfl) ?_
  have hcc : ∀ b, ConditionHolds .CC (AddWithCarry64
      ((((X b).regs.write 8#5 (p.iovAt + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (p.iov[d]'hd).2.2)).read 9#5)
      (~~~((((X b).regs.write 8#5 (p.iovAt + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (p.iov[d]'hd).2.2)).read 11#5)) true).snd =
      decide (2 ^ 64 - 1 < ((p.iov.map fun v => v.2.2).take d).sum + (p.iov[d]'hd).2.2) := by
    intro b
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [cond_ccB, toNat_ofNat_lt hlen]
    have := hX.r9 b
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have sc : ∀ b (i : BitVec 5), i.toNat < 8 ∨ 19 ≤ i.toNat → ∀ (v w u z : BitVec 64),
      (((((X b).regs.write 8#5 v).write 11#5 w).write 9#5 u).write 10#5 z).read i =
        (X b).regs.read i ∧
      ((((X b).regs.write 8#5 v).write 11#5 w).write 9#5 u).read i = (X b).regs.read i := by
    intro b i hi v w u z
    obtain ⟨n8, n9, n10, n11, -, -⟩ := los hi
    simp only [rd_write_q806x, n8, n9, n10, n11, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  by_cases c : 2 ^ 64 - 1 < ((p.iov.map fun v => v.2.2).take d).sum + (p.iov[d]'hd).2.2
  · refine stepA_q806x 0x1005524#64 0x4524 (.bCond .CC 0x94#64)
      (fun _ t => { t with pc := t.pc + 0x94#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by show (0x100551c#64 + 4#64 + 4#64 : BitVec 64) = 0x1005524#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hcc b]; exact decide_eq_true c)) ?_
    exact herr _ (hX.g.scr (fun b => hX.g.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ 0).2)) (fun b => by
        show (0x100551c#64 + 4#64 + 4#64 + 0x94#64 : BitVec 64) = 0x10055b8#64; decide)
  refine stepA_q806x 0x1005524#64 0x4524 (.bCond .CC 0x94#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x100551c#64 + 4#64 + 4#64 : BitVec 64) = 0x1005524#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_f' _ _ _ (by rw [hcc b]; exact decide_eq_false c)) ?_
  -- subs x10, x10, #0x18
  refine stepA_q806x 0x1005528#64 0x4528 (.addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 10#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 10#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x100551c#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005528#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .NE (AddWithCarry64
      ((((((X b).regs.write 8#5 (p.iovAt + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (p.iov[d]'hd).2.2)).write 9#5
        ((((X b).regs.write 8#5 (p.iovAt + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (p.iov[d]'hd).2.2)).read 9#5 -
        (((X b).regs.write 8#5 (p.iovAt + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (p.iov[d]'hd).2.2)).read 11#5))).read 10#5)
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m ≠ 0) := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hX.r10 b]; exact ne_flag m (by omega)
  have v8 : p.iovAt + BitVec.ofNat 64 (24 * d + 16) + 0x18#64 =
      p.iovAt + BitVec.ofNat 64 (24 * (d + 1) + 16) := by
    rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, show 24 * d + 16 + 24 = 24 * (d + 1) + 16 by omega]
  have v9 : ∀ b, ((X b).regs.read 9#5 - BitVec.ofNat 64 (p.iov[d]'hd).2.2).toNat +
      ((p.iov.map fun v => v.2.2).take (d + 1)).sum = 2 ^ 64 - 1 := fun b => by
    have := hX.r9 b
    rw [sub_toNat (by rw [toNat_ofNat_lt hlen]; omega), toNat_ofNat_lt hlen, hS]
    omega
  by_cases hm : m = 0
  · subst hm
    refine stepA_q806x 0x100552c#64 0x452c (.bCond .NE 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by
        show (0x100551c#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x100552c#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; rfl)) ?_
    refine hexit rfl _ (hX.g.scr (fun b => hX.g.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ _).1)) (fun b => by
        show (0x100551c#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005530#64
        decide) ?_
    have := v9 false
    omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine stepA_q806x 0x100552c#64 0x452c (.bCond .NE 0xfffffffffffffff0#64)
    (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by
      show (0x100551c#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x100552c#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp)) ?_
  refine hnext m' rfl _ ⟨hX.g.scr (fun b => hX.g.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ _).1), fun b => ?_, fun b => ?_, fun b => ?_⟩ (fun b => by
        show (0x100551c#64 + 4#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64) =
          0x100551c#64
        decide)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v8
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v9 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hX.r10 b, show 24 * (m' + 1 + 1) = 24 * (m' + 1) + 24 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

/-- The first loop, by induction on the iovecs left. -/
theorem s1_loop (H : Hyp HInv EInv env p s B)
    (herr : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x10055b8#64) → Reach k s Y Q)
    (hdone : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x1005530#64) →
      sizesValid (p.iov.map fun v => v.2.2) = true → Reach k s Y Q) :
    ∀ m d (X : Bool → State), d + (m + 1) = p.iov.length → L1 p s B X d m →
      (∀ b, (X b).pc = 0x100551c#64) → Reach k s X Q := by
  intro m
  induction m with
  | zero =>
    intro d X hdm hX hpc
    refine s1_body H hdm hX hpc herr (fun _ Y hY hpc' hsum => hdone Y hY hpc' ?_)
      (fun m' h => absurd h (by omega))
    have e : d + 1 = (p.iov.map fun v => v.2.2).length := by simp; omega
    rw [e, List.take_length] at hsum
    exact decide_eq_true hsum
  | succ m ih =>
    intro d X hdm hX hpc
    exact s1_body H hdm hX hpc herr (fun h => absurd h (by omega))
      (fun m' h Y hY hpc' => by
        have e : m' = m := by omega
        subst e
        exact ih (d + 1) Y (by omega) hY hpc')

set_option maxHeartbeats 4000000 in
/-- 0x100550c: the iovec length sum. -/
theorem s1_entry (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : G p s B X)
    (hpc : ∀ b, (X b).pc = 0x100550c#64) (h2 : ∀ b, (X b).regs.read 2#5 = len64 p.iov.length)
    (herr : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x10055b8#64) → Reach k s Y Q)
    (hdone : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x1005530#64) →
      sizesValid (p.iov.map fun v => v.2.2) = true → Reach k s Y Q) :
    Reach k s X Q := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  by_cases hn : p.iov.length = 0
  · refine stepA_q806x 0x100550c#64 0x450c (.cbz .W64 false (.gpr 2#5) 0x24#64)
      (fun _ t => { t with pc := t.pc + 0x24#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_cbz_z' _ _ _ rfl (by rw [h2 b, hn]; rfl)) ?_
    refine hdone _ (hG.regs (fun b => hG.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b i _ => rfl))
      (fun b => by show (X b).pc + 0x24#64 = _; rw [hpc b]; rfl) ?_
    have e : p.iov = [] := List.eq_nil_of_length_eq_zero hn
    rw [e]; decide
  have hne : len64 p.iov.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hn this
  refine stepA_q806x 0x100550c#64 0x450c (.cbz .W64 false (.gpr 2#5) 0x24#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz _ _ _ rfl (by rw [h2 b]; exact hne)) ?_
  -- add x8, x23, #0x10
  refine stepA_q806x 0x1005510#64 0x4510 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 23#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 23#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x9, #-1
  refine stepA_q806x 0x1005514#64 0x4514 (.moveWide .W64 .MOVN (.gpr 9#5) 0x0000#16 0)
    (fun _ t => { t with regs := t.regs.write 9#5 (~~~((0x0000#16).zeroExtend 64)),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movn' _ _ _ rfl) ?_
  -- mov x10, x24
  refine stepA_q806x 0x1005518#64 0x4518 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 24#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 10#5 (t.regs.read 24#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  obtain ⟨m, hm⟩ : ∃ m, p.iov.length = m + 1 := ⟨p.iov.length - 1, by omega⟩
  refine s1_loop H herr hdone m 0 _ (by omega) ⟨hG.scr (fun b => hG.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i hi => ?_), fun b => ?_, fun b => ?_, fun b => ?_⟩
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
  · obtain ⟨n8, n9, n10, -, -, -⟩ := los hi
    simp only [rd_write_q806x, n8, n9, n10, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.r23 b]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [ones_toNat]; simp
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.r24 b, hm]

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvSum2
/-!
# q798 `EVP_AEAD_CTX_sealv`: the AD length sum (0x1005530-0x1005554)

```
1005530 ldp x8, x9, [x29, #0x40]  ; aadvec, num_aadvec (the stack arguments)
1005534 cbz x9, 1005558
1005538 lsl x10, x9, #4
100553c add x11, x8, #0x8         ; &aadvec[0].len
1005540 mov x12, #-1
1005544 ldr x13, [x11], #0x10
1005548 subs x12, x12, x13
100554c b.lo 10055b8              ; TOO_LARGE
1005550 subs x10, x10, #0x10
1005554 b.ne 1005544
```
`s2_entry`: from `G` states at 0x1005530 to 0x10055b8, or to 0x1005558 with `x8`, `x9` the AD
span and `sizesValid` of the AD lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem exec_lsl4 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 60 59) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 4), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem times16 (n : Nat) (h : 16 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n * 2 ^ 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 16 * n < 2 ^ 64 by omega)]
  omega

theorem ne_flag16 (m : Nat) (h1 : 16 * (m + 1) < 2 ^ 64) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 (16 * (m + 1)))
      (~~~((0x010#12).zeroExtend 64)) true).snd = decide (m ≠ 0) := by
  have key : BitVec.ofNat 64 (16 * (m + 1)) = BitVec.ofNat 64 16 ↔ m = 0 := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show 16 < 2 ^ 64 by decide)] at this
      omega
    · rintro rfl; rfl
  simp only [ConditionHolds, addWC_z]
  rw [show (0x010#12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl, decide_eq_decide.mpr key]
  by_cases hm : m = 0
  · rw [decide_eq_true hm, decide_eq_false (fun h => h hm)]; rfl
  · rw [decide_eq_false hm, decide_eq_true hm]; rfl

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.advLenLt (H : Hyp HInv EInv env p s B) {j : Nat} (hj : j < p.adv.length) :
    (p.adv[j]'hj).2 < 2 ^ 64 := by
  rw [← (H.adv false j hj).2, ← readLe_read64]; exact BitVec.isLt _

theorem Hyp.advLen (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.adv.length) :
    (s b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + 8)) = BitVec.ofNat 64 (p.adv[j]'hj).2 :=
  read64_of_readLe (H.adv b j hj).2

/-- The stack arguments: readable, off the frame. -/
theorem Hyp.stkArg (H : Hyp HInv EInv env p s B) (b : Bool) {a : BitVec 64}
    (ha : InRange (B + 80#64) 16 a) : IsReadable (s b).mem a ∧ ¬ InRange B 80 a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  have hB : (B + 80#64).toNat = B.toNat + 80 := toNat_add_of_q806x _ 80 (by have := H.h48; omega)
  refine ⟨(h a ?_).2, fun hF => ?_⟩
  · show InRange (s b).sp (8 * ((sealvShape p).args.length - 8)) a
    rw [H.sp b]
    simpa [sealvShape] using ha
  · unfold InRange at ha hF; rw [hB] at ha; omega

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

set_option maxHeartbeats 8000000 in
/-- One iteration of the second loop (0x1005544). -/
theorem s2_body (H : Hyp HInv EInv env p s B) {d m : Nat} (hdm : d + (m + 1) = p.adv.length)
    {X : Bool → State} (hX : L2 p s B X d m) (hpc : ∀ b, (X b).pc = 0x1005544#64)
    (herr : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x10055b8#64) → Reach k s Y Q)
    (hexit : m = 0 → ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x1005558#64) →
      (∀ b, (Y b).regs.read 8#5 = p.advAt) → (∀ b, (Y b).regs.read 9#5 = len64 p.adv.length) →
      ((p.adv.map Prod.snd).take (d + 1)).sum ≤ 2 ^ 64 - 1 → Reach k s Y Q)
    (hnext : ∀ m', m = m' + 1 → ∀ Y, L2 p s B Y (d + 1) m' →
      (∀ b, (Y b).pc = 0x1005544#64) → Reach k s Y Q) :
    Reach k s X Q := by
  have hd : d < p.adv.length := by omega
  have hl : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_adv)
  have i8 := fun b => G.adv H hX.g b hd (o := 8) (by omega)
  have hlen := H.advLenLt hd
  have hdl : d < (p.adv.map Prod.snd).length := by simp; omega
  have hS := sum_take_succ' (p.adv.map Prod.snd) d hdl
  simp only [List.getElem_map] at hS
  -- ldr x13, [x11], #0x10
  refine step 0x1005544#64 0x4544 (.ldr .W64 .X64 false (.gpr 13#5) (.PostIndex (.gpr 11#5) 0x10#64))
    [.memRead (p.advAt + BitVec.ofNat 64 (16 * d + 8)) 8]
    (fun _ t => { t with
      regs := (t.regs.write 11#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 13#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2),
      pc := 0x1005544#64 + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by simp) hX.g.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrpost _ _ _ _ rfl rfl (by rw [hX.r11 b]; exact (i8 b).1), hX.r11 b, (i8 b).2,
      H.advLen b hd, hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hX.g.good b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hX.r11 b]) (i8 b).1
  -- subs x12, x12, x13
  refine stepA_q806x 0x1005548#64 0x4548 (.addSubShift .W64 .SUBS (.gpr 12#5) (.gpr 12#5) (.gpr 13#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 12#5 (t.regs.read 12#5 - t.regs.read 13#5),
      pstate := (AddWithCarry64 (t.regs.read 12#5) (~~~(t.regs.read 13#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x1005544#64 + 4#64 : BitVec 64) = 0x1005548#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsr' _ _ _ _ rfl rfl rfl) ?_
  have hcc : ∀ b, ConditionHolds .CC (AddWithCarry64
      ((((X b).regs.write 11#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 13#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).read 12#5)
      (~~~((((X b).regs.write 11#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 13#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).read 13#5)) true).snd =
      decide (2 ^ 64 - 1 < ((p.adv.map Prod.snd).take d).sum + (p.adv[d]'hd).2) := by
    intro b
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [cond_ccB, toNat_ofNat_lt hlen]
    have := hX.r12 b
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have sc : ∀ b (i : BitVec 5), i.toNat < 8 ∨ 19 ≤ i.toNat → ∀ (v w u z : BitVec 64),
      (((((X b).regs.write 11#5 v).write 13#5 w).write 12#5 u).write 10#5 z).read i =
        (X b).regs.read i ∧
      ((((X b).regs.write 11#5 v).write 13#5 w).write 12#5 u).read i = (X b).regs.read i := by
    intro b i hi v w u z
    obtain ⟨-, -, n10, n11, n12, n13⟩ := los hi
    simp only [rd_write_q806x, n10, n11, n12, n13, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  by_cases c : 2 ^ 64 - 1 < ((p.adv.map Prod.snd).take d).sum + (p.adv[d]'hd).2
  · refine stepA_q806x 0x100554c#64 0x454c (.bCond .CC 0x6c#64)
      (fun _ t => { t with pc := t.pc + 0x6c#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by show (0x1005544#64 + 4#64 + 4#64 : BitVec 64) = 0x100554c#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hcc b]; exact decide_eq_true c)) ?_
    exact herr _ (hX.g.scr (fun b => hX.g.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ 0).2)) (fun b => by
        show (0x1005544#64 + 4#64 + 4#64 + 0x6c#64 : BitVec 64) = 0x10055b8#64; decide)
  refine stepA_q806x 0x100554c#64 0x454c (.bCond .CC 0x6c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x1005544#64 + 4#64 + 4#64 : BitVec 64) = 0x100554c#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_f' _ _ _ (by rw [hcc b]; exact decide_eq_false c)) ?_
  -- subs x10, x10, #0x10
  refine stepA_q806x 0x1005550#64 0x4550 (.addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 10#5 - (0x010#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 10#5) (~~~((0x010#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by show (0x1005544#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005550#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .NE (AddWithCarry64
      ((((((X b).regs.write 11#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 13#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).write 12#5
        ((((X b).regs.write 11#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 13#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).read 12#5 -
        (((X b).regs.write 11#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 13#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).read 13#5))).read 10#5)
      (~~~((0x010#12).zeroExtend 64)) true).snd = decide (m ≠ 0) := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hX.r10 b]; exact ne_flag16 m (by omega)
  have v11 : p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64 =
      p.advAt + BitVec.ofNat 64 (16 * (d + 1) + 8) := by
    rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 * d + 8 + 16 = 16 * (d + 1) + 8 by omega]
  have v12 : ∀ b, ((X b).regs.read 12#5 - BitVec.ofNat 64 (p.adv[d]'hd).2).toNat +
      ((p.adv.map Prod.snd).take (d + 1)).sum = 2 ^ 64 - 1 := fun b => by
    have := hX.r12 b
    rw [sub_toNat (by rw [toNat_ofNat_lt hlen]; omega), toNat_ofNat_lt hlen, hS]
    omega
  by_cases hm : m = 0
  · subst hm
    refine stepA_q806x 0x1005554#64 0x4554 (.bCond .NE 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
      (fun b => by
        show (0x1005544#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005554#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; rfl)) ?_
    refine hexit rfl _ (hX.g.scr (fun b => hX.g.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ _).1)) (fun b => by
        show (0x1005544#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005558#64
        decide) (fun b => ?_) (fun b => ?_) ?_
    · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r8 b
    · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r9 b
    · have := v12 false
      omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine stepA_q806x 0x1005554#64 0x4554 (.bCond .NE 0xfffffffffffffff0#64)
    (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.good b)
    (fun b => by
      show (0x1005544#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005554#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp)) ?_
  refine hnext m' rfl _ ⟨hX.g.scr (fun b => hX.g.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ _).1), fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_⟩ (fun b => by
        show (0x1005544#64 + 4#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64) =
          0x1005544#64
        decide)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r8 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r9 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v11
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v12 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hX.r10 b, show 16 * (m' + 1 + 1) = 16 * (m' + 1) + 16 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

/-- The second loop, by induction on the AD entries left. -/
theorem s2_loop (H : Hyp HInv EInv env p s B)
    (herr : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x10055b8#64) → Reach k s Y Q)
    (hdone : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x1005558#64) →
      (∀ b, (Y b).regs.read 8#5 = p.advAt) → (∀ b, (Y b).regs.read 9#5 = len64 p.adv.length) →
      sizesValid (p.adv.map Prod.snd) = true → Reach k s Y Q) :
    ∀ m d (X : Bool → State), d + (m + 1) = p.adv.length → L2 p s B X d m →
      (∀ b, (X b).pc = 0x1005544#64) → Reach k s X Q := by
  intro m
  induction m with
  | zero =>
    intro d X hdm hX hpc
    refine s2_body H hdm hX hpc herr (fun _ Y hY hpc' h8 h9 hsum => hdone Y hY hpc' h8 h9 ?_)
      (fun m' h => absurd h (by omega))
    have e : d + 1 = (p.adv.map Prod.snd).length := by simp; omega
    rw [e, List.take_length] at hsum
    exact decide_eq_true hsum
  | succ m ih =>
    intro d X hdm hX hpc
    exact s2_body H hdm hX hpc herr (fun h => absurd h (by omega))
      (fun m' h Y hY hpc' => by
        have e : m' = m := by omega
        subst e
        exact ih (d + 1) Y (by omega) hY hpc')

set_option maxHeartbeats 4000000 in
/-- 0x1005530: load the AD span, then its length sum. -/
theorem s2_entry (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : G p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005530#64)
    (herr : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x10055b8#64) → Reach k s Y Q)
    (hdone : ∀ Y, G p s B Y → (∀ b, (Y b).pc = 0x1005558#64) →
      (∀ b, (Y b).regs.read 8#5 = p.advAt) → (∀ b, (Y b).regs.read 9#5 = len64 p.adv.length) →
      sizesValid (p.adv.map Prod.snd) = true → Reach k s Y Q) :
    Reach k s X Q := by
  have hl : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_adv)
  have h48 := H.h48
  have hB : (B + 80#64).toNat = B.toNat + 80 := toNat_add_of_q806x _ 80 (by omega)
  have ea : ∀ b, (X b).regs.read 29#5 + 0x40#64 = B + 80#64 := fun b => by
    rw [hG.r29 b, BitVec.add_assoc]
    exact congrArg (B + ·) (by decide)
  have rd : ∀ b (o : Nat), o + 8 ≤ 16 → (X b).mem.canRead (B + 80#64 + BitVec.ofNat 64 o) 8 = true ∧
      (X b).mem.read64 (B + 80#64 + BitVec.ofNat 64 o) =
        (s b).mem.read64 (B + 80#64 + BitVec.ofNat 64 o) := by
    intro b o ho
    have hin : ∀ i, i < 8 → InRange (B + 80#64) 16 (B + 80#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold InRange
      rw [toNat_add_of_q806x (B + 80#64) (o + i) (by rw [hB]; omega), hB]; omega
    exact ⟨canRead_r (fun i hi => isReadable_congr ⟨(hG.mem b).perm _, (hG.mem b).vm _⟩
        (H.stkArg b (hin i hi)).1),
      read64_congr (P := InRange (B + 80#64) 16)
        (fun a ha => (hG.mem b).rd a (H.stkArg b ha).2) _ hin⟩
  have r0 := fun b => rd b 0 (by omega)
  have r8 := fun b => rd b 8 (by omega)
  rw [BitVec.add_zero] at r0
  -- ldp x8, x9, [x29, #0x40]
  refine stepLdpR 0x1005530#64 0x4530 8#5 9#5 (.Offset (.gpr 29#5) 0x40#64) (B + 80#64)
    (fun _ => p.advAt) (fun _ => len64 p.adv.length) (by rfl) rfl (by omega) (by omega) rfl rfl
    hG.good hpc (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), ea b]) (fun b => (r0 b).1) (fun b => (r8 b).1)
    (fun b => by rw [(r0 b).2]; exact (H.stackArgs b).1)
    (fun b => by rw [(r8 b).2]; exact (H.stackArgs b).2) ?_
  have sc0 : ∀ b (i : BitVec 5), i.toNat < 8 ∨ 19 ≤ i.toNat →
      (((X b).regs.write 8#5 p.advAt).write 9#5 (len64 p.adv.length)).read i =
        (X b).regs.read i := by
    intro b i hi
    obtain ⟨n8, n9, -, -, -, -⟩ := los hi
    simp only [rd_write_q806x, n8, n9, ↓reduceIte]
  by_cases hn : p.adv.length = 0
  · refine stepA_q806x 0x1005534#64 0x4534 (.cbz .W64 false (.gpr 9#5) 0x24#64)
      (fun _ t => { t with pc := t.pc + 0x24#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
      (fun b => by show (0x1005530#64 + 4#64 : BitVec 64) = 0x1005534#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_cbz_z' _ _ _ rfl (by
        simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rw [hn]; rfl)) ?_
    refine hdone _ (hG.scr (fun b => hG.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b i hi => sc0 b i hi))
      (fun b => by show (0x1005530#64 + 4#64 + 0x24#64 : BitVec 64) = 0x1005558#64; decide)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]) ?_
    have e : p.adv = [] := List.eq_nil_of_length_eq_zero hn
    rw [e]; decide
  have hne : len64 p.adv.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hn this
  refine stepA_q806x 0x1005534#64 0x4534 (.cbz .W64 false (.gpr 9#5) 0x24#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (0x1005530#64 + 4#64 : BitVec 64) = 0x1005534#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz _ _ _ rfl (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hne)) ?_
  -- lsl x10, x9, #4
  refine stepA_q806x 0x1005538#64 0x4538 (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 9#5) 60 59)
    (fun _ t => { t with regs := t.regs.write 10#5 (t.regs.read 9#5 <<< 4), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (0x1005530#64 + 4#64 + 4#64 : BitVec 64) = 0x1005538#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_lsl4 _ _ _ rfl rfl) ?_
  -- add x11, x8, #0x8
  refine stepA_q806x 0x100553c#64 0x453c (.addSubImm .W64 .ADD (.gpr 11#5) (.gpr 8#5) 0x008#12 false)
    (fun _ t => { t with
      regs := t.regs.write 11#5 (t.regs.read 8#5 + (0x008#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (0x1005530#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x100553c#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x12, #-1
  refine stepA_q806x 0x1005540#64 0x4540 (.moveWide .W64 .MOVN (.gpr 12#5) 0x0000#16 0)
    (fun _ t => { t with regs := t.regs.write 12#5 (~~~((0x0000#16).zeroExtend 64)),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by
      show (0x1005530#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005540#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movn' _ _ _ rfl) ?_
  obtain ⟨m, hm⟩ : ∃ m, p.adv.length = m + 1 := ⟨p.adv.length - 1, by omega⟩
  refine s2_loop H herr hdone m 0 _ (by omega) ⟨hG.scr (fun b => hG.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i hi => ?_), fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
    (fun b => by
      show (0x1005530#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005544#64; decide)
  · obtain ⟨n8, n9, n10, n11, n12, -⟩ := los hi
    simp only [rd_write_q806x, n8, n9, n10, n11, n12, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [ones_toNat]; simp
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [len64, times16 _ (by omega), hm]

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvPro
/-!
# q798 `EVP_AEAD_CTX_sealv`: the prologue (0x10054d8-0x1005508) and the whole run

```
10054d8 sub sp, sp, #0x50
10054dc add x8, x2, x2, lsl #1
10054e0 stp x24, x23, [sp, #0x20]
10054e4 mov x23, x1
10054e8 stp x22, x21, [sp, #0x30]
10054ec mov x22, x2
10054f0 mov x21, x3
10054f4 lsl x24, x8, #3           ; 24 num_iovec
10054f8 stp x20, x19, [sp, #0x40]
10054fc mov x20, x5
1005500 mov x19, x4
1005504 stp x29, x30, [sp, #0x10]
1005508 add x29, sp, #0x10
```
`prologue`: from the entry to `G` at 0x100550c. `sealv_run`: the whole function, composing
`s1_entry`, `s2_entry`, `al_entry` (with `meth_call`) and `err_path`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem keep_ne {i : BitVec 5} (hi : (25 ≤ i.toNat ∧ i.toNat ≤ 28) ∨ i = 30#5 ∨ i = 31#5)
    {d : BitVec 5} (hd : d.toNat < 25 ∨ d.toNat = 29) : i ≠ d := by
  rintro rfl
  rcases hi with ⟨h1, h2⟩ | h | h
  · omega
  · subst h; revert hd; decide
  · subst h; revert hd; decide

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- The prologue: from the entry to `G` at 0x100550c, `x2` still `num_iovec`. -/
theorem prologue (H : Hyp HInv EInv env p s B) (hpc : ∀ b, (s b).pc = 0x10054d8#64)
    (hcont : ∀ X, G p s B X → (∀ b, (X b).pc = 0x100550c#64) →
      (∀ b, (X b).regs.read 2#5 = len64 p.iov.length) → Reach k s X Q) :
    Reach k s s Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hg : Good s := fun b => ⟨code_of_loaded_q806x (H.il b), H.run b, H.dit b⟩
  have hA : ∀ x, InRange B 80 x → ¬ InImage x := H.frameImg
  have g1 : ∀ b (W : Memory), Wrote (InRange B 80) (s b).mem W → Code W :=
    fun b W w => code_wrote_q806x (hg b).1 w hA
  have al : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ H.al
  have w0 : ∀ b, Wrote (InRange B 80) (s b).mem (s b).mem := fun b => Wrote.refl_q806x _ _
  have ins := H.inF
  have rw' := H.rwF
  -- sub sp, sp, #0x50
  refine stepA_q806x 0x10054d8#64 0x44d8 (.addSubImm .W64 .SUB .sp .sp 0x050#12 false)
    (fun _ t => { t with sp := B, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hg hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by show B.toNat ≤ (s b).sp.toNat; rw [H.spn b]; omega)
  · rw [exec_subsp, H.sp b, show (0x050#12).zeroExtend 64 = 80#64 from rfl, BitVec.add_sub_cancel]
  -- add x8, x2, x2, lsl #1
  refine stepA_q806x 0x10054dc#64 0x44dc (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
    (fun _ t => { t with regs := t.regs.write 8#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hg
    (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
  -- stp x24, x23, [sp, #0x20]
  refine stepStp_q806x 0x10054e0#64 0x44e0 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x20#64)
    (B + BitVec.ofNat 64 32) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    (by rfl) rfl (by omega) (by omega) hg
    (fun b => by show (s b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 40 8 (by omega))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64_q806x ((s b).regs.read 24#5) (ins 32 8 (by omega))
    (rw' b 32 8 (by omega))).then64_q806x ((s b).regs.read 23#5) (ins 40 8 (by omega))
    (rw' b 40 8 (by omega))
  -- mov x23, x1
  refine stepA_q806x 0x10054e4#64 0x44e4 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10054e0#64 + 4#64 : BitVec 64) = 0x10054e4#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- stp x22, x21, [sp, #0x30]
  refine stepStp_q806x 0x10054e8#64 0x44e8 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x30#64)
    (B + BitVec.ofNat 64 48) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10054e0#64 + 4#64 + 4#64 : BitVec 64) = 0x10054e8#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => (w1 b).rwN_q806x (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN_q806x (rw' b 56 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64_q806x ((s b).regs.read 22#5) (ins 48 8 (by omega))
    (rw' b 48 8 (by omega))).then64_q806x ((s b).regs.read 21#5) (ins 56 8 (by omega))
    (rw' b 56 8 (by omega))
  -- mov x22, x2
  refine stepA_q806x 0x10054ec#64 0x44ec (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10054e8#64 + 4#64 : BitVec 64) = 0x10054ec#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x21, x3
  refine stepA_q806x 0x10054f0#64 0x44f0 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10054e8#64 + 4#64 + 4#64 : BitVec 64) = 0x10054f0#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- lsl x24, x8, #3
  refine stepA_q806x 0x10054f4#64 0x44f4 (.bitfield .W64 .UBFM (.gpr 24#5) (.gpr 8#5) 61 60)
    (fun _ t => { t with regs := t.regs.write 24#5 (t.regs.read 8#5 <<< 3), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10054e8#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x10054f4#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
  -- stp x20, x19, [sp, #0x40]
  refine stepStp_q806x 0x10054f8#64 0x44f8 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x40#64)
    (B + BitVec.ofNat 64 64) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by
      show (0x10054e8#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x10054f8#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => (w2 b).rwN_q806x (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN_q806x (rw' b 72 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64_q806x ((s b).regs.read 20#5) (ins 64 8 (by omega))
    (rw' b 64 8 (by omega))).then64_q806x ((s b).regs.read 19#5) (ins 72 8 (by omega))
    (rw' b 72 8 (by omega))
  -- mov x20, x5
  refine stepA_q806x 0x10054fc#64 0x44fc (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 5#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 (t.regs.read 5#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10054f8#64 + 4#64 : BitVec 64) = 0x10054fc#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x19, x4
  refine stepA_q806x 0x1005500#64 0x4500 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 4#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 4#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10054f8#64 + 4#64 + 4#64 : BitVec 64) = 0x1005500#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- stp x29, x30, [sp, #0x10]
  refine stepStp_q806x 0x1005504#64 0x4504 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x10#64)
    (B + BitVec.ofNat 64 16) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10054f8#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005504#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => (w3 b).rwN_q806x (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w3 b).rwN_q806x (rw' b 24 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64_q806x ((s b).regs.read 29#5) (ins 16 8 (by omega))
    (rw' b 16 8 (by omega))).then64_q806x ((s b).regs.read 30#5) (ins 24 8 (by omega))
    (rw' b 24 8 (by omega))
  -- add x29, sp, #0x10
  refine stepA_q806x 0x1005508#64 0x4508 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x010#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (B + 16#64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005504#64 + 4#64 : BitVec 64) = 0x1005508#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => by
      rw [exec_addfromsp_q806x _ _ _ rfl]; rfl) ?_
  refine hcont _ ⟨fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩, fun b => rfl, w4,
    fun b => ?_, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b i hi => ?_⟩
    (fun b => by show (0x1005504#64 + 4#64 + 4#64 : BitVec 64) = 0x100550c#64; decide)
    (fun b => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [r64w64, read64_write64_same]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.2.2.2.2.2
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [(H.args b).2.2.1, len64]; exact times24 _ (by omega)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp only [rd_write_q806x, keep_ne hi (d := 8#5) (by decide), keep_ne hi (d := 23#5) (by decide),
      keep_ne hi (d := 22#5) (by decide), keep_ne hi (d := 21#5) (by decide),
      keep_ne hi (d := 24#5) (by decide), keep_ne hi (d := 20#5) (by decide),
      keep_ne hi (d := 19#5) (by decide), keep_ne hi (d := 29#5) (by decide), ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.1

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.Sealv
/-!
# q798 `EVP_AEAD_CTX_sealv` (M16 `CtxOk.sealv`)

`ctx_sealv`: the statement of the stub `Q791.Ctx.ctx_sealv` (`Solutions/Q791/CtxBP.lean`),
verbatim. The run: `prologue` (`SealvPro`), the iovec and AD length sums (`SealvSum1`,
`SealvSum2`; overflow to `err_path`, `SealvErr`), the in-place check (`SealvAlias`), the method
call through `GlueSealOk` (`SealvMeth`, `SealvCall`), the failure cleanup (`SealvTail*`) and the
epilogue (`SealvEpi`); the plan is in `SealvAcc`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

/-- The whole function, from the entry. -/
theorem sealv_run {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (H : Hyp HInv EInv env p s B) (hpc : ∀ b, (s b).pc = 0x10054d8#64) :
    Reach k s s (FinQ HInv EInv env p s) :=
  prologue H hpc fun _ hG hpc' h2 =>
    s1_entry H hG hpc' h2 (fun _ hY hpcY => err_path hH hErr hM H hY hpcY)
      (fun _ hY hpcY hsz1 => s2_entry H hY hpcY (fun _ hZ hpcZ => err_path hH hErr hM H hZ hpcZ)
        (fun _ hZ hpcZ h8 h9 hsz2 => al_entry hH hErr hS hM H hZ hpcZ h8 h9 hsz1 hsz2))

/-- `CtxOk.sealv` for the shape `sealvShapeL` (the stack the function needs itself), for
callers that use part of `ctxStackNeed`. -/
theorem ctx_sealvL {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k)) :
    ∀ env, CtCallOut (kernelProgram k) ctxSealvAddr
    (fun p s => ApiPre HInv EInv env p (sealvShapeL p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      IovecsAt s.mem p.iovAt p.iov ∧ IvecsAt s.mem p.advAt p.adv ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (sealvShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (sealvShape p) [] w s₀ s ∧ CtxKept Q791.Ctx.CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      (retInt s ≠ 0#32 → readLe s.mem p.cell 8 ≤ p.tag.2))
:= by
  intro env
  refine Q789.ctCallOut_of_nruns k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ := pair_facts (Pre := fun s => EnvOk s ∧
    s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxSealvAddr ∧
    (ApiPre HInv EInv env p (sealvShapeL p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      IovecsAt s.mem p.iovAt p.iov ∧ IvecsAt s.mem p.advAt p.adv ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)) h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply nruns_of_reach
  have hstk : StackOk p.stackLo 24656 s₁ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ :=
      (hpre false).2.2.2.2.1
    exact h
  have hs1 := hstk.1
  have hs2 := hstk.2.1
  have hB : (s₁.sp - 80#64).toNat = s₁.sp.toNat - 80 := sub_toNat (by
    show 80 ≤ s₁.sp.toNat; omega)
  have hal : s₁.sp.toNat % 16 = 0 := (hpre false).2.2.1
  refine sealv_run (B := s₁.sp - 80#64) hH hErr hS hM ⟨fun b => (hpre b).2.2.2.2.1,
    (hpre false).2.2.2.2.2.1, (hpre false).2.2.2.2.2.2.1, fun b => (hpre b).2.2.2.2.2.2.2.1,
    fun b => (hpre b).2.2.2.2.2.2.2.2.1, fun b => (hpre b).2.2.2.2.2.2.2.2.2,
    fun b => (hpre b).1, fun b => (hpre b).2.1, hrun, hil, fun b => ?_, by rw [hB]; omega,
    by rw [hB]; omega, by rw [hB]; omega, fun b => (hpre b).2.2.2.1, hlow⟩ hpc
  rw [BitVec.sub_add_cancel]
  cases b
  · rfl
  · exact hlow.2.2.2.2.2.2.2.1.symm


end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealWBase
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

theorem WHyp.spn (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) :
    (s b).sp.toNat = B.toNat + F := by
  rw [H.sp b]; exact toNat_add_of_q806x _ F (by have := H.h48; omega)

theorem WHyp.x30 (H : WHyp HInv EInv env p sh ent F s B) : ¬ p.sec.regs 30 :=
  (apiPre_parts (H.A false)).2.2.2

theorem WHyp.stkOk (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) :
    StackOk p.stackLo sh.need (s b) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h

theorem WHyp.stkO (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + BitVec.ofNat 64 F) a) : env.others a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := H.A b
  exact h a (by rw [H.sp b]; exact ha)

theorem WHyp.stkRw (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + BitVec.ofNat 64 F) a) : IsRw (s b).mem a ∧ ¬ InImage a :=
  (H.stkOk b).2.2 a (by rw [H.sp b]; exact ha)

theorem WHyp.topN (H : WHyp HInv EInv env p sh ent F s B) :
    (B + BitVec.ofNat 64 F).toNat = B.toNat + F :=
  toNat_add_of_q806x _ F (by have := H.h48; omega)

/-- A byte of the frame. -/
theorem WHyp.frame (H : WHyp HInv EInv env p sh ent F s B) {a : BitVec 64} (ha : InRange B F a) :
    stackBelow p.stackLo (B + BitVec.ofNat 64 F) a := by
  have := H.lo; have := H.hF
  unfold InRange at ha; unfold stackBelow
  rw [H.topN]; omega

theorem WHyp.frameB (H : WHyp HInv EInv env p sh ent F s B) (o : Nat) (ho : o < F) :
    InRange B F (B + BitVec.ofNat 64 o) := by
  have := H.h48
  unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega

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

theorem WHyp.lt48 (H : WHyp HInv EInv env p sh ent F s B) {x : Buf} (hx : x ∈ sh.all) :
    x.1.toNat + x.2 ≤ 2 ^ 48 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h x hx

theorem WHyp.bufs (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) {x : Buf}
    (hx : x ∈ sh.all) {a : BitVec 64} (ha : InBuf x a) :
    CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo (s b).sp a ∧
      ¬ StackArgBytes (s b) (sh.args.length - 8) a ∧ ¬ CtxObj p.q a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem WHyp.rwOut (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) {x : Buf}
    (hx : x ∈ sh.outs ++ sh.cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (s b).mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem WHyp.dis (H : WHyp HInv EInv env p sh ent F s B) {o x : Buf}
    (ho : o ∈ sh.outs ++ sh.ins)
    (hx : x ∈ sh.cells.map cellBuf ++ sh.arrays) : BufDisjoint o x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h o ho x hx

theorem WHyp.secCA (H : WHyp HInv EInv env p sh ent F s B) {x : Buf}
    (hx : x ∈ sh.cells.map cellBuf ++ sh.arrays) {a : BitVec 64}
    (ha : InBuf x a) : ¬ p.sec.mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h x hx a ha

theorem mem_allW_outs {x : Buf} (hx : x ∈ sh.outs) : x ∈ sh.all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hx))

theorem mem_allW_ins {x : Buf} (hx : x ∈ sh.ins) : x ∈ sh.all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))

theorem WHyp.cellAll (H : WHyp HInv EInv env p sh ent F s B) : cellBuf p.cell ∈ sh.all := by
  unfold Shape.all; rw [H.cells]; simp

theorem WHyp.cellMem (H : WHyp HInv EInv env p sh ent F s B) :
    cellBuf p.cell ∈ sh.outs ++ sh.cells.map cellBuf := by
  rw [H.cells]; simp

theorem WHyp.cellInSet (H : WHyp HInv EInv env p sh ent F s B) :
    InSet (InBuf (cellBuf p.cell)) p.cell 8 := by
  have hcb : p.cell.toNat + 8 ≤ 2 ^ 48 := H.lt48 H.cellAll
  intro i hi
  unfold InBuf cellBuf InRange
  dsimp only
  rw [toNat_add_of_q806x _ _ (by omega)]; omega

/-- Caller memory: off the image, off the queue's blocks. -/
theorem WHyp.callerMem (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {a : BitVec 64} (h : CallerMem env p.L p.O a) :
    ¬ InImage a ∧ ¬ InLive p.O a ∧ (env.others a ∨ InLive p.L a) := by
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  have hOL := (H.A false).2.2.1
  rcases h with ⟨⟨e, he, hin⟩, hnO⟩ | ho
  · exact ⟨((hlive e he).2 a hin).2.2, hnO, Or.inr ⟨e, he, hin⟩⟩
  · refine ⟨env.others_offImage a ho, ?_, Or.inl ho⟩
    rintro ⟨e, he, hin⟩
    exact ((hlive e (hOL e he)).2 a hin).2.1 ho

/-- The object is not on the stack below the entry `sp`. -/
theorem WHyp.objNS (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {a : BitVec 64} (ha : CtxObj p.q a) : ¬ stackBelow p.stackLo (B + BitVec.ofNat 64 F) a := by
  intro hF
  obtain ⟨-, e, he, _, hine⟩ := H.obj
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  exact ((hlive e he).2 a (hine a ha)).2.1 (H.stkO false a hF)

theorem WHyp.objNF (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {a : BitVec 64} (ha : CtxObj p.q a) : ¬ InRange B F a :=
  fun hF => H.objNS hH ha (H.frame hF)

/-- A buffer of the shape is off the frame. -/
theorem WHyp.bufNF (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) {x : Buf}
    (hx : x ∈ sh.all) {a : BitVec 64} (ha : InBuf x a) : ¬ InRange B F a :=
  fun hF => (H.bufs b hx ha).2.1 (by rw [H.sp b]; exact H.frame hF)

end

/-! ## Before any call -/

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}

/-- `WG` across own steps. -/
theorem WG.step {X X' : Bool → State} (h : WG s B F X) (hg : Good X')
    (hm : ∀ b, Wrote (InRange B F) (X b).mem (X' b).mem) (hsp : ∀ b, (X' b).sp = (X b).sp)
    (hos : ∀ b, (X' b).os = (X b).os) (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0)
    (hv : ∀ b, (X' b).vregs = (X b).vregs) (hf : ∀ b, (X' b).fpsr = (X b).fpsr)
    (he : ∀ b, (X' b).exclFails = (X b).exclFails)
    (h31 : ∀ b, (X' b).regs.read 31#5 = (X b).regs.read 31#5) : WG s B F X' :=
  ⟨hg, fun b => (hsp b).trans (h.sp b), fun b => (h.mem b).trans (hm b),
    fun b => (hos b).trans (h.os b), fun b => (htp b).trans (h.tp b),
    fun b => (hv b).trans (h.vregs b), fun b => (hf b).trans (h.fpsr b),
    fun b => (he b).trans (h.excl b), fun b => (h31 b).trans (h.r31 b)⟩

/-- `LowEq` from `WG` states (registers and `pc` given). -/
theorem WG.low (H : WHyp HInv EInv env p sh ent F s B) {X : Bool → State} (hG : WG s B F X)
    {S : Secrets}
    (hr : ∀ i, ¬ S.regs i → (X false).regs.read i = (X true).regs.read i)
    (hvl : ∀ i, p.sec.vlo i → S.vlo i) (hvh : ∀ i, p.sec.vhi i → S.vhi i) (hfl : S.flags)
    (hsm : ∀ a, ¬ InRange B F a → p.sec.mem a → S.mem a)
    (hmF : ∀ a, ¬ S.mem a → InRange B F a → (X false).mem.read8 a = (X true).mem.read8 a)
    (hpc : (X false).pc = (X true).pc) : LowEq S (X false) (X true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  refine ⟨hr, fun i hi => ?_, fun i hi => ?_, fun h => absurd hfl h, fun a => ?_, fun a => ?_,
    fun a ha => ?_, by rw [hG.sp, hG.sp], hpc,
    by rw [hG.tp, hG.tp]; exact ltp, by rw [hG.fpsr, hG.fpsr]; exact lfpsr,
    by rw [(hG.good false).2.2, (hG.good true).2.2], by rw [hG.excl, hG.excl]; exact lexcl,
    by rw [(hG.good false).2.1, (hG.good true).2.1], by rw [hG.os, hG.os]; exact los⟩
  · rw [hG.vregs, hG.vregs]; exact lvlo i (fun h => hi (hvl i h))
  · rw [hG.vregs, hG.vregs]; exact lvhi i (fun h => hi (hvh i h))
  · rw [(hG.mem false).perm, (hG.mem true).perm]; exact lperm a
  · rw [(hG.mem false).vm, (hG.mem true).vm]; exact lvm a
  · by_cases hF : InRange B F a
    · exact hmF a ha hF
    · rw [(hG.mem false).rd a hF, (hG.mem true).rd a hF]
      exact lmem a (fun h => ha (hsm a hF h))

/-- Own steps from the entry to a `WG` state are quiet. -/
theorem WG.quiet (H : WHyp HInv EInv env p sh ent F s B) {X : Bool → State} (hG : WG s B F X)
    (b : Bool) : Quiet (GW p sh (s b)) (s b) (X b) :=
  ⟨fun a ha => ⟨(hG.mem b).perm a, (hG.mem b).vm a, (hG.mem b).rd a (fun hF =>
      ha (Or.inl (by rw [H.sp b]; exact H.frame hF)))⟩,
    fun a _ => ⟨(hG.mem b).perm a, (hG.mem b).vm a⟩, hG.os b, hG.tp b⟩

theorem WG.il (H : WHyp HInv EInv env p sh ent F s B) {X : Bool → State} (hG : WG s B F X)
    (b : Bool) : ImageLoaded (X b) :=
  imageLoaded_wrote (H.il b) (hG.mem b) (fun x hx => H.frameImg x hx)

theorem WG.envOk (H : WHyp HInv EInv env p sh ent F s B) {X : Bool → State} (hG : WG s B F X)
    (b : Bool) : EnvOk (X b) :=
  Wrote.envOk (hG.mem b) (fun x hx => H.frameImg x hx) (hG.tp b) (H.env b)

/-- Frame bytes are outside an inner call's footprint at `sp = B`. -/
theorem notFp_frameW (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B) {U : State}
    (hU : U.sp = B) {extra : BitVec 64 → Prop}
    (hx : ∀ a, extra a → ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a)
    {a : BitVec 64} (ha : InRange B F a) : ¬ HeapCallFp env p.L p.stackLo U extra a := by
  have hoth := H.stkO false a (H.frame ha)
  have himg := H.frameImg a ha
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  have hOL := (H.A false).2.2.1
  rintro (⟨-, h, -⟩ | h | h | h | h)
  · exact h hoth
  · exact himg (Q789.heapStatic_image h)
  · unfold stackBelow at h; rw [hU] at h; unfold InRange at ha; omega
  · exact himg (Q789.errno_image h)
  · rcases hx a h with h | ⟨e, he, hin⟩ | h | ⟨x, hx, hin⟩
    · exact himg (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
    · exact H.objNF hH h ha
    · have hall : x ∈ sh.all := by
        rcases List.mem_append.1 hx with h' | h'
        · exact mem_allW_outs h'
        · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h')
      exact H.bufNF false hall hin ha

end

/-! ## After an inner call -/

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State} {w : Live × List (BitVec 32)}

/-- A quiet segment, then a call of a callee meeting `ApiPost` for `p'` (the same public
parameter except its secrets, buffers and arrays) whose outputs and cells lie in the caller's. -/
theorem acc_methW (hH : HeapOk prog HInv)
    (hpre : ApiPre HInv EInv env p sh s₀)
    {p' : ApiArgs} {sh' : Shape} (hL : p'.L = p.L) (hR : p'.R = p.R) (hb : p'.b = p.b)
    (hn : p'.n = p.n) (ht : p'.t = p.t) (hO : p'.O = p.O) (hq : p'.q = p.q)
    (hlo : p'.stackLo = p.stackLo)
    (hsh : ∀ a, (∃ x ∈ sh'.outs ++ sh'.cells.map cellBuf, InBuf x a) →
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a)
    {s₁ s₂ : State} (hq1 : Quiet (GW p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hpost : ApiPost HInv EInv env p' sh' [] w s₁ s₂) (henv : EnvKept s₁ s₂)
    (hok : ObjKept p'.q s₁ s₂) (hobj : ObjOk p) :
    Acc HInv EInv env p sh w s₀ s₂ := by
  have hq1' := hq1
  obtain ⟨hmf1, hpk1, hos1, htp1⟩ := hq1'
  obtain ⟨hhp, hON, hfresh, hHI2, hEI2⟩ := hpost
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  rw [hL, hlo, hO, hq] at hmfP
  rw [hL] at hpkP hfresh
  rw [hO] at hON hEI2
  rw [hL, hR, hb, hn, ht] at hHI2
  have hfp : ∀ a, HeapCallFp env p.L p.stackLo s₁ (fun a => ErrStatic a ∨ InLive p.O a ∨
      CtxObj p.q a ∨ ∃ x ∈ sh'.outs ++ sh'.cells.map cellBuf, InBuf x a) a →
      HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
        ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
    intro a h
    rcases h with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsh a h)))))))
  refine ⟨⟨?_, ?_, by rw [hbsP, hos1], by rw [hfsP, hos1], by rw [htrP, hos1],
    by rw [hsaP, hos1], by rw [hssP, hos1], by rw [hsmP, hos1], by rw [hspP, hos1]⟩,
    hON, hfresh, hHI2, hEI2, ?_, envKept_trans (envKept_quiet hH hpre hq1) henv⟩
  · intro a ha
    have hg : ¬ GW p sh s₀ a := fun hg => ha (heapCallFp_of_gw hg)
    have h1 := hmf1 a hg
    have h2 := hmfP a (fun h => ha (hfp a h))
    exact ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], by rw [h2.2.2, h1.2.2]⟩
  · intro a ha
    have h2 := hpkP a ha
    exact ⟨by rw [h2.1, (hpk1 a trivial).1], by rw [h2.2, (hpk1 a trivial).2]⟩
  · rw [hq] at hok
    exact objKept_trans (objKept_quiet hH hpre hobj hq1) hok

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWStep
/-!
# q798 seal wrappers: `WHc` across own steps, a store to the cell, and `memset` calls

`WHc.step`: own steps writing scratch registers. `WHc.st`: a store of a public value to the
result cell. `reach_setW`: a `memset(dst, 0, n)` of an output buffer (`MemOk.memset`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
  {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64} {w : Live × List (BitVec 32)}

theorem wcs_pub {top : BitVec 64} {i : BitVec 5} (h : ¬ (WCS p sh top).regs i) :
    i = 30#5 ∨ i = 31#5 := by
  have : ¬ i.toNat ≤ 29 := fun h' => h (Or.inr h')
  have := i.isLt
  rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
  · left; bv_omega
  · right; bv_omega

theorem WHc.envOk (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) : EnvOk (T b) :=
  envOk_kept (H.env b) (hT.acc b).2.2.2.2.2.2

theorem WHc.x30 (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) :
    (T false).regs.read 30#5 = (T true).regs.read 30#5 :=
  hT.low.1 30#5 (fun h => h.elim H.x30 (by decide))

theorem WHc.permC (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {T : Bool → State} (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) {a : BitVec 64}
    (h : CallerMem env p.L p.O a) :
    (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
  (hT.acc b).1.2.1 a (by
    rcases (H.callerMem hH h).2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, id⟩)

theorem WHc.rwOut (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {T : Bool → State} (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) {x : Buf}
    (hx : x ∈ sh.outs ++ sh.cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (T b).mem a := by
  have hall : x ∈ sh.all := by
    rcases List.mem_append.1 hx with h | h
    · exact mem_allW_outs h
    · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h)
  have hk := hT.permC hH H b (H.bufs b hall ha).1
  exact isRw_of_kept hk.1 hk.2 (H.rwOut b hx ha)

/-- The frame stays read-write after inner calls. -/
theorem WHc.rwF (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) (o n : Nat) (h : o + n ≤ F) :
    RwN (T b).mem (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf := H.frame (H.frameB (o + i) (by omega))
  have hk := (hT.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
  exact isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1

/-- The cell is public after inner calls. -/
theorem WHc.cellPub (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) {a : BitVec 64} (ha : InBuf (cellBuf p.cell) a) :
    (T false).mem.read8 a = (T true).mem.read8 a := by
  refine hT.low.2.2.2.2.2.2.1 a ?_
  have hall := H.cellAll
  rintro (h | h | h | h | h)
  · exact H.secCA (by rw [H.cells]; simp) ha h
  · obtain ⟨x, hx, hin⟩ := h
    exact H.dis (List.mem_append_left _ hx) (by rw [H.cells]; simp) a hin ha
  · exact (H.bufs false hall ha).2.1 (by rw [H.sp false]; exact h)
  · exact (H.bufs false hall ha).2.2.2 h
  · exact h

theorem WHc.cell64 (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) :
    (T false).mem.read64 p.cell = (T true).mem.read64 p.cell := by
  exact (read64_congr (P := InBuf (cellBuf p.cell))
    (fun a ha => hT.cellPub H ha) p.cell H.cellInSet)

/-- `WHc` across own steps that write registers other than `x19`–`x29` and `x31`. -/
theorem WHc.step (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) {T T' : Bool → State}
    (h : WHc HInv EInv env p sh s B F M R w T)
    (hg : Good T') (hm : ∀ b, (T' b).mem = (T b).mem) (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T' b).regs.read i = (T b).regs.read i)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : WHc HInv EInv env p sh s B F M R w T' := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨hg, fun b => imageLoaded_of_mem (h.il b) (hm b), fun b => (hsp b).trans (h.sp b),
    fun b => acc_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a _ => by rw [hm b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hm b]; exact ⟨rfl, rfl⟩,
        hos b, htp b⟩,
    fun b a ha => by rw [hm b]; exact h.fr b a ha,
    ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi, fun a => by rw [hm, hm]; exact lperm a,
      fun a => by rw [hm, hm]; exact lvm a, fun a ha => by rw [hm, hm]; exact lmem a ha,
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [(hg false).2.2, (hg true).2.2], by rw [he, he]; exact lexcl,
      by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2,
    fun b i h1 h2 => (hr b i h1 h2).trans (h.keep b i h1 h2)⟩
  rcases wcs_pub hi with rfl | rfl
  · exact h30
  · rw [h31, h31]; exact lreg _ hi

/-- `WHc` across a store of `v` (the same in both runs) to the cell. -/
theorem WHc.st (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) {T T' : Bool → State}
    (h : WHc HInv EInv env p sh s B F M R w T) {v : Bool → BitVec 64} (hvv : v false = v true)
    (hm : ∀ b, (T' b).mem = (T b).mem.write64 p.cell (v b)) (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (hst : ∀ b, (T' b).status = (T b).status) (hdit : ∀ b, (T' b).dit = (T b).dit)
    (hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T' b).regs.read i = (T b).regs.read i)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : WHc HInv EInv env p sh s B F M R w T' := by
  have hcI := H.cellInSet
  have hcm := H.cellMem
  have hrw : ∀ b, RwN (T b).mem p.cell 8 := fun b i hi =>
    h.rwOut hH H b hcm (hcI i hi)
  have wr : ∀ b, Wrote (InBuf (cellBuf p.cell)) (T b).mem (T' b).mem := fun b => by
    rw [hm b]; exact Wrote.w64 _ hcI (hrw b)
  have notImg : ∀ x, InBuf (cellBuf p.cell) x → ¬ InImage x := fun x hx =>
    (H.callerMem hH (H.bufs false H.cellAll hx).1).1
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨fun b => ⟨code_wrote_q806x (h.good b).1 (wr b) notImg, by rw [hst]; exact (h.good b).2.1,
      by rw [hdit]; exact (h.good b).2.2⟩,
    fun b => imageLoaded_wrote (h.il b) (wr b) notImg, fun b => (hsp b).trans (h.sp b),
    fun b => acc_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a ha => ⟨(wr b).perm a, (wr b).vm a, (wr b).rd a (fun hc =>
        ha (Or.inr ⟨_, hcm, hc⟩))⟩, fun a _ => ⟨(wr b).perm a, (wr b).vm a⟩, hos b, htp b⟩,
    fun b a ha => ((wr b).rd a (fun hc => H.bufNF b H.cellAll hc ha)).trans (h.fr b a ha),
    ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi,
      fun a => by rw [(wr false).perm, (wr true).perm]; exact lperm a,
      fun a => by rw [(wr false).vm, (wr true).vm]; exact lvm a,
      fun a ha => by
        rw [hm, hm, hvv]; exact read8_write64_cong _ _ _ _ _ (fun _ => lmem a ha),
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [hdit, hdit]; exact ldit, by rw [he, he]; exact lexcl,
      by rw [hst, hst]; exact lst, by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2,
    fun b i h1 h2 => (hr b i h1 h2).trans (h.keep b i h1 h2)⟩
  rcases wcs_pub hi with rfl | rfl
  · exact h30
  · rw [h31, h31]; exact lreg _ hi

end

set_option maxHeartbeats 2000000 in
/-- A `memset(dst, 0, n)` of an output buffer from `WHc` states. -/
theorem reach_setW {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
    {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64}
    {w : Live × List (BitVec 32)} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : WHyp HInv EInv env p sh ent F s B) {U : Bool → State}
    (hU : WHc HInv EInv env p sh s B F M R w U) (hpc : ∀ b, (U b).pc = memsetAddr)
    {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites memsetAddr)
    (hne : memsetAddr ≠ ret) {dst : BitVec 64} {n : Nat} (hdst : (dst, n) ∈ sh.outs)
    (hx0 : ∀ b, (U b).regs.read 0#5 = dst) (hx1 : ∀ b, (U b).regs.read 1#5 = 0#64)
    (hx2 : ∀ b, (U b).regs.read 2#5 = len64 n)
    (hcont : ∀ T : Bool → State, WHc HInv EInv env p sh s B F M R w T →
      (∀ b, (T b).pc = ret) → Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hF := H.hF
  have hF0 := H.hF0
  have hall := mem_allW_outs hdst
  have hlt : dst.toNat + n ≤ 2 ^ 48 := H.lt48 hall
  have htop := H.topN
  have hsb : ∀ a, stackBelow p.stackLo B a → stackBelow p.stackLo (B + BitVec.ofNat 64 F) a := by
    intro a ha; unfold stackBelow at ha ⊢; rw [htop]; omega
  have hsbs : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (s b).sp a := by
    intro b a ha; rw [H.sp b]; exact hsb a ha
  have hframeNS : ∀ a, InRange B F a → ¬ stackBelow p.stackLo B a := by
    intro a ha h; unfold InRange at ha; unfold stackBelow at h; omega
  refine reach_call hM.memset (setArgsW p sh (B + BitVec.ofNat 64 F) dst n) hpc
    (fun b => (hU.good b).2.1) hU.il
    (fun b => ?_) (fun b => ?_) ?_ (fun b => ?_) (fun b w s' h => h.1.1.1)
    (fun T w' hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc b, hx30 b] at h; exact hne h
    · rw [(hU.good b).2.1] at h; cases h
    · rw [(hU.good b).2.1] at h; cases h
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, ?_, ?_⟩
    · refine ⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [setShape])⟩, by simp [setShape],
        by simp [setShape], by simp [setShape], fun i hi h => ?_, fun h => ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · have : i = 0 := by simp [setShape, setArgsW] at hi; omega
        subst this
        exact hx0 b
      · have : i.toNat < 3 := by simpa [setShape] using hi
        exact absurd h.1 (by omega)
      · rcases h.2 with h | h
        · exact absurd h (by decide)
        · exact H.x30 h
      · intro x hx
        simp [setShape, setArgsW] at hx
        subst hx
        exact ⟨by show n < 2 ^ 64; have := hlt; omega, by show dst.toNat + n ≤ 2 ^ 64; omega⟩
      · intro x hx; simp [setShape] at hx
      · intro x hx a ha
        simp [setShape, setArgsW] at hx; subst hx
        exact hU.rwOut hH H b (List.mem_append_left _ hdst) ha
      · intro x hx a ha hs
        simp [setShape, setArgsW] at hx
        subst hx
        rw [hU.sp b] at hs
        exact (H.bufs b hall ha).2.1 (hsbs b a hs)
      · intro x hx a ha hf
        simp [setShape, setArgsW] at hx; subst hx
        exact (H.callerMem hH (H.bufs b hall ha).1).1 (frozen_image hf)
      · refine ⟨by show p.stackLo.toNat + 256 ≤ (U b).sp.toNat; rw [hU.sp b]; omega,
          by rw [hU.sp b]; omega, fun a ha => ?_⟩
        rw [hU.sp b] at ha
        have hf := hsb a ha
        have hk := (hU.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
        exact ⟨isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1, (H.stkRw b _ hf).2⟩
    · refine ⟨?_, hx2 b⟩
      show ((U b).regs.read 1#5).setWidth 8 = 0#8
      rw [hx1 b]; rfl
  · obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hU.low
    refine ⟨fun i hi => ?_, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl,
      lst, los⟩
    by_cases h3 : 3 ≤ i.toNat
    · exact lreg i (fun h => hi ⟨h3, h.symm⟩)
    · have := i.isLt
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2) with e | e | e
      · have : i = 0#5 := by bv_omega
        subst this; rw [hx0, hx0]
      · have : i = 1#5 := by bv_omega
        subst this; rw [hx1, hx1]
      · have : i = 2#5 := by bv_omega
        subst this; rw [hx2, hx2]
  · rw [hU.sp b, H.spn b]; omega
  · have pp := fun b => (hpT b).2.2.1
    have hfr : ∀ b a, InRange B F a → (T b).mem.read8 a = (U b).mem.read8 a := by
      intro b a ha
      refine ((pp b).2.1 a ?_).2.2
      rintro (⟨x, hx, hin⟩ | hs)
      · simp [setShape, setArgsW] at hx; subst hx
        exact H.bufNF b hall hin ha
      · rw [hU.sp b] at hs; exact hframeNS a ha hs
    have hc : WHc HInv EInv env p sh s B F M R w T := by
      refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (pp b).1.1, (hpT b).2.1.trans (hU.good b).2.2⟩,
        hilT, fun b => (pp b).1.2.2.1.trans (hU.sp b), fun b => ?_,
        fun b a ha => (hfr b a ha).trans (hU.fr b a ha), lowEq_mono ?_ hlT,
        fun b i h1 h2 => ((pp b).1.2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2),
        fun b i h1 h2 => ((pp b).1.2.2.2.1 i h1 h2).trans (hU.keep b i h1 h2)⟩
      · refine acc_quiet hH hErr (H.A b) H.obj (hU.acc b) (quiet_of_plainPost (pp b) ?_)
        rintro a (⟨x, hx, hin⟩ | hs)
        · simp [setShape, setArgsW] at hx; subst hx
          exact Or.inr ⟨_, List.mem_append_left _ hdst, hin⟩
        · rw [hU.sp b] at hs
          exact Or.inl (hsbs b a hs)
      · refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
          · exact h2.symm
          · exact Or.inr (by omega)
        · rcases h with (h | h) | h
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inr h
        · rcases h with ⟨h, -⟩ | h
          · exact h
          · rw [hU.sp false] at h
            exact Or.inr (Or.inr (Or.inl (hsb a h)))
    exact hcont T hc (fun b => (pp b).1.2.1.trans (hx30 b))

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWPut
/-!
# q798 seal wrappers: the `ERR_put_error` call from `WG` states

`reach_putW`: at `ERR_put_error` (`x0 = 30`, `x2 = reason`, `x0`-`x4` public, `x30 = ret`), from
a `WG` state, the call meets `ErrOk.put` and the runs continue from `WHc` states at `ret` (frame
snapshot and callee-saved registers those at the call).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

set_option maxHeartbeats 4000000 in
theorem reach_putW {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) {U : Bool → State} (hG : WG s B F U)
    (hpc : ∀ b, (U b).pc = errPutAddr) {ret : BitVec 64}
    (h30 : ∀ b, (U b).regs.read 30#5 = ret) (hret : ret ∈ returnSites errPutAddr)
    (hne : errPutAddr ≠ ret) {reason : Nat} (hrs : reason < 2 ^ 32)
    (hx0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = BitVec.ofNat 32 30)
    (hx2 : ∀ b, ((U b).regs.read 2#5).setWidth 32 = BitVec.ofNat 32 reason)
    (hpub : ∀ i : BitVec 5, i.toNat < 5 → (U false).regs.read i = (U true).regs.read i)
    (hhi : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 30#5 → 29 < i.toNat →
      (U b).regs.read i = (s b).regs.read i)
    (hcont : ∀ (T : Bool → State) (w : Live × List (BitVec 32)),
      WHc HInv EInv env p sh s B F (fun b => (U b).mem) (fun b i => (U b).regs.read i) w T →
      (∀ b, (T b).pc = ret) → Reach k s T Q) :
    Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hF := H.hF
  have hF0 := H.hF0
  have htop := H.topN
  have uS := hG.sp
  have hgU := hG.good
  have hq1 := fun b => WG.quiet H hG b
  have hspU : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [uS b, H.spn b]; omega
  have h30s := H.x30
  have h30' : ¬ (secG p (B + BitVec.ofNat 64 F)).regs 30 := by
    rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact h30s h
  have hpub' : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secG p (B + BitVec.ofNat 64 F)).regs i := by
    rintro i hi ⟨h, -⟩; omega
  have hsec' : ∀ b a, (secG p (B + BitVec.ofNat 64 F)).mem a →
      p.sec.mem a ∨ GW p sh (s b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [H.sp b]; exact h))
  refine reach_call (hErr.put env) (putArgs p (secG p (B + BitVec.ofNat 64 F)) 30 reason)
    hpc (fun b => (hgU b).2.1) (fun b => hG.il H b) ?_
    (fun b => ?_) ?_ (fun b => by rw [uS b, H.spn b]; omega) (fun b w s' h => h.1.1.1)
    (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, h30 b] at h
      exact hne h
    · rw [(hgU b).2.1] at h; cases h
    · rw [(hgU b).2.1] at h; cases h
  · refine ⟨hG.envOk H b, (hgU b).2.2, by rw [uS b]; exact hal, by
        show (U b).regs.read 30#5 ∈ _
        rw [h30 b]; exact hret,
      errCallPre_of hH hErr (H.A b) H.allocs (hq1 b) (hspU b)
        (by rw [uS b]; unfold errStackNeed; omega) (hsec' b) h30' 30 reason, hx0 b, hx2 b,
      (show (30 : Nat) < 2 ^ 32 by decide), hrs,
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub'⟩
  · refine WG.low H hG (fun i hi => ?_)
      (fun i h => h) (fun i h => h) trivial (fun a _ h => Or.inl h)
      (fun a ha hF => absurd (Or.inr (H.frame hF)) ha) (by rw [hpc, hpc])
    have hlt := i.isLt
    rcases Nat.lt_or_ge i.toNat 5 with h | h
    · exact hpub i h
    · have hs : ¬ p.sec.regs i := fun h' => hi ⟨h, Or.inr h'⟩
      have h29 : 29 < i.toNat := by
        rcases Nat.lt_or_ge 29 i.toNat with h' | h'
        · exact h'
        · exact absurd ⟨h, Or.inl h'⟩ hi
      rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
      · have : i = 30#5 := by bv_omega
        subst this; rw [h30, h30]
      · have e31 : i = 31#5 := by bv_omega
        have n30 : i ≠ 30#5 := by rw [e31]; decide
        rw [hhi false i h n30 h29, hhi true i h n30 h29]
        exact H.low.1 i hs
  -- after the put
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have tS : ∀ b, (T b).sp = B := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = ret := fun b => ((habi b).2.1).trans (h30 b)
  have tF : ∀ b a, InRange B F a → (T b).mem.read8 a = (U b).mem.read8 a := fun b a ha =>
    ((hpost b).1.2.1 a (notFp_frameW hH H (uS b) (fun a h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)) ha)).2.2
  refine hcont T (N, errPush p.Q (errPack 30 reason)) ?_ tP
  refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (habi b).1, (hpT b).2.1.trans (hgU b).2.2⟩, hilT,
    tS, fun b => acc_put hH hErr (H.A b) H.obj (hq1 b) (hspU b) (hpost b) (hpT b).1,
    tF, lowEq_mono ?_ hlT,
    fun b i h1 h2 => ((habi b).2.2.2.2 i h1 h2).trans (by rw [hG.vregs b]),
    fun b i h1 h2 => (habi b).2.2.2.1 i h1 h2⟩
  refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
  · rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.symm
    · exact Or.inr (by omega)
  · exact h
  · rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [uS false] at h
      refine Or.inr (Or.inr (Or.inl ?_))
      unfold stackBelow at h ⊢
      rw [htop]
      exact ⟨h.1, by omega⟩

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWFin
/-!
# q798 seal wrappers: the return

`fin_closeW`: the states after the epilogue's `ret` (memory of a `WHc` state, the entry `sp`,
the callee-saved registers and `x30` restored, `x0 = v`) satisfy `WFinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

set_option maxHeartbeats 4000000 in
theorem fin_closeW {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
    {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64} {w : Live × List (BitVec 32)}
    {lim : Nat}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) {S' : Bool → State}
    (sM : ∀ b, (S' b).mem = (T b).mem) (sS : ∀ b, (S' b).sp = (s b).sp)
    (sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = true ∧ (S' b).os = (T b).os ∧
      (S' b).tpidrEl0 = (T b).tpidrEl0 ∧ (S' b).vregs = (T b).vregs ∧
      (S' b).fpsr = (T b).fpsr ∧ (S' b).exclFails = (T b).exclFails)
    (sP : ∀ b, (S' b).pc = (s b).regs.read 30#5)
    (sR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (S' b).regs.read i = (s b).regs.read i)
    (sK : ∀ b (i : BitVec 5), i.toNat ≤ 18 ∨ i = 31#5 → (S' b).regs.read i = (T b).regs.read i)
    {v : BitVec 64} (h0 : ∀ b, (S' b).regs.read 0#5 = v)
    (hv : v.setWidth 32 ≠ 0#32 → ∀ b, readLe (T b).mem p.cell 8 ≤ lim) :
    Reach k s S' (WFinQ HInv EInv env p sh lim s) := by
  have hret : ∀ b, AbiReturn (s b) (S' b) := fun b =>
    ⟨(sF b).1, sP b, sS b, fun i h1 h2 => sR b i h1 (by omega),
      fun i h1 h2 => by rw [(sF b).2.2.2.2.1]; exact hT.vlo b i h1 h2⟩
  have hacc := fun b => acc_final (acc_quiet hH hErr (H.A b) H.obj (hT.acc b)
    ⟨fun a _ => by rw [sM b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [sM b]; exact ⟨rfl, rfl⟩,
      (sF b).2.2.1, (sF b).2.2.2.1⟩) (hret b)
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hT.low
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩) ⟨fun b => imageLoaded_of_mem
    (hT.il b) (sM b), w, ?_, fun b => ⟨(hacc b).2.2, by rw [(sF b).2.1, H.dit b], (hacc b).1,
      fun c h => cinv_of_read8 h (hacc b).2.1, (hacc b).2.1, fun hr => ?_⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [sS, sS]; exact lsp,
      by rw [sP, sP]; exact lreg 30 H.x30, by rw [(sF false).2.2.2.1, (sF true).2.2.2.1]; exact ttp,
      by rw [(sF false).2.2.2.2.2.1, (sF true).2.2.2.2.2.1]; exact tfpsr,
      by rw [(sF false).2.1, (sF true).2.1],
      by rw [(sF false).2.2.2.2.2.2, (sF true).2.2.2.2.2.2]; exact texcl,
      by rw [(sF false).1, (sF true).1],
      by rw [(sF false).2.2.1, (sF true).2.2.1]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0' : i = 0#5
      · subst h0'; rw [h0, h0]
      rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31) with
        h | h | h
      · exact absurd (Or.inr ⟨h, h0'⟩) hi
      · rw [sR false i h.1 h.2, sR true i h.1 h.2]; exact lreg i hs
      · have e : i = 31#5 := by bv_omega
        rw [sK false i (Or.inr e), sK true i (Or.inr e)]
        exact treg i (by rintro (h' | h'); exact hs h'; omega)
    · rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1]; exact tvlo i hi
    · rw [sM, sM]; exact tperm a
    · rw [sM, sM]; exact tvm a
    · rw [sM, sM]
      refine tmem a ?_
      intro h
      apply ha
      show p.sec.mem a ∨ ((∃ x ∈ sh.outs, InBuf x a) ∨
        stackBelow p.stackLo (s false).sp a ∨ CtxObj p.q a ∨ False)
      rw [H.sp false]; exact h
  · rw [sM b]
    have e : retInt (S' b) = v.setWidth 32 := by
      unfold retInt
      rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, h0 b]
    rw [e] at hr
    exact hv hr b

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWCall
/-!
# q798 seal wrappers: the `EVP_AEAD_CTX_sealv` call

`reach_sealvW`: at `EVP_AEAD_CTX_sealv` from a `WG` state, given the callee's precondition for a
public parameter `p'` (the wrapper's, except its secrets, buffers and arrays: outputs inside the
wrapper's, secrets inside the wrapper's or its stack), the call meets `ctx_sealvL` and the runs
continue from `WHc` states at the return site, with `x0` public and, on success, the cell bound
`p'.tag.2`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

set_option maxHeartbeats 4000000 in
theorem reach_sealvW {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p sh ent F s B) {U : Bool → State} (hG : WG s B F U)
    (hpc : ∀ b, (U b).pc = ctxSealvAddr) {ret : BitVec 64}
    (h30 : ∀ b, (U b).regs.read 30#5 = ret) (hret : ret ∈ returnSites ctxSealvAddr)
    (hne : ctxSealvAddr ≠ ret)
    (p' : ApiArgs) (hL : p'.L = p.L) (hR : p'.R = p.R) (hb : p'.b = p.b)
    (hn : p'.n = p.n) (ht : p'.t = p.t) (hO : p'.O = p.O) (hq : p'.q = p.q)
    (hlo : p'.stackLo = p.stackLo) (hcell : p'.cell = p.cell)
    (hso : ∀ a, (∃ x ∈ (sealvShape p').outs, InBuf x a) → ∃ x ∈ sh.outs, InBuf x a)
    (hsr : ∀ i, p'.sec.regs i → p.sec.regs i ∨ i.toNat ≤ 29)
    (hsv : ∀ i, p'.sec.vlo i → p.sec.vlo i ∨ ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15))
    (hsm : ∀ a, p'.sec.mem a → p.sec.mem a ∨ stackBelow p.stackLo (B + BitVec.ofNat 64 F) a)
    (hs0 : ¬ p'.sec.regs 0#5)
    (hpre : ∀ b, ApiPre HInv EInv env p' (sealvShapeL p') (U b) ∧ ObjOk p' ∧
      p'.zeroed = false ∧ IovecsAt (U b).mem p'.iovAt p'.iov ∧
      IvecsAt (U b).mem p'.advAt p'.adv ∧ ∃ c, CtxHolds Q791.Ctx.CInv env p' c (U b))
    (hlow : LowEq p'.sec (U false) (U true))
    (hcont : ∀ (T : Bool → State) (w : Live × List (BitVec 32)),
      WHc HInv EInv env p sh s B F (fun b => (U b).mem) (fun b i => (U b).regs.read i) w T →
      (∀ b, (T b).pc = ret) → (T false).regs.read 0#5 = (T true).regs.read 0#5 →
      (∀ b, retInt (T b) ≠ 0#32 → readLe (T b).mem p.cell 8 ≤ p'.tag.2) → Reach k s T Q) :
    Reach k s U Q := by
  have hal := H.al
  have hF0 := H.hF0
  have htop := H.topN
  have uS := hG.sp
  have hgU := hG.good
  have hq1 := fun b => WG.quiet H hG b
  have hspU : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [uS b, H.spn b]; omega
  have hsh : ∀ a, (∃ x ∈ (sealvShape p').outs ++ (sealvShape p').cells.map cellBuf, InBuf x a) →
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a := by
    rintro a ⟨x, hx, hin⟩
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨y, hy, hiny⟩ := hso a ⟨x, h, hin⟩
      exact ⟨y, List.mem_append_left _ hy, hiny⟩
    · have e : x = cellBuf p.cell := by
        simp only [sealvShape, List.map_cons, List.map_nil, List.mem_singleton] at h
        rw [h, hcell]
      subst e
      exact ⟨_, H.cellMem, hin⟩
  refine reach_call (ctx_sealvL hk hH hErr hS hM env) p' hpc (fun b => (hgU b).2.1)
    (fun b => hG.il H b) ?_ (fun b => ⟨hG.envOk H b, (hgU b).2.2, by rw [uS b]; exact hal, by
        show (U b).regs.read 30#5 ∈ _
        rw [h30 b]; exact hret, hpre b⟩) hlow
    (fun b => by rw [uS b, H.spn b]; omega) (fun b w s' h => h.1.1.1.1)
    (fun T w hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, h30 b] at h
      exact hne h
    · rw [(hgU b).2.1] at h; cases h
    · rw [(hgU b).2.1] at h; cases h
  have hpost := fun b => (hpT b).2.2.1
  have habi := fun b => (hpost b).1.1
  have tS : ∀ b, (T b).sp = B := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = ret := fun b => ((habi b).2.1).trans (h30 b)
  have tF : ∀ b a, InRange B F a → (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ha
    have hmf := (hpost b).1.2.1
    rw [hL, hlo, hO, hq] at hmf
    exact (hmf a (notFp_frameW hH H (uS b) (fun a h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (hsh a h)))) ha)).2.2
  refine hcont T w ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (habi b).1,
      (hpT b).2.1.trans (hgU b).2.2⟩, hilT,
    tS, fun b => acc_methW hH (H.A b) hL hR hb hn ht hO hq hlo hsh (hq1 b) (hspU b) (hpost b)
      (hpT b).1 (hpT b).2.2.2.2.1 H.obj,
    tF, lowEq_mono ?_ hlT,
    fun b i h1 h2 => ((habi b).2.2.2.2 i h1 h2).trans (by rw [hG.vregs b]),
    fun b i h1 h2 => (habi b).2.2.2.1 i h1 h2⟩ tP
    (hlT.1 0#5 (by rintro (h | ⟨-, h⟩); exact hs0 h; exact h rfl))
    (fun b h => by rw [← hcell]; exact (hpT b).2.2.2.2.2 h)
  refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
  · rcases h with h | ⟨h, -⟩
    · exact hsr i h
    · exact Or.inr (by omega)
  · rcases h with h | h
    · exact hsv i h
    · exact Or.inr h
  · rcases h with h | h | h | h | h
    · rcases hsm a h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl (hso a h))
    · rw [uS false, hlo] at h
      refine Or.inr (Or.inr (Or.inl ?_))
      unfold stackBelow at h ⊢
      rw [htop]
      exact ⟨h.1, by omega⟩
    · rw [hq] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact h.elim

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWPre
/-!
# q798 `seal`/`seal_scatter`: `sealv`'s precondition at the call

Generic over the wrapper: at the `bl` to `EVP_AEAD_CTX_sealv` (`sp = B`, only the frame
written, the `aadvec` stack arguments at `[B, B+16)`), `ApiPre` of `sealvShapeL` holds for the
caller's parameter with new secrets, `iovec`s, `aadvec`s and tag (`sealvArgs`), given the facts
about the new buffers that depend on the wrapper (`preW`). Also: `agree_w64` (bytes two memories
agree on after equal 64-bit stores), `ctxW` (the context still holds).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

/-- Bytes on which two memories agree, after the same 64-bit store. -/
theorem agree_w64 {m1 m2 : Memory} {P : BitVec 64 → Prop}
    (h : ∀ a, P a → m1.read8 a = m2.read8 a) (x v : BitVec 64) (hx : x.toNat + 8 < 2 ^ 64) :
    ∀ a, (P a ∨ InRange x 8 a) → (m1.write64 x v).read8 a = (m2.write64 x v).read8 a := by
  intro a ha
  apply read8_write64_cong
  intro hne
  rcases ha with ha | ha
  · exact h a ha
  · exfalso
    unfold InRange at ha
    apply hne (a.toNat - x.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of_q806x _ _ (by omega)]; omega

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}

/-- The context still holds after frame writes. -/
theorem ctxW (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B) (b : Bool)
    {U : State} (hw : Wrote (InRange B F) (s b).mem U.mem) (p' : ApiArgs) (hq : p'.q = p.q)
    (hae : p'.ae = p.ae) (htl : p'.tagLen = p.tagLen) (hz : p'.zeroed = p.zeroed) :
    ∃ c, CtxHolds Q791.Ctx.CInv env p' c U := by
  obtain ⟨c, h1, h2, h3, h4⟩ := H.ctx b
  refine ⟨c, ?_, h2.trans hae.symm, h3.trans htl.symm, h4.trans hz.symm⟩
  rw [hq]
  exact cinv_of_read8 h1 (fun a ha => hw.rd a (H.objNF hH ha))

set_option maxHeartbeats 4000000 in
/-- `ApiPre` of `sealv` at the call. -/
theorem preW (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) {U : State}
    (hw : Wrote (InRange B F) (s b).mem U.mem) (hsp : U.sp = B) (hos : U.os = (s b).os)
    (htp : U.tpidrEl0 = (s b).tpidrEl0)
    (S : Secrets) (iv : List Iovec) (av : List Buf) (tg : Buf) (ia aa : BitVec 64)
    (hr : ∀ i (h : i < 8), U.regs.read (BitVec.ofNat 5 i) =
      (sealvShape (sealvArgs p S iv av tg ia aa)).args[i]'(by simp [sealvShape]; omega))
    (hst0 : U.mem.read64 B = aa) (hst1 : U.mem.read64 (B + 8#64) = len64 av.length)
    (hl48 : ∀ x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).all, x.1.toNat + x.2 ≤ 2 ^ 48)
    (hins : ∀ x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).ins, ∀ a, InBuf x a →
      ∃ y ∈ sh.ins, InBuf y a)
    (houts : ∀ x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).outs, ∀ a, InBuf x a →
      ∃ y ∈ sh.outs, InBuf y a)
    (harr : ∀ x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).arrays, ∀ a, InBuf x a →
      B.toNat + 16 ≤ a.toNat ∧ a.toNat < B.toNat + F)
    (hpw : (sealvShape (sealvArgs p S iv av tg ia aa)).outs.Pairwise BufDisjoint)
    (halias : ∀ (j : Nat) (hj : j < (sealvShape (sealvArgs p S iv av tg ia aa)).outs.length)
      (k : Nat) (hk : k < (sealvShape (sealvArgs p S iv av tg ia aa)).ins.length),
      BufDisjoint ((sealvShape (sealvArgs p S iv av tg ia aa)).outs[j]'hj)
        ((sealvShape (sealvArgs p S iv av tg ia aa)).ins[k]'hk) ∨
      ((j, k) ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).inplace ∧
        ((sealvShape (sealvArgs p S iv av tg ia aa)).outs[j]'hj).1 =
          ((sealvShape (sealvArgs p S iv av tg ia aa)).ins[k]'hk).1))
    (hsm : ∀ a, S.mem a → p.sec.mem a ∨ stackBelow p.stackLo (B + BitVec.ofNat 64 F) a)
    (hsarr : ∀ x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).arrays, ∀ a, InBuf x a →
      ¬ S.mem a)
    (hs16 : ∀ a, InRange B 16 a → ¬ S.mem a)
    (hreg : ∀ i : BitVec 5, i.toNat < 8 → ¬ S.regs i) (h30 : ¬ S.regs 30) :
    ApiPre HInv EInv env (sealvArgs p S iv av tg ia aa)
      (sealvShapeL (sealvArgs p S iv av tg ia aa)) U := by
  have hlo := H.lo
  have h48 := H.h48
  have hF := H.hF
  have hF0 := H.hF0
  have hspb := H.spn b
  have hpre := H.A b
  have hq : Quiet (GW p sh (s b)) (s b) U :=
    ⟨fun a ha => ⟨hw.perm a, hw.vm a, hw.rd a (fun hF =>
      ha (Or.inl (by rw [H.sp b]; exact H.frame hF)))⟩,
      fun a _ => ⟨hw.perm a, hw.vm a⟩, hos, htp⟩
  have hsb : ∀ a, stackBelow p.stackLo B a → stackBelow p.stackLo (B + BitVec.ofNat 64 F) a := by
    intro a ha; unfold stackBelow at ha ⊢; rw [H.topN]; omega
  have hsb' : ∀ a, stackBelow p.stackLo B a → stackBelow p.stackLo (s b).sp a := by
    intro a ha; rw [H.sp b]; exact hsb a ha
  have h16F : ∀ a, InRange B 16 a → stackBelow p.stackLo (s b).sp a := by
    intro a ha; rw [H.sp b]; exact H.frame (by unfold InRange at ha ⊢; omega)
  have harrF : ∀ x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).arrays, ∀ a, InBuf x a →
      InRange B F a := fun x hx a ha => by
    have := harr x hx a ha; unfold InRange; omega
  obtain ⟨hHI, hEI, hOL, hphys, hcount, hbytes, hR, -, hook, -, -, hrd, hrw, hbuf, -,
    -, hdis, -, -, hsecm, hsecca, -, -, -, -, -⟩ := H.A b
  -- the new buffers lie in the caller's
  have hcellS : ∀ a, InBuf (cellBuf p.cell) a → ∃ y ∈ sh.all, InBuf y a :=
    fun a ha => ⟨_, H.cellAll, ha⟩
  have hsub : ∀ x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).ins ++
      (sealvShape (sealvArgs p S iv av tg ia aa)).outs ++
      (sealvShape (sealvArgs p S iv av tg ia aa)).cells.map cellBuf, ∀ a, InBuf x a →
      ∃ y ∈ sh.all, InBuf y a := by
    intro x hx a ha
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, hya⟩ := hins x hx a ha
        exact ⟨y, mem_allW_ins hy, hya⟩
      · obtain ⟨y, hy, hya⟩ := houts x hx a ha
        exact ⟨y, mem_allW_outs hy, hya⟩
    · have : x = cellBuf p.cell := by simpa [sealvShape, sealvArgs] using hx
      subst this; exact hcellS a ha
  have hsubB : ∀ x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).ins ++
      (sealvShape (sealvArgs p S iv av tg ia aa)).outs ++
      (sealvShape (sealvArgs p S iv av tg ia aa)).cells.map cellBuf, ∀ a, InBuf x a →
      CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo B a ∧ ¬ InRange B F a ∧ ¬ CtxObj p.q a := by
    intro x hx a ha
    obtain ⟨y, hy, hya⟩ := hsub x hx a ha
    obtain ⟨h1, h2, -, h4⟩ := H.bufs b hy hya
    exact ⟨h1, fun h => h2 (hsb' a h), H.bufNF b hy hya, h4⟩
  refine ⟨?_, ?_, hOL, ?_, ?_, ?_, hR, by simp [sealvShapeL, sealvShape], fun a ha => ?_,
    ⟨fun i h h8 _ => hr i h8, fun j hj => ?_⟩, hl48, fun x hx a ha => ?_, fun x hx a ha => ?_,
    fun x hx a ha => ?_, hpw, halias, fun o ho x hx a hoa hxa => ?_, by simp [sealvShapeL,
      sealvShape, sealvArgs], fun c hc x hx a hca hxa => ?_, fun a ha => ?_, fun x hx a ha => ?_,
    fun a ha => ?_, fun i hi _ => hreg i (by simp [sealvShapeL, sealvShape] at hi; omega), h30,
    ?_, fun a ha => H.stkO b a (hsb a (by rw [hsp] at ha; exact ha))⟩
  · exact hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre (fun a h => h) hq)
  · exact (show EInv env p.O p.Q U by
      simpa using hErr.frame _ _ _ _ _ hEI (by
        simpa using errFrame_of_quiet (N := []) hH hpre (fun a h => by
          obtain ⟨e, he, _⟩ := h; simp at he) hq))
  · unfold apiPhys at hphys ⊢; rw [H.allocs] at hphys; exact hphys
  · unfold apiCount at hcount ⊢; rw [H.allocs] at hcount; exact hcount
  · unfold apiBytes at hbytes ⊢; rw [H.allocs] at hbytes; exact hbytes
  · have hi := hook_image ha
    have hnF : ¬ InRange B F a := fun hF => H.frameImg a hF hi
    obtain ⟨h1, h2⟩ := hook a ha
    exact ⟨isReadable_congr ⟨hw.perm a, hw.vm a⟩ h1, by rw [hw.rd a hnF]; exact h2⟩
  · have : j = 0 ∨ j = 1 := by simp [sealvShapeL, sealvShape] at hj; omega
    rcases this with rfl | rfl
    · rw [← readLe_read64, hsp]
      show (U.mem.read64 (B + 0#64)).toNat = aa.toNat
      rw [BitVec.add_zero, hst0]
    · rw [← readLe_read64, hsp]
      show (U.mem.read64 (B + 8#64)).toNat = (len64 av.length).toNat
      rw [hst1]
  · -- readable
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, hya⟩ := hins x hx a ha
      exact isReadable_congr ⟨hw.perm a, hw.vm a⟩ (hrd y (List.mem_append_left _ hy) a hya)
    · exact isReadable_of_rw (hw.isRw (H.stkRw b a (H.frame (harrF x hx a ha))).1)
  · -- read-write
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, hya⟩ := houts x hx a ha
      exact hw.isRw (hrw y (List.mem_append_left _ hy) a hya)
    · have : x = cellBuf p.cell := by simpa [sealvShapeL, sealvShape, sealvArgs] using hx
      subst this
      exact hw.isRw (hrw _ H.cellMem a ha)
  · -- every buffer
    have hx' : x ∈ ((sealvShape (sealvArgs p S iv av tg ia aa)).ins ++
        (sealvShape (sealvArgs p S iv av tg ia aa)).outs ++
        (sealvShape (sealvArgs p S iv av tg ia aa)).cells.map cellBuf) ∨
        x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).arrays := by
      have hx2 : x ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).all := hx
      unfold Shape.all at hx2; simpa only [List.mem_append, or_assoc] using hx2
    rw [hsp]
    rcases hx' with hx' | hx'
    · obtain ⟨h1, h2, h3, h4⟩ := hsubB x hx' a ha
      refine ⟨h1, h2, fun h => h3 ?_, h4⟩
      unfold StackArgBytes at h; rw [hsp] at h
      unfold InRange at h ⊢; simp [sealvShapeL, sealvShape] at h; omega
    · have h := harr x hx' a ha
      have hF' := harrF x hx' a ha
      refine ⟨Or.inr (H.stkO b a (H.frame hF')), fun h' => by unfold stackBelow at h'; omega,
        fun h' => ?_, fun h' => H.objNF hH h' hF'⟩
      unfold StackArgBytes at h'; rw [hsp] at h'
      unfold InRange at h'; simp [sealvShapeL, sealvShape] at h'; omega
  · -- outputs and inputs vs cells and arrays
    have ho' : o ∈ (sealvShape (sealvArgs p S iv av tg ia aa)).ins ++
        (sealvShape (sealvArgs p S iv av tg ia aa)).outs ++
        (sealvShape (sealvArgs p S iv av tg ia aa)).cells.map cellBuf := by
      rcases List.mem_append.1 ho with h | h
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_left _ (List.mem_append_left _ h)
    rcases List.mem_append.1 hx with hx | hx
    · have : x = cellBuf p.cell := by simpa [sealvShapeL, sealvShape, sealvArgs] using hx
      subst this
      have hoy : ∃ y ∈ sh.outs ++ sh.ins, InBuf y a := by
        rcases List.mem_append.1 ho with h | h
        · obtain ⟨y, hy, hya⟩ := houts o h a hoa
          exact ⟨y, List.mem_append_left _ hy, hya⟩
        · obtain ⟨y, hy, hya⟩ := hins o h a hoa
          exact ⟨y, List.mem_append_right _ hy, hya⟩
      obtain ⟨y, hy, hya⟩ := hoy
      exact hdis y hy (cellBuf p.cell) (List.mem_append_left _ (by rw [H.cells]; simp)) a hya hxa
    · exact (hsubB o ho' a hoa).2.2.1 (harrF x hx a hxa)
  · -- the cell vs the arrays
    have : c = p.cell := by simpa [sealvShapeL, sealvShape, sealvArgs] using hc
    subst this
    exact H.bufNF b H.cellAll hca (harrF x hx a hxa)
  · -- secrets in caller memory
    rcases hsm a ha with h | h
    · exact hsecm a h
    · exact Or.inr (H.stkO b a h)
  · -- no secret in the cell or the arrays
    rcases List.mem_append.1 hx with hx | hx
    · have : x = cellBuf p.cell := by simpa [sealvShapeL, sealvShape, sealvArgs] using hx
      subst this
      intro hS
      rcases hsm a hS with h | h
      · exact hsecca _ (List.mem_append_left _ (by rw [H.cells]; simp)) a ha h
      · exact (H.bufs b H.cellAll ha).2.1 (by rw [H.sp b]; exact h)
    · exact hsarr x hx a ha
  · -- the stack arguments
    have h' : InRange B 16 a := by
      unfold StackArgBytes at ha; rw [hsp] at ha
      simpa [sealvShapeL, sealvShape] using ha
    exact ⟨hs16 a h', isReadable_of_rw (hw.isRw (H.stkRw b a (by
      rw [← H.sp b]; exact h16F a h')).1)⟩
  · refine ⟨by rw [hsp]; show p.stackLo.toNat + 24656 ≤ B.toNat; omega, by rw [hsp]; omega,
      fun a ha => ?_⟩
    rw [hsp] at ha
    have := H.stkRw b a (hsb a ha)
    exact ⟨hw.isRw this.1, this.2⟩

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWSBase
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

/-! ## Reading the frame after inner calls -/

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
  {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64} {w : Live × List (BitVec 32)}

theorem WHc.rd64 (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) (o : Nat) (ho : o + 8 ≤ F) :
    (T b).mem.read64 (B + BitVec.ofNat 64 o) = (M b).read64 (B + BitVec.ofNat 64 o) :=
  read64_congr (P := InRange B F) (fun a ha => hT.fr b a ha) _ (H.inF o 8 ho)

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWCBase
/-!
# q798 `EVP_AEAD_CTX_seal_scatter` (0x1005688-0x100578b): frame, entry facts, invariants

Frame `B = sp - 0x90`: `[B]` `&aadvec`, `[B+8]` 1 (sealv's stack arguments), `[B+0x10]` the
`CRYPTO_IVEC` `{ad, ad_len}`, `[B+0x20]` the two `CRYPTO_IOVEC`s `{out, in, in_len}`,
`{out_tag, extra_in, extra_in_len}`, `[B+0x50]` x29, x30, `[B+0x60]` x24, x23, `[B+0x70]` x22, x21,
`[B+0x80]` x20, x19. Callee-saved copies: `x19 = out_tag_len`, `x20 = max_out_tag_len`,
`x21 = out_tag`, `x22 = out`, `x23 = in_len`, `x24 = extra_in_len`. Stack arguments at the entry
`sp = B + 0x90`: `in_len`, `extra_in`, `extra_in_len`, `ad`, `ad_len`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem returnSites_scatter : returnSites ctxSealScatterAddr = [0x1002820#64] := by
  decide +kernel
theorem site_putC : (0x10056e4#64 : BitVec 64) ∈ returnSites errPutAddr := by decide +kernel
theorem site_setC1 : (0x1005758#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel
theorem site_setC2 : (0x100576c#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel
theorem site_sealvC : (0x100572c#64 : BitVec 64) ∈ returnSites ctxSealvAddr := by decide +kernel

section
variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldr` from readable (not necessarily writable) memory. -/
theorem stepLdrR (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

end

theorem RC.congr {p : ApiArgs} {s : Bool → State} {R R' : Bool → BitVec 5 → BitVec 64}
    (h : RC p s R) (e : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → R' b i = R b i) :
    RC p s R' :=
  ⟨fun b => (e b _ (by decide) (by decide)).trans (h.r19 b),
    fun b => (e b _ (by decide) (by decide)).trans (h.r20 b),
    fun b => (e b _ (by decide) (by decide)).trans (h.r21 b),
    fun b => (e b _ (by decide) (by decide)).trans (h.r22 b),
    fun b => (e b _ (by decide) (by decide)).trans (h.r23 b),
    fun b => (e b _ (by decide) (by decide)).trans (h.r24 b),
    fun b i h1 h2 => (e b i (by omega) h2).trans (h.keep b i h1 h2)⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem WHyp.hraC (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B)
    (b : Bool) (x : BitVec 64) (h1 : 0x1005688 ≤ x.toNat) (h2 : x.toNat < 0x100578c) :
    x ≠ (s b).regs.read 30 := by
  intro e
  have hm := H.ra b
  rw [returnSites_scatter, ← e] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm; simp at h1

/-- The argument registers. -/
theorem WHyp.argsC (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B)
    (b : Bool) :
    (s b).regs.read 0#5 = p.q ∧ (s b).regs.read 1#5 = p.out.1 ∧
    (s b).regs.read 2#5 = p.tag.1 ∧ (s b).regs.read 3#5 = p.cell ∧
    (s b).regs.read 4#5 = len64 p.tag.2 ∧ (s b).regs.read 5#5 = p.nonce.1 ∧
    (s b).regs.read 6#5 = len64 p.nonce.2 ∧ (s b).regs.read 7#5 = p.inp.1 := by
  obtain ⟨_, ⟨ha, _⟩, _, _⟩ := apiPre_parts (H.A b)
  refine ⟨ha 0 (by simp [scatterShape]) (by omega) (by simp [scatterShape]),
    ha 1 (by simp [scatterShape]) (by omega) (by simp [scatterShape]),
    ha 2 (by simp [scatterShape]) (by omega) (by simp [scatterShape]),
    ha 3 (by simp [scatterShape]) (by omega) (by simp [scatterShape]),
    ha 4 (by simp [scatterShape]) (by omega) (by simp [scatterShape]),
    ha 5 (by simp [scatterShape]) (by omega) (by simp [scatterShape]),
    ha 6 (by simp [scatterShape]) (by omega) (by simp [scatterShape]),
    ha 7 (by simp [scatterShape]) (by omega) (by simp [scatterShape])⟩

/-- The stack arguments `in_len`, `extra_in`, `extra_in_len`, `ad`, `ad_len`. -/
theorem WHyp.stackArgsC (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B)
    (b : Bool) :
    (s b).mem.read64 (B + BitVec.ofNat 64 144) = len64 p.inp.2 ∧
    (s b).mem.read64 (B + BitVec.ofNat 64 152) = p.extra.1 ∧
    (s b).mem.read64 (B + BitVec.ofNat 64 160) = len64 p.extra.2 ∧
    (s b).mem.read64 (B + BitVec.ofNat 64 168) = p.ad.1 ∧
    (s b).mem.read64 (B + BitVec.ofNat 64 176) = len64 p.ad.2 := by
  obtain ⟨_, ⟨_, ha⟩, _, _⟩ := apiPre_parts (H.A b)
  have e : ∀ j, (s b).sp + BitVec.ofNat 64 (8 * j) = B + BitVec.ofNat 64 (144 + 8 * j) := by
    intro j; rw [H.sp b, BitVec.add_assoc, ← BitVec.ofNat_add]
  have r : ∀ j (h : 8 + j < (scatterShape p).args.length),
      (s b).mem.read64 (B + BitVec.ofNat 64 (144 + 8 * j)) =
        BitVec.ofNat 64 ((scatterShape p).args[8 + j]'h).toNat := fun j h => by
    rw [← e j]; exact read64_of_readLe (ha j h)
  have h0 := r 0 (by simp [scatterShape])
  have h1 := r 1 (by simp [scatterShape])
  have h2 := r 2 (by simp [scatterShape])
  have h3 := r 3 (by simp [scatterShape])
  have h4 := r 4 (by simp [scatterShape])
  simp only [scatterShape, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- The stack arguments: readable, off the frame, not secret. -/
theorem WHyp.stkArgC (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B)
    (b : Bool) {a : BitVec 64} (ha : InRange (B + BitVec.ofNat 64 144) 40 a) :
    IsReadable (s b).mem a ∧ ¬ InRange B 144 a ∧ ¬ p.sec.mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  have hB : (B + BitVec.ofNat 64 144).toNat = B.toNat + 144 :=
    toNat_add_of_q806x _ 144 (by have := H.h48; omega)
  have h' := h a (by
    show InRange (s b).sp (8 * ((scatterShape p).args.length - 8)) a
    rw [H.sp b]
    simpa [scatterShape] using ha)
  refine ⟨h'.2, fun hF => ?_, h'.1⟩
  unfold InRange at ha hF; rw [hB] at ha; omega

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWCTail
/-!
# q798 `EVP_AEAD_CTX_seal_scatter`: the cleanup and the epilogue (0x1005744-0x1005788)

```
1005744 cbz x23, 1005758          ; in_len == 0
1005748 mov x0, x22
100574c mov w1, wzr
1005750 mov x2, x23
1005754 bl memset                 ; memset(out, 0, in_len)
1005758 cbz x20, 100576c          ; max_out_tag_len == 0
100575c mov x0, x21
1005760 mov w1, wzr
1005764 mov x2, x20
1005768 bl memset                 ; memset(out_tag, 0, max_out_tag_len)
100576c mov w0, wzr
1005770 str xzr, [x19]            ; *out_tag_len = 0
1005774 ldp x20, x19, [sp, #0x80]
1005778 ldp x22, x21, [sp, #0x70]
100577c ldp x24, x23, [sp, #0x60]
1005780 ldp x29, x30, [sp, #0x50]
1005784 add sp, sp, #0x90
1005788 ret
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64}
  {w : Live × List (BitVec 32)}

set_option maxHeartbeats 8000000 in
/-- The epilogue. -/
theorem epiC (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (scatterShape p) s B 144 M R w T)
    (hM : ∀ b, SlotsC (s b) B (M b))
    (hR : ∀ b (i : BitVec 5), 25 ≤ i.toNat → i.toNat ≤ 28 → R b i = (s b).regs.read i)
    (hpc : ∀ b, (T b).pc = 0x1005774#64) {v : BitVec 64} (h0 : ∀ b, (T b).regs.read 0#5 = v)
    (hv : v.setWidth 32 ≠ 0#32 → ∀ b, readLe (T b).mem p.cell 8 ≤ p.tag.2) :
    Reach k s T (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have hal := H.al
  have h48 := H.h48
  have e136 : B + 0x80#64 + 8#64 = B + 136#64 := by rw [BitVec.add_assoc]; rfl
  have e120 : B + 0x70#64 + 8#64 = B + 120#64 := by rw [BitVec.add_assoc]; rfl
  have e104 : B + 0x60#64 + 8#64 = B + 104#64 := by rw [BitVec.add_assoc]; rfl
  have e88 : B + 0x50#64 + 8#64 = B + 88#64 := by rw [BitVec.add_assoc]; rfl
  have rw8 := fun b o (h : o + 8 ≤ 144) => WHc.rwF H hT b o 8 h
  have rd := fun b o (h : o + 8 ≤ 144) => WHc.rd64 H hT b o h
  -- ldp x20, x19, [sp, #0x80]
  refine stepLdp 0x1005774#64 0x4774 20#5 19#5 (.Offset .sp 0x80#64) (B + 0x80#64)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl hT.good hpc (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x80#64) (fun b => ea_sp (hT.sp b) 0x80#64)
    (fun b => rw8 b 128 (by omega))
    (fun b => by rw [e136]; exact rw8 b 136 (by omega))
    (fun b => (rd b 128 (by omega)).trans (hM b).2.2.2.2.2.2.1)
    (fun b => by rw [e136]; exact (rd b 136 (by omega)).trans (hM b).2.2.2.2.2.2.2) ?_
  -- ldp x22, x21, [sp, #0x70]
  refine stepLdp 0x1005778#64 0x4778 22#5 21#5 (.Offset .sp 0x70#64) (B + 0x70#64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x70#64) (fun b => ea_sp (hT.sp b) 0x70#64)
    (fun b => rw8 b 112 (by omega))
    (fun b => by rw [e120]; exact rw8 b 120 (by omega))
    (fun b => (rd b 112 (by omega)).trans (hM b).2.2.2.2.1)
    (fun b => by rw [e120]; exact (rd b 120 (by omega)).trans (hM b).2.2.2.2.2.1) ?_
  -- ldp x24, x23, [sp, #0x60]
  refine stepLdp 0x100577c#64 0x477c 24#5 23#5 (.Offset .sp 0x60#64) (B + 0x60#64)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x60#64) (fun b => ea_sp (hT.sp b) 0x60#64)
    (fun b => rw8 b 96 (by omega))
    (fun b => by rw [e104]; exact rw8 b 104 (by omega))
    (fun b => (rd b 96 (by omega)).trans (hM b).2.2.1)
    (fun b => by rw [e104]; exact (rd b 104 (by omega)).trans (hM b).2.2.2.1) ?_
  -- ldp x29, x30, [sp, #0x50]
  refine stepLdp 0x1005780#64 0x4780 29#5 30#5 (.Offset .sp 0x50#64) (B + 0x50#64)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x50#64) (fun b => ea_sp (hT.sp b) 0x50#64)
    (fun b => rw8 b 80 (by omega))
    (fun b => by rw [e88]; exact rw8 b 88 (by omega))
    (fun b => (rd b 80 (by omega)).trans (hM b).1)
    (fun b => by rw [e88]; exact (rd b 88 (by omega)).trans (hM b).2.1) ?_
  -- add sp, sp, #0x90
  have hspA : ∀ b, ((T b).sp + (0x090#12 : BitVec 12).zeroExtend 64).toNat ≤ (s b).sp.toNat := by
    intro b
    rw [hT.sp b, H.spn b,
      show (0x090#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 144 from rfl,
      toNat_add_of_q806x _ _ (by omega)]
    exact Nat.le_refl _
  refine stepA_q806x 0x1005784#64 0x4784 (.addSubImm .W64 .ADD .sp .sp 0x090#12 false)
    (fun _ t => { t with sp := t.sp + (0x090#12 : BitVec 12).zeroExtend 64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_addsp _ _) ?_ (hspf := fun b _ => hspA b)
  -- ret
  refine stepA_q806x 0x1005788#64 0x4788 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (S' b).regs.read i = (s b).regs.read i := by
    intro b i h1 h2
    by_cases hc : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 29#5 ∨
        i = 30#5
    · subst hS'
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    · have n : ∀ j : BitVec 5, (j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨
          j = 24#5 ∨ j = 29#5 ∨ j = 30#5) → i ≠ j := fun j hj e => hc (e ▸ hj)
      have h28 : i.toNat ≤ 28 := by
        have a1 : i ≠ 29#5 := n _ (by decide)
        have a2 : i ≠ 30#5 := n _ (by decide)
        bv_omega
      have h25 : 25 ≤ i.toNat := by
        have a1 : i ≠ 19#5 := n _ (by decide)
        have a2 : i ≠ 20#5 := n _ (by decide)
        have a3 : i ≠ 21#5 := n _ (by decide)
        have a4 : i ≠ 22#5 := n _ (by decide)
        have a5 : i ≠ 23#5 := n _ (by decide)
        have a6 : i ≠ 24#5 := n _ (by decide)
        bv_omega
      subst hS'
      simp only [rd_write_q806x, n 19#5 (by decide), n 20#5 (by decide), n 21#5 (by decide),
        n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide), n 29#5 (by decide),
        n 30#5 (by decide), ↓reduceIte]
      rw [hT.keep b i h1 (by omega), hR b i h25 h28]
  have sK : ∀ b (i : BitVec 5), i.toNat ≤ 18 ∨ i = 31#5 →
      (S' b).regs.read i = (T b).regs.read i := by
    intro b i hi
    have n : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → i ≠ j := by
      rintro j h1 h2 rfl
      rcases hi with h | h
      · omega
      · subst h; simp at h2
    subst hS'
    simp only [rd_write_q806x, n 19#5 (by decide) (by decide), n 20#5 (by decide) (by decide),
      n 21#5 (by decide) (by decide), n 22#5 (by decide) (by decide),
      n 23#5 (by decide) (by decide), n 24#5 (by decide) (by decide),
      n 29#5 (by decide) (by decide), n 30#5 (by decide) (by decide), ↓reduceIte]
  refine fin_closeW hH hErr H hT (fun b => by subst hS'; rfl)
    (fun b => by subst hS'; show (T b).sp + _ = _; rw [hT.sp b, H.sp b]; rfl)
    (fun b => by subst hS'; exact ⟨(hT.good b).2.1, (hT.good b).2.2, rfl, rfl, rfl, rfl, rfl⟩)
    (fun b => by subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    sR sK (fun b => by rw [sK b 0#5 (Or.inl (by decide)), h0 b]) hv

set_option maxHeartbeats 4000000 in
/-- 0x100576c: `mov w0, wzr; str xzr, [x19]`, then the epilogue. -/
theorem fin0C (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (scatterShape p) s B 144 M R w T)
    (hM : ∀ b, SlotsC (s b) B (M b)) (hR : RC p s R)
    (hpc : ∀ b, (T b).pc = 0x100576c#64) :
    Reach k s T (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have hcI := H.cellInSet
  -- mov w0, wzr
  refine stepA_q806x 0x100576c#64 0x476c (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- str xzr, [x19]
  refine stepStr_q806x 0x1005770#64 0x4770 .X64 .xzr (.Offset (.gpr 19#5) 0#64) p.cell (fun _ => 0#64)
    (by rfl) rfl (by omega) (by omega) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b i hi => hT.rwOut hH H b H.cellMem (hcI i hi)) (fun _ => rfl) ?_
  · rw [ea_reg (by rfl) 0#64]
    show (((T b).regs.write 0#5 0#64).read 19#5 + 0#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), hT.keep b _ (by decide) (by decide), hR.r19 b,
      BitVec.add_zero]
  refine epiC hH hErr H (WHc.st hH hErr H hT (v := fun _ => 0#64) rfl (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl) (fun b => rfl)
    (fun b i h1 h2 => rd_ne _ _ _ _ (lo_ne h1 (by decide)))
    (by show ((T false).regs.write 0#5 0#64).read 30#5 = ((T true).regs.write 0#5 0#64).read 30#5
        rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hT.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) rfl) hM hR.keep
    (fun b => rfl) (v := 0#64) (fun b => rd_same _ _ _) (fun h => absurd (by decide) h)

set_option maxHeartbeats 4000000 in
/-- 0x1005758: the tag `memset` (unless `max_out_tag_len` is zero), then `fin0C`. -/
theorem fail2C (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (scatterShape p) s B 144 M R w T)
    (hMs : ∀ b, SlotsC (s b) B (M b)) (hR : RC p s R)
    (hpc : ∀ b, (T b).pc = 0x1005758#64) :
    Reach k s T (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have hob : p.tag.1.toNat + p.tag.2 ≤ 2 ^ 48 := H.lt48 (mem_allW_outs (by simp [scatterShape]))
  have r20 : ∀ b, (T b).regs.read 20#5 = len64 p.tag.2 := fun b =>
    (hT.keep b _ (by decide) (by decide)).trans (hR.r20 b)
  have r21 : ∀ b, (T b).regs.read 21#5 = p.tag.1 := fun b =>
    (hT.keep b _ (by decide) (by decide)).trans (hR.r21 b)
  by_cases hz : p.tag.2 = 0
  · refine stepA_q806x 0x1005758#64 0x4758 (.cbz .W64 false (.gpr 20#5) 0x14#64)
      (fun _ t => { t with pc := t.pc + 0x14#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hraC b _ (by decide) (by decide)) (fun b => Q791.Ctx.exec_cbz_z' _ _ _ rfl (by
        rw [r20 b, hz]; rfl)) ?_
    exact fin0C hH hErr H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ => rfl) (hT.x30 H) (fun b => rfl)
      (by show (T false).pc + 0x14#64 = (T true).pc + 0x14#64; rw [hpc, hpc])) hMs hR
      (fun b => by show (T b).pc + 0x14#64 = _; rw [hpc b]; rfl)
  have hnz : len64 p.tag.2 ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [len64, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x1005758#64 0x4758 (.cbz .W64 false (.gpr 20#5) 0x14#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_cbz_nz' _ _ _ rfl (by
      rw [r20 b]; exact hnz)) ?_
  -- mov x0, x21
  refine stepA_q806x 0x100575c#64 0x475c (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 21#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov w1, wzr
  refine stepA_q806x 0x1005760#64 0x4760 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov x2, x20
  refine stepA_q806x 0x1005764#64 0x4764 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 20#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- bl memset
  refine stepA_q806x 0x1005768#64 0x4768 (.bl 0x8098#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x8098#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  have e30 : ∀ b, (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = 0x100576c#64 := fun b => by
    rw [hpc b]; rfl
  refine reach_setW hH hErr hM H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i h1 h2 => by
      simp only [rd_write_q806x, lo_ne h1 (d := 0#5) (by decide), lo_ne h1 (d := 1#5) (by decide),
        lo_ne h1 (d := 2#5) (by decide), (show i ≠ 30#5 by rintro rfl; simp at h2), if_false])
    (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (by simp only [hpc]))
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 0x8098#64 = _; rw [hpc b]; rfl)
    (ret := 0x100576c#64)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    site_setC2 (by decide) (dst := p.tag.1) (n := p.tag.2) (by simp [scatterShape])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, r21 b])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, r20 b])
    (fun T' hT' hpc' => fin0C hH hErr H hT' hMs hR hpc')

set_option maxHeartbeats 4000000 in
/-- 0x1005744: the output `memset` (unless `in_len` is zero), then `fail2C`. -/
theorem failC (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (scatterShape p) s B 144 M R w T)
    (hMs : ∀ b, SlotsC (s b) B (M b)) (hR : RC p s R)
    (hpc : ∀ b, (T b).pc = 0x1005744#64) :
    Reach k s T (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have hob : p.out.1.toNat + p.inp.2 ≤ 2 ^ 48 :=
    H.lt48 (x := (p.out.1, p.inp.2)) (mem_allW_outs (by simp [scatterShape]))
  have r23 : ∀ b, (T b).regs.read 23#5 = len64 p.inp.2 := fun b =>
    (hT.keep b _ (by decide) (by decide)).trans (hR.r23 b)
  have r22 : ∀ b, (T b).regs.read 22#5 = p.out.1 := fun b =>
    (hT.keep b _ (by decide) (by decide)).trans (hR.r22 b)
  by_cases hz : p.inp.2 = 0
  · refine stepA_q806x 0x1005744#64 0x4744 (.cbz .W64 false (.gpr 23#5) 0x14#64)
      (fun _ t => { t with pc := t.pc + 0x14#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hraC b _ (by decide) (by decide)) (fun b => Q791.Ctx.exec_cbz_z' _ _ _ rfl (by
        rw [r23 b, hz]; rfl)) ?_
    exact fail2C hH hErr hM H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ => rfl) (hT.x30 H) (fun b => rfl)
      (by show (T false).pc + 0x14#64 = (T true).pc + 0x14#64; rw [hpc, hpc])) hMs hR
      (fun b => by show (T b).pc + 0x14#64 = _; rw [hpc b]; rfl)
  have hnz : len64 p.inp.2 ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [len64, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x1005744#64 0x4744 (.cbz .W64 false (.gpr 23#5) 0x14#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_cbz_nz' _ _ _ rfl (by
      rw [r23 b]; exact hnz)) ?_
  -- mov x0, x22
  refine stepA_q806x 0x1005748#64 0x4748 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 22#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov w1, wzr
  refine stepA_q806x 0x100574c#64 0x474c (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov x2, x23
  refine stepA_q806x 0x1005750#64 0x4750 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 23#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- bl memset
  refine stepA_q806x 0x1005754#64 0x4754 (.bl 0x80ac#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x80ac#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  have e30 : ∀ b, (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = 0x1005758#64 := fun b => by
    rw [hpc b]; rfl
  refine reach_setW hH hErr hM H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i h1 h2 => by
      simp only [rd_write_q806x, lo_ne h1 (d := 0#5) (by decide), lo_ne h1 (d := 1#5) (by decide),
        lo_ne h1 (d := 2#5) (by decide), (show i ≠ 30#5 by rintro rfl; simp at h2), if_false])
    (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (by simp only [hpc]))
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 0x80ac#64 = _; rw [hpc b]; rfl)
    (ret := 0x1005758#64)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    site_setC1 (by decide) (dst := p.out.1) (n := p.inp.2)
    (show (p.out.1, p.inp.2) ∈ (scatterShape p).outs by simp [scatterShape])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, r22 b])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, r23 b])
    (fun T' hT' hpc' => fail2C hH hErr hM H hT' hMs hR hpc')

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWSTail
/-!
# q798 `EVP_AEAD_CTX_seal`: after the inner calls (0x1005490-0x10054d4)

```
1005490 cbz w0, 10054a8           ; sealv failed
1005494 ldr x8, [x19]
1005498 mov w0, #1
100549c add x8, x8, x22           ; *out_len += in_len
10054a0 str x8, [x19]
10054a4 b 10054c4
10054a8 cbz x20, 10054bc          ; the cleanup: max_out_len == 0
10054ac mov x0, x21
10054b0 mov w1, wzr
10054b4 mov x2, x20
10054b8 bl memset                 ; memset(out, 0, max_out_len)
10054bc mov w0, wzr
10054c0 str xzr, [x19]            ; *out_len = 0
10054c4 ldp x20, x19, [sp, #0x60]
10054c8 ldp x22, x21, [sp, #0x50]
10054cc ldp x29, x30, [sp, #0x40]
10054d0 add sp, sp, #0x70
10054d4 ret
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem readLe_write64_self (m : Memory) (a v : BitVec 64) :
    readLe (m.write64 a v) a 8 = v.toNat := by
  rw [← readLe_read64, read64_write64_same]

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWCAfter
/-!
# q798 `EVP_AEAD_CTX_seal_scatter`: the status of `sealv` and the success path (0x100572c-0x1005740)

`succC`: `*out_tag_len += extra_in_len`, `w0 = 1`, then the epilogue; the bound
`*out_tag_len <= max_out_tag_len` from sealv's `*out_tag_len <= max_out_tag_len - extra_in_len`.
`afterC`: the branch on sealv's status.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64}
  {w : Live × List (BitVec 32)}

set_option maxHeartbeats 4000000 in
/-- 0x1005494: the success path. -/
theorem succC (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (scatterShape p) s B 144 M R w T)
    (hMs : ∀ b, SlotsC (s b) B (M b)) (hR : RC p s R)
    (hpc : ∀ b, (T b).pc = 0x1005730#64) (hle : p.extra.2 ≤ p.tag.2)
    (hb : ∀ b, readLe (T b).mem p.cell 8 ≤ p.tag.2 - p.extra.2) :
    Reach k s T (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have hcI := H.cellInSet
  have hob : p.tag.1.toNat + p.tag.2 ≤ 2 ^ 48 := H.lt48 (mem_allW_outs (by simp [scatterShape]))
  have r19 : ∀ b, (T b).regs.read 19#5 = p.cell := fun b =>
    (hT.keep b _ (by decide) (by decide)).trans (hR.r19 b)
  have r24 : ∀ b, (T b).regs.read 24#5 = len64 p.extra.2 := fun b =>
    (hT.keep b _ (by decide) (by decide)).trans (hR.r24 b)
  have hrw : ∀ b, RwN (T b).mem p.cell 8 := fun b i hi => hT.rwOut hH H b H.cellMem (hcI i hi)
  -- ldr x8, [x19]
  refine stepLdr 0x1005730#64 0x4730 .W64 .X64 8#5 (.Offset (.gpr 19#5) 0#64) p.cell
    (fun b => (T b).mem.read64 p.cell) (by rfl) rfl (by omega) (by omega) rfl hT.good hpc
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), r19 b, BitVec.add_zero]) hrw
    (fun b => by simp only [ldVal, Mem.readSized]) ?_
  -- mov w0, #1
  refine stepA_q806x 0x1005734#64 0x4734 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- add x8, x8, x24
  refine stepA_q806x 0x1005738#64 0x4738 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 24#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 8#5 + t.regs.read 24#5),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- str x8, [x19]
  refine stepStr_q806x 0x100573c#64 0x473c .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0#64) p.cell
    (fun b => (T b).mem.read64 p.cell + len64 p.extra.2)
    (by rfl) rfl (by omega) (by omega) (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
    hrw (fun b => ?_) ?_
  · rw [ea_reg (by rfl) 0#64]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [r19 b, BitVec.add_zero]
  · simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
    rw [r24 b]
  refine reach_named fun T2 hT2 => ?_
  have hc2 : WHc HInv EInv env p (scatterShape p) s B 144 M R w T2 := by
    refine WHc.st hH hErr H hT (v := fun b => (T b).mem.read64 p.cell + len64 p.extra.2)
      (by rw [hT.cell64 H]) (fun b => by subst hT2; rfl) (fun b => by subst hT2; rfl)
      (fun b => by subst hT2; rfl) (fun b => by subst hT2; rfl) (fun b => by subst hT2; rfl)
      (fun b => by subst hT2; rfl) (fun b => by subst hT2; rfl) (fun b => by subst hT2; rfl)
      (fun b => by subst hT2; rfl) (fun b i h1 h2 => ?_) ?_ (fun b => ?_) (by subst hT2; rfl)
    · subst hT2
      simp only [rd_write_q806x, lo_ne h1 (d := 8#5) (by decide), lo_ne h1 (d := 0#5) (by decide),
        if_false]
    · subst hT2
      simp only [rd_write_q806x, show (30#5 : BitVec 5) ≠ 8#5 by decide,
        show (30#5 : BitVec 5) ≠ 0#5 by decide, if_false]
      exact hT.x30 H
    · subst hT2
      simp only [rd_write_q806x, show (31#5 : BitVec 5) ≠ 8#5 by decide,
        show (31#5 : BitVec 5) ≠ 0#5 by decide, if_false]
  have t0 : ∀ b, (T2 b).regs.read 0#5 = (0x0001#16).zeroExtend 64 := fun b => by
    subst hT2
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have tm : ∀ b, (T2 b).mem = (T b).mem.write64 p.cell ((T b).mem.read64 p.cell + len64 p.extra.2) :=
    fun b => by subst hT2; rfl
  -- b 0x10054c4
  refine stepA_q806x 0x1005740#64 0x4740 (.b 0x34#64) (fun _ t => { t with pc := t.pc + 0x34#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hc2.good
    (fun b => by subst hT2; rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_b _ _) ?_
  refine epiC hH hErr H (WHc.step hH hErr H hc2 (fun b => hc2.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i _ _ => rfl) (hc2.x30 H) (fun b => rfl)
    (by show (T2 false).pc + 0x34#64 = (T2 true).pc + 0x34#64; subst hT2; rfl)) hMs hR.keep
    (fun b => by show (T2 b).pc + 0x34#64 = _; subst hT2; rfl) (fun b => t0 b) (fun _ b => ?_)
  show readLe (T2 b).mem p.cell 8 ≤ p.tag.2
  rw [tm b, readLe_write64_self]
  have h1 := hb b
  have hl : ((T b).mem.read64 p.cell).toNat = readLe (T b).mem p.cell 8 := readLe_read64 _ _
  rw [BitVec.toNat_add, len64, BitVec.toNat_ofNat, hl, Nat.mod_eq_of_lt (a := p.extra.2) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxHeartbeats 4000000 in
/-- 0x1005490: sealv's status. -/
theorem afterC (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (scatterShape p) s B 144 M R w T)
    (hMs : ∀ b, SlotsC (s b) B (M b)) (hR : RC p s R)
    (hpc : ∀ b, (T b).pc = 0x100572c#64) (hle : p.extra.2 ≤ p.tag.2)
    (h0 : (T false).regs.read 0#5 = (T true).regs.read 0#5)
    (hb : ∀ b, retInt (T b) ≠ 0#32 → readLe (T b).mem p.cell 8 ≤ p.tag.2 - p.extra.2) :
    Reach k s T (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  refine stepA_q806x 0x100572c#64 0x472c (.cbz .W32 false (.gpr 0#5) 0x18#64)
    (fun _ t => { t with pc := if (t.regs.read 0#5).setWidth 32 = 0#32 then
      t.pc + 0x18#64 else t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_cbz32' _ _ _ rfl) ?_
  have hrb : ∀ b, (T b).regs.read 0#5 = (T false).regs.read 0#5 := by
    intro b; cases b
    · rfl
    · exact h0.symm
  by_cases hz : ((T false).regs.read 0#5).setWidth 32 = 0#32
  · have e : ∀ b, (if ((T b).regs.read 0#5).setWidth 32 = 0#32 then
        (T b).pc + 0x18#64 else (T b).pc + 4#64) = 0x1005744#64 := fun b => by
      rw [hrb b, if_pos hz, hpc b]; rfl
    exact failC hH hErr hM H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ => rfl) (hT.x30 H) (fun b => rfl) (by simp only [e])) hMs hR e
  · have e : ∀ b, (if ((T b).regs.read 0#5).setWidth 32 = 0#32 then
        (T b).pc + 0x18#64 else (T b).pc + 4#64) = 0x1005730#64 := fun b => by
      rw [hrb b, if_neg hz, hpc b]; rfl
    refine succC hH hErr H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ => rfl) (hT.x30 H) (fun b => rfl) (by simp only [e])) hMs hR e hle
      (fun b => hb b ?_)
    unfold retInt
    rw [show (T b).regs.read 0 = (T b).regs.read 0#5 from rfl, hrb b]
    exact hz

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWCPro
/-!
# q798 `EVP_AEAD_CTX_seal_scatter`: the prologue (0x1005688-0x10056c0)

```
1005688 sub sp, sp, #0x90
100568c stp x29, x30, [sp, #0x50]
1005690 add x29, sp, #0x50
1005694 mov x8, x6                ; nonce_len
1005698 stp x24, x23, [sp, #0x60]
100569c ldr x24, [x29, #0x50]     ; extra_in_len
10056a0 ldr x23, [x29, #0x40]     ; in_len
10056a4 stp x22, x21, [sp, #0x70]
10056a8 mov x6, x5                ; nonce
10056ac mov x21, x2               ; out_tag
10056b0 stp x20, x19, [sp, #0x80]
10056b4 mov x20, x4               ; max_out_tag_len
10056b8 mov x19, x3               ; out_tag_len
10056bc mov x22, x1               ; out
10056c0 subs x5, x4, x24          ; max_out_tag_len - extra_in_len
10056c4 b.hs 10056e8
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

/-- The stack arguments after frame writes: readable, unchanged. -/
theorem WHyp.stkRC (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B)
    (b : Bool) {W : Memory} (w : Wrote (InRange B 144) (s b).mem W) (o : Nat) (ho : o + 8 ≤ 40) :
    W.canRead (B + BitVec.ofNat 64 (144 + o)) 8 = true ∧
      W.read64 (B + BitVec.ofNat 64 (144 + o)) = (s b).mem.read64 (B + BitVec.ofNat 64 (144 + o)) := by
  have h48 := H.h48
  have hin : ∀ i, i < 8 → InRange (B + BitVec.ofNat 64 144) 40
      (B + BitVec.ofNat 64 (144 + o) + BitVec.ofNat 64 i) := by
    intro i hi
    unfold InRange
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of_q806x _ _ (by omega),
      toNat_add_of_q806x _ _ (by omega)]; omega
  refine ⟨canRead_r fun i hi => ?_, read64_congr (P := fun a => ¬ InRange B 144 a)
    (fun a ha => w.rd a ha) _ (fun i hi => (H.stkArgC b (hin i hi)).2.1)⟩
  exact isReadable_congr ⟨w.perm _, w.vm _⟩ (H.stkArgC b (hin i hi)).1

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- The prologue: from the entry to `GC` at 0x10056c4. -/
theorem prologueC (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B)
    (hpc : ∀ b, (s b).pc = 0x1005688#64)
    (hcont : ∀ X, GC p s B X → (∀ b, (X b).pc = 0x10056c4#64) →
      (∀ b, (X b).regs.read 5#5 = len64 p.tag.2 - len64 p.extra.2) →
      (∀ b, (X b).pstate = (AddWithCarry64 (len64 p.tag.2) (~~~(len64 p.extra.2)) true).snd) →
      Reach k s X Q) :
    Reach k s s Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hg : Good s := fun b => ⟨code_of_loaded_q806x (H.il b), H.run b, H.dit b⟩
  have hA : ∀ x, InRange B 144 x → ¬ InImage x := H.frameImg
  have g1 : ∀ b (W : Memory), Wrote (InRange B 144) (s b).mem W → Code W :=
    fun b W w => code_wrote_q806x (hg b).1 w hA
  have al : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ H.al
  have w0 : ∀ b, Wrote (InRange B 144) (s b).mem (s b).mem := fun b => Wrote.refl_q806x _ _
  have ins := H.inF
  have rw' := H.rwF
  have sa := H.stackArgsC
  -- sub sp, sp, #0x90
  refine stepA_q806x 0x1005688#64 0x4688 (.addSubImm .W64 .SUB .sp .sp 0x090#12 false)
    (fun _ t => { t with sp := B, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hg hpc
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by show B.toNat ≤ (s b).sp.toNat; rw [H.spn b]; omega)
  · rw [exec_subsp, H.sp b, show (0x090#12).zeroExtend 64 = BitVec.ofNat 64 144 from rfl,
      BitVec.add_sub_cancel]
  -- stp x29, x30, [sp, #0x50]
  refine stepStp_q806x 0x100568c#64 0x468c (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x50#64)
    (B + BitVec.ofNat 64 80) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) hg
    (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 88 8 (by omega))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64_q806x ((s b).regs.read 29#5) (ins 80 8 (by omega))
    (rw' b 80 8 (by omega))).then64_q806x ((s b).regs.read 30#5) (ins 88 8 (by omega))
    (rw' b 88 8 (by omega))
  -- add x29, sp, #0x50
  refine stepA_q806x 0x1005690#64 0x4690 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x050#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (B + 80#64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x100568c#64 + 4#64 : BitVec 64) = 0x1005690#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => by
      rw [exec_addfromsp_q806x _ _ _ rfl]; rfl) ?_
  -- mov x8, x6
  refine stepA_q806x 0x1005694#64 0x4694 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 8#5 (t.regs.read 6#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x100568c#64 + 4#64 + 4#64 : BitVec 64) = 0x1005694#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- stp x24, x23, [sp, #0x60]
  refine stepStp_q806x 0x1005698#64 0x4698 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x60#64)
    (B + BitVec.ofNat 64 96) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x100568c#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005698#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => (w1 b).rwN_q806x (rw' b 96 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN_q806x (rw' b 104 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64_q806x ((s b).regs.read 24#5) (ins 96 8 (by omega))
    (rw' b 96 8 (by omega))).then64_q806x ((s b).regs.read 23#5) (ins 104 8 (by omega))
    (rw' b 104 8 (by omega))
  -- ldr x24, [x29, #0x50]
  refine stepLdrR 0x100569c#64 0x469c .W64 .X64 24#5 (.Offset (.gpr 29#5) 0x50#64)
    (B + BitVec.ofNat 64 160) (fun _ => len64 p.extra.2) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg (by rfl)]
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      rw [BitVec.add_assoc]; rfl)
    (fun b => (H.stkRC b (w2 b) 16 (by omega)).1)
    (fun b => by
      simp only [ldVal, Mem.readSized]
      exact (H.stkRC b (w2 b) 16 (by omega)).2.trans (sa b).2.2.1) ?_
  -- ldr x23, [x29, #0x40]
  refine stepLdrR 0x10056a0#64 0x46a0 .W64 .X64 23#5 (.Offset (.gpr 29#5) 0x40#64)
    (B + BitVec.ofNat 64 144) (fun _ => len64 p.inp.2) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg (by rfl)]
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      rw [BitVec.add_assoc]; rfl)
    (fun b => (H.stkRC b (w2 b) 0 (by omega)).1)
    (fun b => by
      simp only [ldVal, Mem.readSized]
      exact (H.stkRC b (w2 b) 0 (by omega)).2.trans (sa b).1) ?_
  -- stp x22, x21, [sp, #0x70]
  refine stepStp_q806x 0x10056a4#64 0x46a4 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x70#64)
    (B + BitVec.ofNat 64 112) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => (w2 b).rwN_q806x (rw' b 112 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN_q806x (rw' b 120 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64_q806x ((s b).regs.read 22#5) (ins 112 8 (by omega))
    (rw' b 112 8 (by omega))).then64_q806x ((s b).regs.read 21#5) (ins 120 8 (by omega))
    (rw' b 120 8 (by omega))
  -- mov x6, x5
  refine stepA_q806x 0x10056a8#64 0x46a8 (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 5#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 6#5 (t.regs.read 5#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10056a4#64 + 4#64 : BitVec 64) = 0x10056a8#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x21, x2
  refine stepA_q806x 0x10056ac#64 0x46ac (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10056a4#64 + 4#64 + 4#64 : BitVec 64) = 0x10056ac#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- stp x20, x19, [sp, #0x80]
  refine stepStp_q806x 0x10056b0#64 0x46b0 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x80#64)
    (B + BitVec.ofNat 64 128) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10056a4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x10056b0#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => (w3 b).rwN_q806x (rw' b 128 8 (by omega)))
    (fun b => by rw [nf8]; exact (w3 b).rwN_q806x (rw' b 136 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64_q806x ((s b).regs.read 20#5) (ins 128 8 (by omega))
    (rw' b 128 8 (by omega))).then64_q806x ((s b).regs.read 19#5) (ins 136 8 (by omega))
    (rw' b 136 8 (by omega))
  -- mov x20, x4
  refine stepA_q806x 0x10056b4#64 0x46b4 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 4#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 (t.regs.read 4#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10056b0#64 + 4#64 : BitVec 64) = 0x10056b4#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x19, x3
  refine stepA_q806x 0x10056b8#64 0x46b8 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10056b0#64 + 4#64 + 4#64 : BitVec 64) = 0x10056b8#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x22, x1
  refine stepA_q806x 0x10056bc#64 0x46bc (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x10056b0#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x10056bc#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- subs x5, x4, x24
  refine stepA_q806x 0x10056c0#64 0x46c0 (.addSubShift .W64 .SUBS (.gpr 5#5) (.gpr 4#5) (.gpr 24#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 5#5 (t.regs.read 4#5 - t.regs.read 24#5),
      pstate := (AddWithCarry64 (t.regs.read 4#5) (~~~(t.regs.read 24#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by
      show (0x10056b0#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x10056c0#64; decide)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_subsr' _ _ _ _ rfl rfl rfl) ?_
  have ra := H.argsC
  refine hcont _ ⟨⟨fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩, fun b => rfl, w4,
      fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => ?_⟩,
    fun b => ?_, ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b i h1 h2 => ?_⟩,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
    (fun b => by
      show (0x10056b0#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x10056c4#64; decide)
    (fun b => ?_) (fun b => ?_)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [r64w64, read64_write64_same]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · have n : ∀ d : BitVec 5, (d.toNat < 25 ∨ d.toNat = 29) → i ≠ d := by
      rintro d hd rfl; omega
    simp only [rd_write_q806x, n 29#5 (by decide), n 5#5 (by decide), n 6#5 (by decide),
      n 8#5 (by decide), n 19#5 (by decide), n 20#5 (by decide), n 21#5 (by decide),
      n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide), ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.2.2.2.2
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [(ra b).2.2.2.2.1]
  · show (AddWithCarry64 _ _ true).snd = _
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [(ra b).2.2.2.2.1]

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWSPro
/-!
# q798 `EVP_AEAD_CTX_seal`: the prologue (0x1005408-0x1005430) and the `BUFFER_TOO_SMALL` error

```
1005408 sub sp, sp, #0x70
100540c stp x22, x21, [sp, #0x50]
1005410 mov x22, x7               ; in_len
1005414 mov x7, x5                ; nonce_len
1005418 stp x20, x19, [sp, #0x60]
100541c mov x20, x3               ; max_out_len
1005420 mov x19, x2               ; out_len
1005424 mov x21, x1               ; out
1005428 subs x5, x3, x22          ; max_out_len - in_len
100542c stp x29, x30, [sp, #0x40]
1005430 add x29, sp, #0x40
1005434 b.hs 1005458              ; max_out_len >= in_len: the call
1005438 adrp x3, 0x1000000
100543c add x3, x3, #0x280
1005440 mov w0, #0x1e
1005444 mov w1, wzr
1005448 mov w2, #0x67
100544c mov w4, #0x8e
1005450 bl ERR_put_error          ; ErrOk.put, lib 30, reason 103
1005454 b 10054a8                 ; the cleanup
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem cond_csB (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).snd = decide (y.toNat ≤ x.toNat) := by
  show (AddWithCarry64 x (~~~y) true).2.c = _
  rw [addWC_c]

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWCErr
/-!
# q798 `EVP_AEAD_CTX_seal_scatter`: the length check (0x10056c4) and the `BUFFER_TOO_SMALL` error

`errC`: 0x10056c8-0x10056e4, `ERR_put_error(30, 0, 103, file, 184)` then the cleanup.
`branchC`: `b.hs` on `max_out_tag_len - extra_in_len`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

set_option maxHeartbeats 4000000 in
/-- 0x10056c8: `ERR_put_error(30, 0, 103, ...)`, then the cleanup. -/
theorem errC (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {X : Bool → State}
    (hX : GC p s B X) (hpc : ∀ b, (X b).pc = 0x10056c8#64) :
    Reach k s X (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have hG := hX.g
  refine stepA_q806x 0x10056c8#64 0x46c8 (.adr true (.gpr 3#5) 0xffffffffffffb000#64)
    (fun _ t => { t with regs := t.regs.write 3#5 0x1000000#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
    (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_adrp _ _ _ 0x10056c8#64 _ rfl (hpc b) (by decide)) ?_
  refine stepA_q806x 0x10056cc#64 0x46cc (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 3#5 + BitVec.zeroExtend 64 (0x280#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x10056d0#64 0x46d0 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x10056d4#64 0x46d4 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA_q806x 0x10056d8#64 0x46d8 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0067#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0067#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x10056dc#64 0x46dc (.moveWide .W32 .MOVZ (.gpr 4#5) 0x00b8#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x00b8#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x10056e0#64 0x46e0 (.bl 0xfffffffffffff858#64)
    (fun _ t => { t with
      regs := t.regs.write 30#5 (t.pc + 4#64),
      pc := t.pc + 0xfffffffffffff858#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U hU => ?_
  have uM : ∀ b, (U b).mem = (X b).mem := fun b => by subst hU; rfl
  have uG : WG s B 144 U := hG.step (fun b => by subst hU; exact hG.good b)
    (fun b => by rw [uM b]; exact Wrote.refl_q806x _ _) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (fun b => by subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
  have uLo : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 30#5 →
      (U b).regs.read i = (X b).regs.read i := by
    intro b i h5 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    subst hU; dsimp only
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, h30, ↓reduceIte]
  refine reach_putW hH hErr H uG (fun b => by subst hU; dsimp only; rw [hpc b]; rfl)
    (ret := 0x10056e4#64) (fun b => by subst hU; dsimp only; rw [rd_same, hpc b]; rfl)
    site_putC (by decide) (reason := 103) (by decide)
    (fun b => by subst hU; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by subst hU; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun i hi => ?_) (fun b i h5 h30 h29 => ?_) (fun T w hT hpcT => ?_)
  · subst hU; dsimp only
    have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4) with
        h | h | h | h | h
      · left; bv_omega
      · right; left; bv_omega
      · right; right; left; bv_omega
      · right; right; right; left; bv_omega
      · right; right; right; right; bv_omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · have e31 : i = 31#5 := by
      have := i.isLt
      have : i.toNat ≠ 30 := fun e => h30 (by bv_omega)
      bv_omega
    rw [uLo b i h5 h30, e31, hG.r31 b]
  -- after the put: b 0x1005744
  refine stepA_q806x 0x10056e4#64 0x46e4 (.b 0x60#64) (fun _ t => { t with pc := t.pc + 0x60#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpcT
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  refine failC hH hErr hM H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i _ _ => rfl) (hT.x30 H) (fun b => rfl)
    (by show (T false).pc + 0x60#64 = (T true).pc + 0x60#64; rw [hpcT, hpcT]))
    (fun b => by rw [uM b]; exact hX.slot b) (hX.rs.congr fun b i h1 h2 => ?_)
    (fun b => by show (T b).pc + 0x60#64 = _; rw [hpcT b]; rfl)
  exact uLo b i (by omega) (by rintro rfl; simp at h2)

set_option maxHeartbeats 4000000 in
/-- 0x10056c4: `b.hs` on `max_out_tag_len - extra_in_len`. -/
theorem branchC (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {X : Bool → State}
    (hX : GC p s B X) (hpc : ∀ b, (X b).pc = 0x10056c4#64)
    (h5 : ∀ b, (X b).regs.read 5#5 = len64 p.tag.2 - len64 p.extra.2)
    (hfl : ∀ b, (X b).pstate = (AddWithCarry64 (len64 p.tag.2) (~~~(len64 p.extra.2)) true).snd)
    (hcall : ∀ Y : Bool → State, GC p s B Y → (∀ b, (Y b).pc = 0x10056e8#64) →
      (∀ b, (Y b).regs.read 5#5 = len64 (p.tag.2 - p.extra.2)) → p.extra.2 ≤ p.tag.2 →
      Reach k s Y (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s)) :
    Reach k s X (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have hob : p.tag.1.toNat + p.tag.2 ≤ 2 ^ 48 := H.lt48 (mem_allW_outs (by simp [scatterShape]))
  have hib : p.extra.1.toNat + p.extra.2 ≤ 2 ^ 48 := H.lt48 (mem_allW_ins (by simp [scatterShape]))
  have eo : (len64 p.tag.2).toNat = p.tag.2 := by
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ei : (len64 p.extra.2).toNat = p.extra.2 := by
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hG := hX.g
  by_cases hle : p.extra.2 ≤ p.tag.2
  · refine stepA_q806x 0x10056c4#64 0x46c4 (.bCond .CS 0x24#64) (fun _ t => { t with pc := t.pc + 0x24#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
      (fun b => H.hraC b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hfl b, cond_csB, eo, ei]; simp [hle])) ?_
    refine hcall _ ⟨hG.step (fun b => hG.good b) (fun b => Wrote.refl_q806x _ _) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl),
      hX.slot, hX.rs, hX.r0, hX.r6, hX.r7, hX.r8, hX.r29, hX.r30⟩
      (fun b => by show (X b).pc + 0x24#64 = _; rw [hpc b]; rfl) (fun b => ?_) hle
    show (X b).regs.read 5#5 = _
    rw [h5 b]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, eo, ei]; exact hle), eo, ei, len64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  · refine stepA_q806x 0x10056c4#64 0x46c4 (.bCond .CS 0x24#64) (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
      (fun b => H.hraC b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hfl b, cond_csB, eo, ei]; simp [hle])) ?_
    exact errC hH hErr hM H ⟨hG.step (fun b => hG.good b) (fun b => Wrote.refl_q806x _ _) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl),
      hX.slot, hX.rs, hX.r0, hX.r6, hX.r7, hX.r8, hX.r29, hX.r30⟩
      (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWSAt
/-!
# q798 `EVP_AEAD_CTX_seal`: at the `bl EVP_AEAD_CTX_sealv` (0x100548c)

The frame at the call (`callMemS`): `[B]` `&aadvec = B+24`, `[B+8]` 1, `[B+24]` `{ad, ad_len}`,
`[B+40]` `{out, in, in_len}`. `sealv`'s parameter `sealP`: one `iovec` `(out, in, in_len)`, one
`aadvec` `ad`, the tag `(out + in_len, max_out_len - in_len)`; its secrets `sealSecS` (the caller's,
`x8`-`x29`, the stack below the entry `sp` except the words written for the call).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem inRange_split {B a : BitVec 64} (o n : Nat) (hB : B.toNat + 112 < 2 ^ 64) (ho : o ≤ 112)
    (h : InRange (B + BitVec.ofNat 64 o) n a) : B.toNat + o ≤ a.toNat ∧ a.toNat < B.toNat + o + n := by
  unfold InRange at h; rw [toNat_add_of_q806x _ _ (by omega)] at h; exact h

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWCAt
/-!
# q798 `EVP_AEAD_CTX_seal_scatter`: at the `bl EVP_AEAD_CTX_sealv` (0x1005728)

The frame at the call (`callMemC`): `[B]` `&aadvec = B+16`, `[B+8]` 1, `[B+16]` `{ad, ad_len}`,
`[B+32]` `{out, in, in_len}`, `[B+56]` `{out_tag, extra_in, extra_in_len}`. `sealv`'s parameter
`scatP`: the `iovec`s `scatIov` (the second only if `extra_in_len != 0`), one `aadvec` `ad`, the tag
`(out_tag + extra_in_len, max_out_tag_len - extra_in_len)`; its secrets `scatSec` (the caller's,
`x8`-`x29`, the stack below the entry `sp` except the 80 bytes written for the call).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem scatIov_len (p : ApiArgs) : (scatIov p).length ≤ 2 := by
  unfold scatIov; split <;> simp

theorem mem_scatIov {p : ApiArgs} {v : Iovec} (h : v ∈ scatIov p) :
    v = (p.out.1, p.inp.1, p.inp.2) ∨ v = (p.tag.1, p.extra.1, p.extra.2) := by
  unfold scatIov at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact Or.inl h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h

theorem scatP_ins {p : ApiArgs} {B : BitVec 64} {x : Buf}
    (h : x ∈ (sealvShape (scatP p B)).ins) :
    x = p.nonce ∨ x = p.ad ∨ x = (p.inp.1, p.inp.2) ∨ x = (p.extra.1, p.extra.2) := by
  simp only [sealvShape, scatP, sealvArgs, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at h
  rcases h with (h | h) | ⟨v, hv, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases mem_scatIov hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem scatP_outs {p : ApiArgs} {B : BitVec 64} {x : Buf}
    (h : x ∈ (sealvShape (scatP p B)).outs) :
    x = (p.out.1, p.inp.2) ∨ x = (p.tag.1, p.extra.2) ∨
      x = (p.tag.1 + len64 p.extra.2, p.tag.2 - p.extra.2) := by
  simp only [sealvShape, scatP, sealvArgs, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at h
  rcases h with ⟨v, hv, rfl⟩ | h
  · rcases mem_scatIov hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr h)

theorem scatP_arrays {p : ApiArgs} {B : BitVec 64} {x : Buf}
    (h : x ∈ (sealvShape (scatP p B)).arrays) :
    x = (B + BitVec.ofNat 64 32, 24 * (scatIov p).length) ∨ x = (B + BitVec.ofNat 64 16, 16) := by
  simpa [sealvShape, scatP, sealvArgs, vecArrays] using h

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

set_option maxHeartbeats 8000000 in
/-- The call. -/
theorem atCallC (hk : KernelOk k) (hH : HeapOk (kernelProgram k) HInv)
    (hErr : ErrOk (kernelProgram k) HInv EInv) (hS : GlueSealOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {X U : Bool → State}
    (hX : GC p s B X) (hle : p.extra.2 ≤ p.tag.2) (ug : Good U)
    (uM : ∀ b, (U b).mem = callMemC (X b).mem p B) (uS : ∀ b, (U b).sp = B)
    (uos : ∀ b, (U b).os = (X b).os) (utp : ∀ b, (U b).tpidrEl0 = (X b).tpidrEl0)
    (uv : ∀ b, (U b).vregs = (X b).vregs) (uf : ∀ b, (U b).fpsr = (X b).fpsr)
    (ue : ∀ b, (U b).exclFails = (X b).exclFails)
    (uR : ∀ b (i : BitVec 5), 11 ≤ i.toNat → i ≠ 30#5 → (U b).regs.read i = (X b).regs.read i)
    (ua : ∀ b, (U b).regs.read 0#5 = p.q ∧ (U b).regs.read 1#5 = B + BitVec.ofNat 64 32 ∧
      (U b).regs.read 2#5 = len64 (scatIov p).length ∧
      (U b).regs.read 3#5 = p.tag.1 + len64 p.extra.2 ∧
      (U b).regs.read 4#5 = p.cell ∧ (U b).regs.read 5#5 = len64 (p.tag.2 - p.extra.2) ∧
      (U b).regs.read 6#5 = p.nonce.1 ∧ (U b).regs.read 7#5 = len64 p.nonce.2)
    (u30 : ∀ b, (U b).regs.read 30#5 = 0x100572c#64) (upc : ∀ b, (U b).pc = ctxSealvAddr) :
    Reach k s U (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have h48 := H.h48
  have hlo := H.lo
  have hB : B.toNat + 144 < 2 ^ 64 := by omega
  have hob : p.out.1.toNat + p.inp.2 ≤ 2 ^ 48 :=
    H.lt48 (x := (p.out.1, p.inp.2)) (mem_allW_outs (by simp [scatterShape]))
  have htb : p.tag.1.toNat + p.tag.2 ≤ 2 ^ 48 := H.lt48 (mem_allW_outs (by simp [scatterShape]))
  have hib : p.inp.1.toNat + p.inp.2 ≤ 2 ^ 48 :=
    H.lt48 (x := p.inp) (mem_allW_ins (by simp [scatterShape]))
  have heb : p.extra.1.toNat + p.extra.2 ≤ 2 ^ 48 :=
    H.lt48 (x := p.extra) (mem_allW_ins (by simp [scatterShape]))
  have hd : p.ad.1.toNat + p.ad.2 ≤ 2 ^ 48 := H.lt48 (x := p.ad) (mem_allW_ins (by simp [scatterShape]))
  have hn : p.nonce.1.toNat + p.nonce.2 ≤ 2 ^ 48 :=
    H.lt48 (x := p.nonce) (mem_allW_ins (by simp [scatterShape]))
  have hc : p.cell.toNat + 8 ≤ 2 ^ 48 := H.lt48 H.cellAll
  have eo : (p.tag.1 + len64 p.extra.2).toNat = p.tag.1.toNat + p.extra.2 := by
    rw [BitVec.toNat_add, len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := p.extra.2) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have bo : ∀ o, o ≤ 144 → (B + BitVec.ofNat 64 o).toNat = B.toNat + o := fun o ho =>
    toNat_add_of_q806x _ _ (by omega)
  have hlen := scatIov_len p
  -- the frame writes
  have rwX : ∀ b o, o + 8 ≤ 144 → RwN (X b).mem (B + BitVec.ofNat 64 o) 8 := fun b o ho =>
    (hX.g.mem b).rwN_q806x (H.rwF b o 8 ho)
  have wX : ∀ b, Wrote (InRange B 144) (X b).mem (U b).mem := fun b => by
    rw [uM b]
    exact ((((((((((Wrote.refl_q806x _ _).then64_q806x _ (H.inF 32 8 (by omega)) (rwX b 32 (by omega))).then64_q806x _
      (H.inF 40 8 (by omega)) (rwX b 40 (by omega))).then64_q806x _ (H.inF 56 8 (by omega))
      (rwX b 56 (by omega))).then64_q806x _ (H.inF 64 8 (by omega)) (rwX b 64 (by omega))).then64_q806x _
      (H.inF 48 8 (by omega)) (rwX b 48 (by omega))).then64_q806x _ (H.inF 72 8 (by omega))
      (rwX b 72 (by omega))).then64_q806x _ (H.inF 16 8 (by omega)) (rwX b 16 (by omega))).then64_q806x _
      (H.inF 24 8 (by omega)) (rwX b 24 (by omega))).then64_q806x _ (H.inF 0 8 (by omega))
      (rwX b 0 (by omega))).then64_q806x _ (H.inF 8 8 (by omega)) (rwX b 8 (by omega))
  have hG : WG s B 144 U := WG.step hX.g ug wX (fun b => (uS b).trans (hX.g.sp b).symm) uos utp uv
    uf ue (fun b => uR b _ (by decide) (by decide))
  have wU : ∀ b, Wrote (InRange B 144) (s b).mem (U b).mem := hG.mem
  -- reads of the frame at the call
  have rU : ∀ b, (U b).mem.read64 (B + BitVec.ofNat 64 32) = p.out.1 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 40) = p.inp.1 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 48) = len64 p.inp.2 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 56) = p.tag.1 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 64) = p.extra.1 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 72) = len64 p.extra.2 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 16) = p.ad.1 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 24) = len64 p.ad.2 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 0) = B + BitVec.ofNat 64 16 ∧
      (U b).mem.read64 (B + BitVec.ofNat 64 8) = 1#64 := fun b => by
    rw [uM b]; unfold callMemC
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [r64w64, read64_write64_same]
  have hslot : ∀ b, SlotsC (s b) B (U b).mem := fun b => by
    have h := hX.slot b
    unfold SlotsC at h ⊢
    rw [uM b]; unfold callMemC
    simp (disch := omega) only [r64w64]
    exact h
  have hRC : RC p s (fun b i => (U b).regs.read i) :=
    hX.rs.congr fun b i h1 h2 => uR b i (by omega) (by rintro rfl; simp at h2)
  -- the caller's aliasing facts
  have hsub : ∀ {x y : Buf}, (∀ a, InBuf x a → InBuf y a) → ∀ {z : Buf}, BufDisjoint y z →
      BufDisjoint x z := fun hs _ h a hx hz => h a (hs a hx) hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpwS, halS, _⟩ := H.A false
  have hal : ∀ (j : Nat) (hj : j < (scatterShape p).outs.length) (k : Nat)
      (hk : k < (scatterShape p).ins.length), BufDisjoint ((scatterShape p).outs[j]'hj)
        ((scatterShape p).ins[k]'hk) ∨ ((j, k) ∈ (scatterShape p).inplace ∧
          ((scatterShape p).outs[j]'hj).1 = ((scatterShape p).ins[k]'hk).1) := halS
  have dOT : BufDisjoint (p.out.1, p.inp.2) p.tag := by
    have : List.Pairwise BufDisjoint [(p.out.1, p.inp.2), p.tag] := hpwS
    exact List.pairwise_pair.1 this
  have dis : ∀ j k (hj : j < 2) (hk : k < 4), (j, k) ≠ (0, 1) →
      BufDisjoint ((scatterShape p).outs[j]'(by simpa [scatterShape] using hj))
        ((scatterShape p).ins[k]'(by simpa [scatterShape] using hk)) := by
    intro j k hj hk hne
    rcases hal j (by simpa [scatterShape] using hj) k (by simpa [scatterShape] using hk) with
      h | ⟨h, -⟩
    · exact h
    · simp [scatterShape] at h; obtain ⟨rfl, rfl⟩ := h; exact absurd rfl hne
  have dN : BufDisjoint (p.out.1, p.inp.2) p.nonce := dis 0 0 (by omega) (by omega) (by decide)
  have dE : BufDisjoint (p.out.1, p.inp.2) p.extra := dis 0 2 (by omega) (by omega) (by decide)
  have dA : BufDisjoint (p.out.1, p.inp.2) p.ad := dis 0 3 (by omega) (by omega) (by decide)
  have tN : BufDisjoint p.tag p.nonce := dis 1 0 (by omega) (by omega) (by decide)
  have tI : BufDisjoint p.tag p.inp := dis 1 1 (by omega) (by omega) (by decide)
  have tE : BufDisjoint p.tag p.extra := dis 1 2 (by omega) (by omega) (by decide)
  have tA : BufDisjoint p.tag p.ad := dis 1 3 (by omega) (by omega) (by decide)
  have dI : BufDisjoint (p.out.1, p.inp.2) p.inp ∨ p.out.1 = p.inp.1 := by
    rcases hal 0 (by simp [scatterShape]) 1 (by simp [scatterShape]) with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hT1 : ∀ a, InBuf (p.tag.1, p.extra.2) a → InBuf p.tag a := fun a ha => by
    unfold InBuf InRange at ha ⊢; dsimp only at ha; omega
  have hT2 : ∀ a, InBuf (p.tag.1 + len64 p.extra.2, p.tag.2 - p.extra.2) a → InBuf p.tag a :=
    fun a ha => by unfold InBuf InRange at ha ⊢; dsimp only at ha; rw [eo] at ha; omega
  have dTT : BufDisjoint (p.tag.1, p.extra.2) (p.tag.1 + len64 p.extra.2, p.tag.2 - p.extra.2) :=
    fun a h1 h2 => by unfold InBuf InRange at h1 h2; dsimp only at h1 h2; rw [eo] at h2; omega
  -- an output of `sealv` is the first `iovec`'s or inside the tag
  have houtC : ∀ x ∈ (sealvShape (scatP p B)).outs,
      x = (p.out.1, p.inp.2) ∨ ∀ a, InBuf x a → InBuf p.tag a := by
    intro x hx
    rcases scatP_outs hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hT1
    · exact Or.inr hT2
  have hpre : ∀ b, ApiPre HInv EInv env (scatP p B) (sealvShapeL (scatP p B)) (U b) := fun b => by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := ua b
    obtain ⟨-, -, -, -, -, -, -, -, r0, r8⟩ := rU b
    refine preW hH hErr H b (wU b) (uS b) ((uos b).trans (hX.g.os b)) ((utp b).trans (hX.g.tp b))
      _ _ _ _ _ _ (fun i hi => ?_) (by rw [← r0, BitVec.add_zero]) r8 (fun x hx => ?_)
      (fun x hx a ha => ?_) (fun x hx a ha => ?_) (fun x hx a ha => ?_) ?_ ?_ (fun a ha => ha.1)
      (fun x hx a ha hS => ?_) (fun a ha hS => hS.2 (by unfold InRange at ha ⊢; omega))
      (fun i hi hS => by have := hS.1; omega) (fun hS => H.x30 (by
          rcases hS.2 with h | h
          · exact absurd h (by decide)
          · exact h))
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact a0
      · exact a1
      · exact a2
      · exact a3
      · exact a4
      · exact a5
      · exact a6
      · exact a7
    · -- bounds
      have hx' : x ∈ (sealvShape (scatP p B)).ins ∨ x ∈ (sealvShape (scatP p B)).outs ∨
          x = (p.cell, 8) ∨ x ∈ (sealvShape (scatP p B)).arrays := by
        have hx2 : x ∈ (sealvShape (scatP p B)).all := hx
        unfold Shape.all at hx2
        simp only [List.mem_append, or_assoc] at hx2
        rcases hx2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right; left
          simpa [sealvShape, scatP, sealvArgs, cellBuf] using h
        · exact Or.inr (Or.inr (Or.inr h))
      rcases hx' with h | h | rfl | h
      · rcases scatP_ins h with rfl | rfl | rfl | rfl
        · exact hn
        · exact hd
        · exact hib
        · exact heb
      · rcases scatP_outs h with rfl | rfl | rfl
        · exact hob
        · dsimp only; omega
        · dsimp only; rw [eo]; omega
      · exact hc
      · rcases scatP_arrays h with rfl | rfl
        · dsimp only; rw [bo 32 (by omega)]; omega
        · dsimp only; rw [bo 16 (by omega)]; omega
    · -- inputs
      rcases scatP_ins hx with rfl | rfl | rfl | rfl
      · exact ⟨_, by simp [scatterShape], ha⟩
      · exact ⟨_, by simp [scatterShape], ha⟩
      · exact ⟨p.inp, by simp [scatterShape], ha⟩
      · exact ⟨p.extra, by simp [scatterShape], ha⟩
    · -- outputs
      rcases houtC x hx with rfl | h
      · exact ⟨_, by simp [scatterShape], ha⟩
      · exact ⟨_, by simp [scatterShape], h a ha⟩
    · -- arrays
      rcases scatP_arrays hx with rfl | rfl
      · have := inRange_split 32 _ (by omega) (by omega) ha; omega
      · have := inRange_split 16 16 (by omega) (by omega) ha; omega
    · -- outputs pairwise disjoint
      show List.Pairwise BufDisjoint ((scatIov p).map Iovec.outBuf ++
        [(p.tag.1 + len64 p.extra.2, p.tag.2 - p.extra.2)])
      unfold scatIov
      split
      · refine List.pairwise_pair.2 (hsub (fun a h => h) (z := _) ?_)
        exact fun a h1 h2 => dOT a h1 (hT2 a h2)
      · simp only [List.map_cons, List.map_nil, Iovec.outBuf, List.cons_append, List.nil_append]
        refine List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_pair.2 dTT⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact fun a h1 h2 => dOT a h1 (hT1 a h2)
        · exact fun a h1 h2 => dOT a h1 (hT2 a h2)
    · -- in place
      intro j hj k hk
      have hin : (0, 2) ∈ iovInplace (scatP p B) := by
        unfold iovInplace
        simp only [List.mem_map, List.mem_range]
        refine ⟨0, ?_, rfl⟩
        show 0 < (scatIov p).length
        unfold scatIov; split <;> simp
      by_cases hz : p.extra.2 = 0
      · have e : scatIov p = [(p.out.1, p.inp.1, p.inp.2)] := if_pos hz
        have hj2 : j < 2 := by simpa [sealvShape, scatP, sealvArgs, e] using hj
        have hk3 : k < 3 := by simpa [sealvShape, scatP, sealvArgs, e] using hk
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]; exact dN
        · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]; exact dA
        · rcases dI with h | h
          · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
              Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
              List.getElem_cons_succ]; exact h
          · right; refine ⟨hin, ?_⟩
            simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
              Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
              List.getElem_cons_succ]; exact h
        · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]; exact hsub hT2 tN
        · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]; exact hsub hT2 tA
        · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]; exact hsub hT2 tI
      · have e : scatIov p = [(p.out.1, p.inp.1, p.inp.2), (p.tag.1, p.extra.1, p.extra.2)] :=
          if_neg hz
        have hj2 : j < 3 := by simpa [sealvShape, scatP, sealvArgs, e] using hj
        have hk3 : k < 4 := by simpa [sealvShape, scatP, sealvArgs, e] using hk
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]; exact dN
        · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]; exact dA
        · rcases dI with h | h
          · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
              Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
              List.getElem_cons_succ]; exact h
          · right; refine ⟨hin, ?_⟩
            simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
              Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
              List.getElem_cons_succ]; exact h
        · left; simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]; exact dE
        all_goals left
        all_goals simp only [sealvShape, scatP, sealvArgs, e, List.map_cons, List.map_nil,
            Iovec.outBuf, Iovec.inBuf, List.cons_append, List.nil_append, List.getElem_cons_zero,
            List.getElem_cons_succ]
        · exact hsub hT1 tN
        · exact hsub hT1 tA
        · exact hsub hT1 tI
        · exact hsub hT1 tE
        · exact hsub hT2 tN
        · exact hsub hT2 tA
        · exact hsub hT2 tI
        · exact hsub hT2 tE
    · -- arrays not secret
      apply hS.2
      rcases scatP_arrays hx with rfl | rfl
      · have := inRange_split 32 _ (by omega) (by omega) ha; unfold InRange; omega
      · have := inRange_split 16 16 (by omega) (by omega) ha; unfold InRange; omega
  have hlow : LowEq (scatP p B).sec (U false) (U true) := by
    refine WG.low H hG (S := scatSec p B) (fun i hi => ?_) (fun i h => h) (fun i h => h) trivial
      (fun a hF h => ⟨Or.inl h, fun h80 => hF ?_⟩) (fun a ha hF => ?_)
      (by rw [upc, upc])
    · by_cases h8 : i.toNat < 8
      · obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := ua false
        obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := ua true
        rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨
          i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7) with e | e | e | e | e | e | e | e
        · have : i = 0#5 := by bv_omega
          subst this; rw [a0, b0]
        · have : i = 1#5 := by bv_omega
          subst this; rw [a1, b1]
        · have : i = 2#5 := by bv_omega
          subst this; rw [a2, b2]
        · have : i = 3#5 := by bv_omega
          subst this; rw [a3, b3]
        · have : i = 4#5 := by bv_omega
          subst this; rw [a4, b4]
        · have : i = 5#5 := by bv_omega
          subst this; rw [a5, b5]
        · have : i = 6#5 := by bv_omega
          subst this; rw [a6, b6]
        · have : i = 7#5 := by bv_omega
          subst this; rw [a7, b7]
      · have hs : ¬ p.sec.regs i := fun h => hi ⟨by omega, Or.inr h⟩
        have h30 : 30 ≤ i.toNat := by
          rcases Nat.lt_or_ge i.toNat 30 with h | h
          · exact absurd ⟨by omega, Or.inl (by omega)⟩ hi
          · exact h
        have hlt := i.isLt
        rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
        · have : i = 30#5 := by bv_omega
          subst this; rw [u30, u30]
        · have : i = 31#5 := by bv_omega
          subst this
          rw [uR false _ (by decide) (by decide), uR true _ (by decide) (by decide), hX.g.r31,
            hX.g.r31]
          exact H.low.1 _ hs
    · unfold InRange at h80 ⊢; omega
    · have hfr := H.frame hF
      have hin : InRange B 80 a := by
        by_cases h1 : InRange B 80 a
        · exact h1
        · exact absurd ⟨Or.inr hfr, h1⟩ ha
      rw [uM false, uM true]; unfold callMemC
      refine agree_w64 (agree_w64 (agree_w64 (agree_w64 (agree_w64 (agree_w64 (agree_w64
        (agree_w64 (agree_w64 (agree_w64
        (fun a (h : False) => h.elim) _ _ (by rw [bo 32 (by omega)]; omega)) _ _
        (by rw [bo 40 (by omega)]; omega)) _ _ (by rw [bo 56 (by omega)]; omega)) _ _
        (by rw [bo 64 (by omega)]; omega)) _ _ (by rw [bo 48 (by omega)]; omega)) _ _
        (by rw [bo 72 (by omega)]; omega)) _ _ (by rw [bo 16 (by omega)]; omega)) _ _
        (by rw [bo 24 (by omega)]; omega)) _ _ (by rw [bo 0 (by omega)]; omega)) _ _
        (by rw [bo 8 (by omega)]; omega) a ?_
      simp only [InRange, bo 32 (by omega), bo 40 (by omega), bo 56 (by omega), bo 64 (by omega),
        bo 48 (by omega), bo 72 (by omega), bo 16 (by omega), bo 24 (by omega), bo 0 (by omega),
        bo 8 (by omega), false_or] at hin ⊢
      omega
  have hiov : ∀ b, IovecsAt (U b).mem (scatP p B).iovAt (scatP p B).iov := fun b => by
    obtain ⟨r32, r40, r48, r56, r64, r72, -, -, -, -⟩ := rU b
    show IovecsAt (U b).mem (B + BitVec.ofNat 64 32) (scatIov p)
    have c0 : readLe (U b).mem (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 (24 * 0)) 8 =
          p.out.1.toNat ∧
        readLe (U b).mem (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 (24 * 0 + 8)) 8 =
          p.inp.1.toNat ∧
        readLe (U b).mem (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 (24 * 0 + 16)) 8 = p.inp.2 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← readLe_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
        show ((U b).mem.read64 (B + BitVec.ofNat 64 32)).toNat = _
        rw [r32]
      · rw [← readLe_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
        show ((U b).mem.read64 (B + BitVec.ofNat 64 40)).toNat = _
        rw [r40]
      · rw [← readLe_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
        show ((U b).mem.read64 (B + BitVec.ofNat 64 48)).toNat = p.inp.2
        rw [r48, len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have c1 : readLe (U b).mem (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 (24 * 1)) 8 =
          p.tag.1.toNat ∧
        readLe (U b).mem (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 (24 * 1 + 8)) 8 =
          p.extra.1.toNat ∧
        readLe (U b).mem (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 (24 * 1 + 16)) 8 =
          p.extra.2 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← readLe_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
        show ((U b).mem.read64 (B + BitVec.ofNat 64 56)).toNat = _
        rw [r56]
      · rw [← readLe_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
        show ((U b).mem.read64 (B + BitVec.ofNat 64 64)).toNat = _
        rw [r64]
      · rw [← readLe_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
        show ((U b).mem.read64 (B + BitVec.ofNat 64 72)).toNat = p.extra.2
        rw [r72, len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold scatIov
    split
    · intro i hi
      have : i = 0 := by simpa using hi
      subst this
      exact c0
    · intro i hi
      have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl
      · exact c0
      · exact c1
  have hadv : ∀ b, IvecsAt (U b).mem (scatP p B).advAt (scatP p B).adv := fun b => by
    obtain ⟨-, -, -, -, -, -, r16, r24, -, -⟩ := rU b
    intro i hi
    have : i = 0 := by simpa [scatP, sealvArgs] using hi
    subst this
    dsimp only [scatP, sealvArgs]
    refine ⟨?_, ?_⟩
    · rw [← readLe_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
      show ((U b).mem.read64 (B + BitVec.ofNat 64 16)).toNat = _
      rw [r16]; rfl
    · rw [← readLe_read64, BitVec.add_assoc, ← BitVec.ofNat_add]
      show ((U b).mem.read64 (B + BitVec.ofNat 64 24)).toNat = p.ad.2
      rw [r24, len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine reach_sealvW hk hH hErr hS hM H hG upc u30 site_sealvC (by decide) (scatP p B) rfl rfl rfl
    rfl rfl rfl rfl rfl rfl
    (fun a ⟨x, hx, ha⟩ => by
      rcases houtC x hx with rfl | h
      · exact ⟨_, by simp [scatterShape], ha⟩
      · exact ⟨_, by simp [scatterShape], h a ha⟩)
    (fun i h => h.2.elim Or.inr Or.inl) (fun i h => Or.inl h)
    (fun a h => h.1) (fun h => absurd h.1 (by decide))
    (fun b => ⟨hpre b, H.obj, H.z, hiov b, hadv b, ctxW hH H b (wU b) _ rfl rfl rfl rfl⟩) hlow
    (fun T w hT hpc h0 hb => afterC hH hErr hM H hT hslot hRC hpc hle h0 hb)

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWCCall
/-!
# q798 `EVP_AEAD_CTX_seal_scatter`: the call setup (0x10056e8-0x1005728)

```
10056e8 ldr x9, [x29, #0x48]      ; extra_in (stack argument)
10056ec cmp x24, #0               ; extra_in_len == 0 ?
10056f0 stp x22, x7, [sp, #0x20]  ; iovec[0] {out, in, ...}
10056f4 add x1, sp, #0x20         ; &iovec
10056f8 add x3, x21, x24          ; out_tag + extra_in_len
10056fc mov x4, x19
1005700 stp x21, x9, [sp, #0x38]  ; iovec[1] {out_tag, extra_in, ...}
1005704 ldp x9, x10, [x29, #0x58] ; ad, ad_len (stack arguments)
1005708 mov x7, x8
100570c str x23, [sp, #0x30]      ; iovec[0].len
1005710 str x24, [sp, #0x48]      ; iovec[1].len
1005714 stp x9, x10, [sp, #0x10]  ; aadvec {ad, ad_len}
1005718 mov w9, #1
100571c add x10, sp, #0x10        ; &aadvec
1005720 cinc x2, x9, ne           ; num_iovec: 1 or 2
1005724 stp x10, x9, [sp]         ; sealv's stack arguments
1005728 bl EVP_AEAD_CTX_sealv
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem exec_csinc (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSINC (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with
          regs := s.regs.write d
            (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m + 1#64),
          pc := s.pc + 4#64 } := by
  simp only [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, ↓reduceIte]

theorem cond_eq0 (x : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~((0x000#12 : BitVec 12).zeroExtend 64)) true).snd =
      decide (x = 0#64) := by
  show (AddWithCarry64 _ _ true).2.z = _
  rw [addWC_z]; rfl

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x10056e8: the call of `sealv`, then its status. -/
theorem callC (hk : KernelOk k) (hH : HeapOk (kernelProgram k) HInv)
    (hErr : ErrOk (kernelProgram k) HInv EInv) (hS : GlueSealOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B) {X : Bool → State}
    (hX : GC p s B X) (hpc : ∀ b, (X b).pc = 0x10056e8#64)
    (h5 : ∀ b, (X b).regs.read 5#5 = len64 (p.tag.2 - p.extra.2)) (hle : p.extra.2 ≤ p.tag.2) :
    Reach k s X (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) := by
  have h48 := H.h48
  have hlo := H.lo
  have hG := hX.g
  have hal := H.al
  have hA : ∀ x, InRange B 144 x → ¬ InImage x := H.frameImg
  have g1 : ∀ b (W : Memory), Wrote (InRange B 144) (X b).mem W → Code W :=
    fun b W w => code_wrote_q806x (hG.good b).1 w hA
  have rwX : ∀ b o, o + 8 ≤ 144 → RwN (X b).mem (B + BitVec.ofNat 64 o) 8 := fun b o ho =>
    (hG.mem b).rwN_q806x (H.rwF b o 8 ho)
  have ins := H.inF
  have sa := H.stackArgsC
  have heb : p.extra.1.toNat + p.extra.2 ≤ 2 ^ 48 :=
    H.lt48 (x := p.extra) (mem_allW_ins (by simp [scatterShape]))
  -- ldr x9, [x29, #0x48]
  refine stepLdrR 0x10056e8#64 0x46e8 .W64 .X64 9#5 (.Offset (.gpr 29#5) 0x48#64)
    (B + BitVec.ofNat 64 152) (fun _ => p.extra.1) (by rfl) rfl (by omega) (by omega) rfl
    hG.good hpc (fun b => H.hraC b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), hX.r29 b, BitVec.add_assoc]; rfl)
    (fun b => (H.stkRC b (hG.mem b) 8 (by omega)).1)
    (fun b => by
      simp only [ldVal, Mem.readSized]
      exact (H.stkRC b (hG.mem b) 8 (by omega)).2.trans (sa b).2.1) ?_
  -- cmp x24, #0
  refine stepA_q806x 0x10056ec#64 0x46ec (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 0x000#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 24#5) (~~~((0x000#12 : BitVec 12).zeroExtend 64))
        true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- stp x22, x7, [sp, #0x20]
  refine stepStp_q806x 0x10056f0#64 0x46f0 (.gpr 22#5) (.gpr 7#5) (.Offset .sp 0x20#64)
    (B + BitVec.ofNat 64 32) (fun _ => p.out.1) (fun _ => p.inp.1)
    (by rfl) rfl (by omega) (by omega) (fun b => hG.good b) (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0x20#64) (fun b => ea_sp (hG.sp b) 0x20#64)
    (fun b => rwX b 32 (by omega)) (fun b => by rw [nf8]; exact rwX b 40 (by omega))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
      exact hX.rs.r22 b)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
      exact hX.r7 b) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((Wrote.refl_q806x (InRange B 144) (X b).mem).then64_q806x p.out.1 (ins 32 8 (by omega))
    (rwX b 32 (by omega))).then64_q806x p.inp.1 (ins 40 8 (by omega)) (rwX b 40 (by omega))
  have gd1 : ∀ b, Code (((X b).mem.write64 (B + BitVec.ofNat 64 32) p.out.1).write64
      (B + BitVec.ofNat 64 40) p.inp.1) := fun b => g1 b _ (w1 b)
  -- add x1, sp, #0x20
  refine stepA_q806x 0x10056f4#64 0x46f4 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x020#12 false)
    (fun _ t => { t with
      regs := t.regs.write 1#5 (t.sp + (0x020#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- add x3, x21, x24
  refine stepA_q806x 0x10056f8#64 0x46f8 (.addSubShift .W64 .ADD (.gpr 3#5) (.gpr 21#5) (.gpr 24#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 21#5 + t.regs.read 24#5),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- mov x4, x19
  refine stepA_q806x 0x10056fc#64 0x46fc (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 4#5 (t.regs.read 19#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- stp x21, x9, [sp, #0x38]
  refine stepStp_q806x 0x1005700#64 0x4700 (.gpr 21#5) (.gpr 9#5) (.Offset .sp 0x38#64)
    (B + BitVec.ofNat 64 56) (fun _ => p.tag.1) (fun _ => p.extra.1)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨gd1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0x38#64) (fun b => ea_sp (hG.sp b) 0x38#64)
    (fun b => (w1 b).rwN_q806x (rwX b 56 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN_q806x (rwX b 64 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
      exact hX.rs.r21 b)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64_q806x p.tag.1 (ins 56 8 (by omega))
    (rwX b 56 (by omega))).then64_q806x p.extra.1 (ins 64 8 (by omega)) (rwX b 64 (by omega))
  -- ldp x9, x10, [x29, #0x58]
  have e8 : B + BitVec.ofNat 64 168 + 8#64 = B + BitVec.ofNat 64 176 := nf8 _ _
  refine stepLdpR 0x1005704#64 0x4704 9#5 10#5 (.Offset (.gpr 29#5) 0x58#64) (B + BitVec.ofNat 64 168)
    (fun _ => p.ad.1) (fun _ => len64 p.ad.2) (by rfl) rfl (by omega) (by omega) rfl rfl
    (fun b => ⟨g1 b _ (w2 b), (hG.good b).2.1, (hG.good b).2.2⟩) (fun b => rfl)
    (fun b => H.hraC b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg (by rfl)]
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      rw [hX.r29 b, BitVec.add_assoc]; rfl)
    (fun b => (H.stkRC b ((hG.mem b).trans (w2 b)) 24 (by omega)).1)
    (fun b => by rw [e8]; exact (H.stkRC b ((hG.mem b).trans (w2 b)) 32 (by omega)).1)
    (fun b => (H.stkRC b ((hG.mem b).trans (w2 b)) 24 (by omega)).2.trans (sa b).2.2.2.1)
    (fun b => by
      rw [e8]; exact (H.stkRC b ((hG.mem b).trans (w2 b)) 32 (by omega)).2.trans (sa b).2.2.2.2) ?_
  -- mov x7, x8
  refine stepA_q806x 0x1005708#64 0x4708 (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 8#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 7#5 (t.regs.read 8#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- str x23, [sp, #0x30]
  refine stepStr_q806x 0x100570c#64 0x470c .X64 (.gpr 23#5) (.Offset .sp 0x30#64)
    (B + BitVec.ofNat 64 48) (fun _ => len64 p.inp.2)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w2 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0x30#64) (fun b => ea_sp (hG.sp b) 0x30#64)
    (fun b => (w2 b).rwN_q806x (rwX b 48 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
      exact hX.rs.r23 b) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64_q806x (len64 p.inp.2) (ins 48 8 (by omega)) (rwX b 48 (by omega))
  -- str x24, [sp, #0x48]
  refine stepStr_q806x 0x1005710#64 0x4710 .X64 (.gpr 24#5) (.Offset .sp 0x48#64)
    (B + BitVec.ofNat 64 72) (fun _ => len64 p.extra.2)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w3 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0x48#64) (fun b => ea_sp (hG.sp b) 0x48#64)
    (fun b => (w3 b).rwN_q806x (rwX b 72 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
      exact hX.rs.r24 b) ?_
  dsimp only [Mem.writeSized]
  have w4 := fun b => (w3 b).then64_q806x (len64 p.extra.2) (ins 72 8 (by omega)) (rwX b 72 (by omega))
  -- stp x9, x10, [sp, #0x10]
  refine stepStp_q806x 0x1005714#64 0x4714 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x10#64)
    (B + BitVec.ofNat 64 16) (fun _ => p.ad.1) (fun _ => len64 p.ad.2)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w4 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0x10#64) (fun b => ea_sp (hG.sp b) 0x10#64)
    (fun b => (w4 b).rwN_q806x (rwX b 16 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN_q806x (rwX b 24 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64_q806x p.ad.1 (ins 16 8 (by omega))
    (rwX b 16 (by omega))).then64_q806x (len64 p.ad.2) (ins 24 8 (by omega)) (rwX b 24 (by omega))
  -- mov w9, #1
  refine stepA_q806x 0x1005718#64 0x4718 (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 9#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- add x10, sp, #0x10
  refine stepA_q806x 0x100571c#64 0x471c (.addSubImm .W64 .ADD (.gpr 10#5) .sp 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.sp + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- cinc x2, x9, ne
  refine stepA_q806x 0x1005720#64 0x4720 (.condSelect .W64 .CSINC (.gpr 2#5) (.gpr 9#5) (.gpr 9#5) .EQ)
    (fun _ t => { t with
      regs := t.regs.write 2#5
        (if ConditionHolds .EQ t.pstate then t.regs.read 9#5 else t.regs.read 9#5 + 1#64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => exec_csinc _ _ _ _ _ rfl rfl rfl) ?_
  -- stp x10, x9, [sp]
  refine stepStp_q806x 0x1005724#64 0x4724 (.gpr 10#5) (.gpr 9#5) (.Offset .sp 0#64)
    (B + BitVec.ofNat 64 0) (fun _ => B + BitVec.ofNat 64 16) (fun _ => 1#64)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w5 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide))
    (fun b => chk_sp (hG.sp b) hal 0#64) (fun b => ea_sp (hG.sp b) 0#64)
    (fun b => (w5 b).rwN_q806x (rwX b 0 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN_q806x (rwX b 8 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
      rw [hG.sp b]; rfl)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64_q806x (B + BitVec.ofNat 64 16) (ins 0 8 (by omega))
    (rwX b 0 (by omega))).then64_q806x 1#64 (ins 8 8 (by omega)) (rwX b 8 (by omega))
  -- bl EVP_AEAD_CTX_sealv
  refine stepA_q806x 0x1005728#64 0x4728 (.bl 0xfffffffffffffdb0#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xfffffffffffffdb0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w6 b), (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun b => rfl) (fun b => H.hraC b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U hU => ?_
  refine atCallC hk hH hErr hS hM H hX hle (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b i h1 h2 => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_)
  · subst hU; exact ⟨g1 b _ (w6 b), (hG.good b).2.1, (hG.good b).2.2⟩
  · subst hU; rfl
  · subst hU; exact hG.sp b
  · subst hU; rfl
  · subst hU; rfl
  · subst hU; rfl
  · subst hU; rfl
  · subst hU; rfl
  · subst hU
    have n : ∀ d : BitVec 5, d.toNat < 11 → i ≠ d := by rintro d hd rfl; omega
    simp only [rd_write_q806x, h2, n 1#5 (by decide), n 2#5 (by decide), n 3#5 (by decide),
      n 4#5 (by decide), n 7#5 (by decide), n 9#5 (by decide),
      n 10#5 (by decide), ↓reduceIte]
  · subst hU
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    refine ⟨hX.r0 b, ?_, ?_, ?_, hX.rs.r19 b, h5 b, hX.r6 b, hX.r8 b⟩
    · rw [hG.sp b]; rfl
    · rw [hX.rs.r24 b, cond_eq0]
      unfold scatIov
      by_cases hz : p.extra.2 = 0
      · have : len64 p.extra.2 = 0#64 := by rw [hz]; rfl
        simp only [this, decide_true, ↓reduceIte, hz]; rfl
      · have : ¬ len64 p.extra.2 = 0#64 := by
          intro e
          have := congrArg BitVec.toNat e
          simp only [len64, BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          exact hz (by simpa using this)
        simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, hz]; rfl
    · rw [hX.rs.r21 b, hX.rs.r24 b]
  · subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · subst hU
    show (0x1005724#64 + 4#64 + 0xfffffffffffffdb0#64 : BitVec 64) = ctxSealvAddr
    decide

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWC
/-!
# q798 `EVP_AEAD_CTX_seal_scatter` (M16 `CtxOk.sealScatter`)

`ctx_sealScatter`: the statement of the stub `Q791.Ctx.ctx_sealScatter` (`Solutions/Q791/CtxBP.lean`),
verbatim. The run: the prologue (`SealWCPro`), the `max_out_tag_len < extra_in_len` error (`SealWCErr`),
the call of `EVP_AEAD_CTX_sealv` (`SealWCCall`, `SealWCAt`, through `Q798.Sealv.ctx_sealvL`), its
status, the success and failure paths and the epilogue (`SealWCAfter`, `SealWCTail`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

/-- The whole function, from the entry. -/
theorem scatter_run {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (scatterShape p) ctxSealScatterAddr 144 s B)
    (hpc : ∀ b, (s b).pc = 0x1005688#64) :
    Reach k s s (WFinQ HInv EInv env p (scatterShape p) p.tag.2 s) :=
  prologueC H hpc fun _ hX hpcX h5 hfl =>
    branchC hH hErr hM H hX hpcX h5 hfl fun _ hY hpcY h5Y hle =>
      callC hk hH hErr hS hM H hY hpcY h5Y hle

/-- `CtxOk.sealScatter`. -/
theorem ctx_sealScatter_q806x_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k)) :
    ∀ env, CtCallOut (kernelProgram k) ctxSealScatterAddr
    (fun p s => ApiPre HInv EInv env p (scatterShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (scatterShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (scatterShape p) [] w s₀ s ∧ CtxKept Q791.Ctx.CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      (retInt s ≠ 0#32 → readLe s.mem p.cell 8 ≤ p.tag.2))
:= by
  intro env
  refine Q789.ctCallOut_of_nruns k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ := pair_facts (Pre := fun s => EnvOk s ∧
    s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxSealScatterAddr ∧
    (ApiPre HInv EInv env p (scatterShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)) h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply nruns_of_reach
  have hstk : StackOk p.stackLo ctxStackNeed s₁ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ :=
      (hpre false).2.2.2.2.1
    exact h
  have hs1 := hstk.1
  have hs2 := hstk.2.1
  unfold ctxStackNeed at hs1
  have hB : (s₁.sp - 144#64).toNat = s₁.sp.toNat - 144 := sub_toNat (by
    show 144 ≤ s₁.sp.toNat; omega)
  have hal : s₁.sp.toNat % 16 = 0 := (hpre false).2.2.1
  refine scatter_run (B := s₁.sp - 144#64) hk hH hErr hS hM ⟨fun b => (hpre b).2.2.2.2.1,
    (hpre false).2.2.2.2.2.1, (hpre false).2.2.2.2.2.2.1, fun b => (hpre b).2.2.2.2.2.2.2,
    fun b => (hpre b).1, fun b => (hpre b).2.1, hrun, hil, fun b => ?_, by rw [hB]; omega,
    by omega, by omega, by rw [hB]; omega, by rw [hB]; omega, fun b => (hpre b).2.2.2.1, hlow,
    rfl, rfl⟩ hpc
  rw [show (BitVec.ofNat 64 144 : BitVec 64) = 144#64 from rfl, BitVec.sub_add_cancel]
  cases b
  · rfl
  · exact hlow.2.2.2.2.2.2.2.1.symm

end Q798.SealW
end

theorem solution : type_of% @Q798.SealW.ctx_sealScatter_q806x_oai := @Q798.SealW.ctx_sealScatter_q806x_oai
