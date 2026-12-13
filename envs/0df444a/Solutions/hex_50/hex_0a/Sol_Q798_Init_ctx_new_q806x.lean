-- Prove2me | solution 1 for Q798.Init.ctx_new_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:02.55522+00:00
-- url     : https://prove2.me/submissions/e800c662-a4a1-432d-b9ff-dae22c76f485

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
import Theorems.hex_f1.hex_26.Thm_Q789_stepStpPre_q806x
import Theorems.hex_e7.hex_08.Thm_Q789_stepStr_q806x
import Theorems.hex_51.hex_36.Thm_Q791_Ctx_exec_movr0_q806x
import Theorems.hex_59.hex_e4.Thm_Q798_Init_new_args_q806x
import Theorems.hex_e6.hex_cf.Thm_Q798_Init_new_pro_q806x
import Theorems.hex_07.hex_3a.Thm_Q798_Init_returnSites_ctxNew_q806x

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

theorem envKept_trans {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) :
    EnvKept s₀ s₂ :=
  ⟨by rw [h₂.1, h₁.1], fun a ha => ⟨by rw [(h₂.2.1 a ha).1, (h₁.2.1 a ha).1],
    by rw [(h₂.2.1 a ha).2, (h₁.2.1 a ha).2]⟩, fun a ha => by rw [h₂.2.2 a ha, h₁.2.2 a ha]⟩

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

theorem add_ofNat_ne (a : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : i ≠ j) : a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro e
  have e' := (BitVec.add_right_inj a).mp e
  have := congrArg BitVec.toNat e'
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact h this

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

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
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

/-- `ldp x_d1, x_d2, [sp], #off`. -/
theorem stepLdpPost (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hr1 : ∀ b, RwN (S b).mem sp 8) (hr2 : ∀ b, RwN (S b).mem (sp + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 sp = v1 b) (hv2 : ∀ b, (S b).mem.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hup : ∀ b, (sp + off).toNat ≤ (s₀ b).sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead sp 8, .memRead (sp + 8#64) 8]
    (fun b s => { s with
      regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), sp := sp + off,
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
    (fun b _ => hup b)
  · have e : evalAddrMode (S b) (.PostIndex .sp off) = (sp, some (.sp, sp + off)) := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · have e : (evalAddrMode (S b) (.PostIndex .sp off)).1 = sp := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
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

theorem exec_nop (s : State) : execInstPure .nop s = { s with pc := s.pc + 4#64 } := rfl

theorem exec_adr (s : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) s
      = { s with regs := s.regs.write d (s.pc + off), pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd]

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

end Q789.SealErr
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

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxObjW
/-!
# M16: runs that also write the context object, and tail calls

`GWO p sh s₀`: the write set of an API function that may write its context object (stack below
the entry `sp`, outputs, cells, and `CtxObj p.q`). `apiPost_quietO` is `Q789.apiPost_quiet` for
it. `reach_tail`: a tail call (`b f` with the entry `sp` and `x30`) whose callee meets a
`CtCallOut` contract ends the caller's run at the callee's stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

theorem gwo_facts (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {a : BitVec 64} (ha : GWO p sh s₀ a) :
    (env.others a ∨ InLive p.L a) ∧ ¬ InLive p.O a ∧ ¬ InImage a := by
  rcases ha with hg | hc
  · exact gw_facts hH hpre hg
  obtain ⟨_, e, he, heO, hine⟩ := hobj
  have hlive := hH.live _ _ _ _ _ _ _ hpre.1
  have hae := (hlive.2 e he).2 a (hine a hc)
  refine ⟨Or.inr ⟨e, he, hine a hc⟩, ?_, hae.2.2⟩
  rintro ⟨f, hf, hinf⟩
  have hne : e ≠ f := fun h => heO (h ▸ hf)
  rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h | h
  · exact h a (hine a hc) hinf
  · exact h a hinf (hine a hc)

theorem heapCallFp_of_gwo {a : BitVec 64} (ha : GWO p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact heapCallFp_of_gw h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-- Own steps and leaf calls that write the stack, the outputs, the cells and the object. -/
theorem apiPost_quietO (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) {s : State}
    (hq : Quiet (GWO p sh s₀) s₀ s) (hret : AbiReturn s₀ s) :
    ApiPost HInv EInv env p sh [] ([], p.Q) s₀ s ∧ EnvKept s₀ s := by
  have hq' := hq
  obtain ⟨hmf, hpk, hos, htp⟩ := hq'
  have hHI := hpre.1
  have hEI := hpre.2.1
  have hF := fun {a} (h : GWO p sh s₀ a) => gwo_facts hH hpre hobj h
  refine ⟨⟨⟨hret, ?_, fun a _ => hpk a trivial, by rw [hos], by rw [hos], by rw [hos],
    by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩, fun _ => rfl, by simp, ?_, ?_⟩,
    ⟨htp, fun a _ => hpk a trivial, fun a ha => (hmf a (fun hg =>
      (hF hg).2.2 (frozen_image ha))).2.2⟩⟩
  · intro a ha; exact hmf a (fun hg => ha (heapCallFp_of_gwo hg))
  · have hfr : HeapFrame env p.L s₀ s := by
      refine ⟨fun a => hpk a trivial, ?_, by rw [hos], by rw [hos], ?_, htp⟩
      · intro a hL ho _
        by_cases hg : GWO p sh s₀ a
        · rcases (hF hg).1 with h | h
          · exact absurd h ho
          · exact absurd h hL
        · exact (hmf a hg).2.2
      · show s.os.physMemAvail = s₀.os.physMemAvail; rw [hos]
    have := hH.frame _ _ _ _ _ _ _ _ hHI hfr
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
  · have hfr : ErrFrame p.O s₀ s := by
      refine ⟨fun a ha => ?_, htp⟩
      have hng : ¬ GWO p sh s₀ a := by
        intro hg
        obtain ⟨_, hnO, hni⟩ := hF hg
        rcases ha with hs | hl
        · exact hni (errStatic_image hs)
        · exact hnO hl
      exact ⟨(hpk a trivial).1, (hpk a trivial).2, (hmf a hng).2.2⟩
    have := hErr.frame _ _ _ _ _ hEI hfr
    simpa using this

end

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

theorem reach_named {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (h : ∀ U, U = S → Reach k s₀ U Q) : Reach k s₀ S Q := h S rfl

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxTagLen
/-!
# M16 `CtxOk.tagLen`: `EVP_AEAD_CTX_tag_len`

```
1005fd0 stp x29, x30, [sp, #-32]!
1005fd4 ldr x8, [x0]             ; ctx->aead
1005fd8 stp x20, x19, [sp, #16]
1005fdc mov x19, x1              ; out_tag_len
1005fe0 mov x29, sp
1005fe4 ldr x8, [x8, #0x40]      ; aead->tag_len = NULL for both AEADs (.rodata)
1005fe8 cbz x8, 1005ffc          ; taken
1005ffc ldrb w0, [x0, #0x238]    ; ctx->tag_len (public through CInv)
1006000 adds x8, x0, x3          ; tag_len + extra_in_len
1006004 b.lo 1006044             ; no carry: success
1006008 mov w4, #613             ; carry: ERR_put_error(30, 0, 69, file, 613)
100600c adrp x3, 0x1000000
1006010 add x3, x3, #0x280
1006014 mov w0, #30
1006018 mov w1, wzr
100601c mov w2, #69
1006020 bl ERR_put_error
1006024 mov x8, xzr
1006028 mov w0, wzr
100602c b 1006048
1006044 mov w0, #1
1006048 str x8, [x19]            ; *out_tag_len
100604c ldp x20, x19, [sp, #16]
1006050 ldp x29, x30, [sp], #32
1006054 ret
```
The stored value is public in both branches (the sum, or 0). The put is called with the secrets
`secG` of `CtxGetIv`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.Ctx

open Q789 Q789.SealErr

theorem ldrb_val (m : Memory) (a : BitVec 64) (n : Nat) (h : (m.read8 a).toNat = n) :
    ldVal .W32 (m.readSized .B8 false a) = BitVec.ofNat 64 n := by
  subst h
  apply BitVec.eq_of_toNat_eq
  have := (m.read8 a).isLt
  simp [ldVal, Mem.readSized, BitVec.toNat_setWidth]


theorem r8w64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q798.InitBase
/-!
# q798 M16 `init`, `initDir`, `free`, `new`: shared lemmas

## Plan

`EVP_AEAD_CTX_init` (0x1005248), entry `x0 = q`, `x1 = aeadAddr ae`, `x2 = key`, `x3 = len64 key_len`,
`x4 = len64 tag_len`; one return site 0x1001b9c. Every branch is on public values (the AEAD's
`.rodata` slots, `key_len`, `tag_len`), so both runs follow the same path:
```
1005248 stp x29, x30, [sp, #-32]!     ; frame B = sp - 32
100524c ldr x8, [x1, #8]              ; aead->init = 0x1003a94 (.rodata, both AEADs)
1005250 str x19, [sp, #16]
1005254 mov x19, x0
1005258 mov x29, sp
100525c cbz x8, ...                   ; not taken
1005260 ldrb w8, [x1]                 ; aead->key_len = 32 (.rodata, both AEADs)
1005264 cmp x3, x8
1005268 b.ne 10052b0                  ; key_len ≠ 32: path A
100526c str x1, [x19]                 ; ctx->aead = aead (public value)
1005270 ldr x8, [x1, #8]; cbz x8 (not taken); mov x0..x3; blr x8 -> 0x1003a94
 1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
 1003aa0 cmp x8, #17; b.lo 1003ad8
   path B (effTagLen > 16): stp x29,x30,[sp,#-16]!; nop; adr x3; mov w0,#30; mov w1,wzr;
     mov w2,#117; mov w4,#55; mov x29,sp; bl ERR_put_error (site 0x1003acc);
     mov w0, wzr; ldp; ret -> 100528c cbnz w0 (not taken); b 10052cc
   path C: 1003ad8 cmp x2, #32; b.ne (not taken: x2 = 32); ldp q1, q0, [x1] (the key);
     strb w8, [x0, #0x238]; stur q0, [x0, #0x18]; stur q1, [x0, #8]; mov w0, #1; ret
     -> 100528c cbnz w0 (taken) -> 10052d4
path A: 10052b0 adrp/add x3; mov w0,#30; mov w1,wzr; mov w2,#120; mov w4,#87;
  10052c8 bl ERR_put_error (site 0x10052cc)
10052cc mov w0, wzr; str xzr, [x19]   ; ctx->aead = NULL
10052d4 ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
```
`ok ↔ key_len = 32 ∧ tag_len ≤ 16 ↔ ¬ A ∧ ¬ B`. Writes: the frames (stack below the entry `sp`)
and the object (`GWO`), so the error paths use `errCallPre_ofO` / `apiPost_putO` (the `GWO`
versions of q789's `errCallPre_of` / `apiPost_put`). Success: `apiPost_quietO`, and `CInv` from
the stored bytes (the key is outside the object: `ApiPre`). The final `LowEq` (`FinI`): `x0` the
same constant, `x19`–`x30` restored, `v0`, `v1` (the key) are caller-saved (secret after the call),
written memory is in the frame or the object.

`EVP_AEAD_CTX_init_with_direction` (0x1005370): the same without the `aead->init` null test
before the key-length check; the method call is the same. `free` (0x1005304): cleared context
tail-calls `OPENSSL_free`; otherwise frame, `blr` cleanup (`ret`), `str xzr`, tail call.
`new` (0x1005174): `OPENSSL_malloc(576)`, `memset`, the init logic, `OPENSSL_free` on failure.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem returnSites_put_method : (0x1003acc#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

/-- `aead->init` of both static `EVP_AEAD`s is `aead_chacha20_poly1305_init`. -/
theorem init_slot (ae : Aead) : ∃ i, i + 8 ≤ 0x1000 ∧
    aeadAddr ae + 8#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧
    scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i =
      0x1003a94#64 := by
  cases ae
  · exact ⟨0x328, by omega, by decide, by decide⟩
  · exact ⟨0x370, by omega, by decide, by decide⟩

/-- `aead->key_len` of both static `EVP_AEAD`s is 32. -/
theorem keyLen_slot (ae : Aead) : ∃ i, i < 0x1000 ∧
    aeadAddr ae + 0#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧ (scriptElfAt i).toNat = 32 := by
  cases ae
  · exact ⟨0x320, by omega, by decide, by decide⟩
  · exact ⟨0x368, by omega, by decide, by decide⟩

theorem rodata_read8 {s : State} (h : ImageLoaded s) (i : Nat) (hi : i < 0x1000) :
    s.mem.canRead (0x1000000#64 + BitVec.ofNat 64 i) 1 = true ∧
      s.mem.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i := by
  refine ⟨rodata_canRead h i 1 (by omega), (rodata_byte h i hi).2⟩

/-! ## Instructions -/

theorem exec_csel (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with
          regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm]

/-- `cbz wn`. -/
theorem exec_cbz32 (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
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

section
variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldp q_d1, q_d2` from readable memory, without write-back. -/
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

/-- `str q_r` (`stur`), without write-back. -/
theorem stepStrQ (pcv : BitVec 64) (o : Nat) (r : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64)
    (hdec : decode (word o) = some (.strSimd .Q128 r addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea 16) (v : Bool → BitVec 128) (hv : ∀ b, (S b).vregs.read r = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.write128 ea (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea 16]
    (fun b s => { s with mem := s.mem.write128 ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) h hm
  · simp only [execInstPure, hal b, hea b, SimdMemSize.bytes, canWrite_rw (hw b),
      Bool.not_true, Bool.false_eq_true, if_false,
      Mem.writeSimdSized, CpuState.readVReg128, CpuState.setMem, CpuState.advancePC, hpc b, hv b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, SimdMemSize.bytes, canWrite_rw (hw b),
      Bool.not_true, Bool.false_eq_true, if_false]

end

/-! ## Flags -/

theorem z_sub (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, addWC_z]
  by_cases h : x = y <;> simp [h]

theorem eq_sub (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, addWC_z]

theorem cc_sub (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, addWC_c]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h]; try omega
  · simp [h]; try omega

/-- `effTagLen` as the method computes it. -/
theorem csel_tag (k1 : Nat) (hk : k1 < 2 ^ 64) :
    (if ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 k1) (~~~((0#12 : BitVec 12).zeroExtend 64)) true).2
      then (BitVec.zeroExtend 64 (0x0010#16 : BitVec 16)) else BitVec.ofNat 64 k1) =
      BitVec.ofNat 64 (effTagLen k1) := by
  rw [eq_sub]
  unfold effTagLen
  by_cases h : k1 = 0
  · subst h; decide
  · have : BitVec.ofNat 64 k1 ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp at this
      omega
    simp [this, h]

theorem effTagLen_le (k1 : Nat) : effTagLen k1 ≤ 16 ↔ k1 ≤ 16 := by
  unfold effTagLen; split <;> omega

theorem vread_write_eq (vf : VRegFile) (j : BitVec 5) (v : BitVec 128) :
    (vf.write j v).read j = v := by
  simp only [VRegFile.read, VRegFile.write, if_true]

theorem vread_write_ne' (vf : VRegFile) (i j : BitVec 5) (v : BitVec 128) (h : i ≠ j) :
    (vf.write j v).read i = vf.read i := by
  simp only [VRegFile.read, VRegFile.write, h, if_false]

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.InitPut
/-!
# q798: q789's quiet-segment composition with the context object in the write set

`errCallPre_ofO`, `apiPost_putO`: `Q789.errCallPre_of` and `Q789.apiPost_put` for segments that
also write the context object (`GWO`, `CtxObjW.lean`), as `init`'s paths do (`ctx->aead` stored
before the method's `ERR_put_error`, `NULL` stored after the API's).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

theorem heapFrame_of_quietO (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {L : Live} (hLL : ∀ a, InLive p.L a → InLive L a)
    {s s' : State} (hq : Quiet (GWO p sh s₀) s s') : HeapFrame env L s s' := by
  obtain ⟨hmf, hpk, hos, htp⟩ := hq
  refine ⟨fun a => hpk a trivial, ?_, by rw [hos], by rw [hos], ?_, htp⟩
  · intro a hL ho _
    by_cases hg : GWO p sh s₀ a
    · rcases (gwo_facts hH hpre hobj hg).1 with h | h
      · exact absurd h ho
      · exact absurd (hLL a h) hL
    · exact (hmf a hg).2.2
  · show s'.os.physMemAvail = s.os.physMemAvail; rw [hos]

theorem errFrame_of_quietO (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {N : Live}
    (hN : ∀ a, InLive N a → ¬ env.others a ∧ ¬ InLive p.L a)
    {s s' : State} (hq : Quiet (GWO p sh s₀) s s') : ErrFrame (p.O ++ N) s s' := by
  obtain ⟨hmf, hpk, _, htp'⟩ := hq
  refine ⟨fun a ha => ?_, htp'⟩
  have hng : ¬ GWO p sh s₀ a := by
    intro hg
    obtain ⟨hoL, hnO, hni⟩ := gwo_facts hH hpre hobj hg
    rcases ha with hs | hl
    · exact hni (errStatic_image hs)
    · rcases inLive_append.1 hl with h | h
      · exact hnO h
      · exact hoL.elim (hN a h).1 (hN a h).2
  exact ⟨(hpk a trivial).1, (hpk a trivial).2, (hmf a hng).2.2⟩

theorem envKept_quietO (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {s s' : State} (hq : Quiet (GWO p sh s₀) s s') : EnvKept s s' := by
  obtain ⟨hmf, hpk, _, htp⟩ := hq
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => ?_⟩
  exact (hmf a (fun hg => (gwo_facts hH hpre hobj hg).2.2 (frozen_image ha))).2.2

/-- `ERR_put_error`'s precondition at the call, after a segment that may write the object. -/
theorem errCallPre_ofO (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) (hallocs : sh.allocs = [])
    {s₁ : State}
    (hq : Quiet (GWO p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hneed : p.stackLo.toNat + errStackNeed ≤ s₁.sp.toNat) {sec' : Secrets}
    (hsec : ∀ a, sec'.mem a → p.sec.mem a ∨ GWO p sh s₀ a) (h30 : ¬ sec'.regs 30)
    (lib reason : Nat) :
    ErrCallPre HInv EInv env (putArgs p sec' lib reason) s₁ := by
  have hpre' := hpre
  obtain ⟨hHI, hEI, hOL, hphys, hcount, hbytes, hR, _, _, _, _, _, _, _, _, _, _, _, _,
    hsecm, _, _, _, _, hstkok, hstk⟩ := hpre'
  refine ⟨?_, ?_, hOL, ?_, hR, ?_, h30, ⟨hneed, ?_, ?_⟩, ?_⟩
  · exact hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quietO hH hpre hobj (fun a h => h) hq)
  · simpa [putArgs] using hErr.frame _ _ _ _ _ hEI (by
      simpa using errFrame_of_quietO (N := []) hH hpre hobj (fun a h => by
        obtain ⟨e, he, _⟩ := h; simp at he) hq)
  · intro hO
    have hO' : p.O = [] := hO
    simp only [apiPhys, apiCount, apiBytes, apiFirst, hO', hallocs, if_true, List.map_nil,
      List.sum_nil, Nat.one_mul, Nat.add_zero] at hphys hcount hbytes
    exact ⟨hphys, hcount, hbytes⟩
  · intro a ha
    rcases hsec a ha with hs | hg
    · exact hsecm a hs
    · obtain ⟨hoL, hnO, _⟩ := gwo_facts hH hpre hobj hg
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

/-- Error path with object writes: quiet segment, one `ERR_put_error`, quiet segment. -/
theorem apiPost_putO (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ s₃ : State} {sec' : Secrets} {lib reason : Nat} {Q' : List (BitVec 32)} {N : Live}
    (hq1 : Quiet (GWO p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hput : ErrCallPost HInv EInv env (putArgs p sec' lib reason) Q' N s₁ s₂)
    (henv : EnvKept s₁ s₂)
    (hq2 : Quiet (GWO p sh s₀) s₂ s₃) (hret : AbiReturn s₀ s₃) :
    ApiPost HInv EInv env p sh [] (N, Q') s₀ s₃ ∧ EnvKept s₀ s₃ := by
  have hq1' := hq1
  have hq2' := hq2
  obtain ⟨hmf1, hpk1, hos1, htp1⟩ := hq1'
  obtain ⟨hmf2, hpk2, hos2, htp2⟩ := hq2'
  obtain ⟨hhp, hON, hfresh, hHI2, hEI2⟩ := hput
  obtain ⟨hretP, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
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
  have hNfacts : ∀ a, InLive N a → ¬ env.others a ∧ ¬ InLive p.L a := by
    rintro a ⟨e, he, hin⟩
    obtain ⟨_, _, _, _, hall⟩ := hfresh e he
    exact ⟨(hall a hin).2.2.1, (hall a hin).2.1⟩
  refine ⟨⟨⟨hret, ?_, ?_, by rw [hos2, hbsP, hos1], by rw [hos2, hfsP, hos1],
    by rw [hos2, htrP, hos1], by rw [hos2, hsaP, hos1], by rw [hos2, hssP, hos1],
    by rw [hos2, hsmP, hos1], by rw [hos2, hspP, hos1]⟩, hON, ?_, ?_, ?_⟩,
    envKept_trans (envKept_trans (envKept_quietO hH hpre hobj hq1) henv)
      (envKept_quietO hH hpre hobj hq2)⟩
  · intro a ha
    have hg : ¬ GWO p sh s₀ a := fun hg => ha (heapCallFp_of_gwo hg)
    have h1 := hmf1 a hg
    have h2 := hmfP a (fun h => ha (hfp a h))
    have h3 := hmf2 a hg
    exact ⟨by rw [h3.1, h2.1, h1.1], by rw [h3.2.1, h2.2.1, h1.2.1], by rw [h3.2.2, h2.2.2, h1.2.2]⟩
  · intro a ha
    have h2 := hpkP a ha
    exact ⟨by rw [(hpk2 a trivial).1, h2.1, (hpk1 a trivial).1],
      by rw [(hpk2 a trivial).2, h2.2, (hpk1 a trivial).2]⟩
  · intro e he
    rw [List.append_nil] at he
    obtain ⟨h0, hn, hal, hb, hall⟩ := hfresh e he
    refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
    obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
    exact ⟨isRw_of_kept (hpk2 a trivial).1 (hpk2 a trivial).2 hrw, hnl, hno, hni⟩
  · have hHF := heapFrame_of_quietO (L := p.L ++ N) hH hpre hobj
      (fun a h => inLive_append.2 (Or.inl h)) hq2
    have := hH.frame _ _ _ _ _ _ _ _ hHI2 hHF
    by_cases hN : N = []
    · subst hN; simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
    · simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst, hN] using this
  · exact hErr.frame _ _ _ _ _ hEI2 (errFrame_of_quietO hH hpre hobj hNfacts hq2)

end

/-! ## The final states of an `init`-shaped run -/

theorem finI_lowEq {s S' : Bool → State} {W : BitVec 64 → Prop} {sec : Secrets}
    {M : BitVec 64 → Prop} (F : FinI s S' W) (hlow : LowEq sec (s false) (s true))
    (h30 : ¬ sec.regs 30#5) (hWM : ∀ a, W a → M a) :
    LowEq (Secrets.afterCall sec (fun i => i = 0#5) M) (S' false) (S' true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hi => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : i = 0#5
    · subst h0; exact F.x0
    have hk : 19 ≤ i.toNat := Nat.le_of_not_lt (fun hlt => hi (Or.inr ⟨by omega, h0⟩))
    rw [F.keep false i hk, F.keep true i hk]
    exact lreg i (fun h => hi (Or.inl h))
  · have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 :=
      Classical.byContradiction fun h => hi (Or.inr h)
    rw [F.vregs false i (by omega), F.vregs true i (by omega)]
    exact lvlo i (fun h => hi (Or.inl h))
  · exact absurd trivial hi
  · exact absurd trivial hi
  · rw [(F.wrote false).perm, (F.wrote true).perm]; exact lperm a
  · rw [(F.wrote false).vm, (F.wrote true).vm]; exact lvm a
  · have hW : ¬ W a := fun h => ha (Or.inr (hWM a h))
    rw [(F.wrote false).rd a hW, (F.wrote true).rd a hW]
    exact lmem a (fun h => ha (Or.inl h))
  · rw [F.sp, F.sp]; exact lsp
  · rw [F.pc, F.pc]; exact lreg 30#5 h30
  · rw [F.tp, F.tp]; exact ltp
  · rw [F.fpsr, F.fpsr]; exact lfpsr
  · rw [F.dit, F.dit]; exact ldit
  · rw [F.excl, F.excl]; exact lexcl
  · rw [F.st, F.st]; exact lst
  · rw [F.os, F.os]; exact los

theorem finI_abi {s S' : Bool → State} {W : BitVec 64 → Prop} (F : FinI s S' W) (b : Bool)
    (hrun : (s b).status = .Running) : AbiReturn (s b) (S' b) :=
  ⟨by rw [F.st, hrun], F.pc b, F.sp b, fun i h1 _ => F.keep b i h1,
    fun i h1 _ => by rw [F.vregs b i (by omega)]⟩

theorem finI_quiet {s S' : Bool → State} {W W' : BitVec 64 → Prop} (F : FinI s S' W)
    (hW : ∀ a, W a → W' a) (b : Bool) : Quiet W' (s b) (S' b) :=
  ⟨fun a ha => ⟨(F.wrote b).perm a, (F.wrote b).vm a, (F.wrote b).rd a (fun h => ha (hW a h))⟩,
    fun a _ => ⟨(F.wrote b).perm a, (F.wrote b).vm a⟩, F.os b, F.tp b⟩

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.FreeBase
/-!
# q798 `free` (`EVP_AEAD_CTX_free`): the contract's pieces and the tail call `b OPENSSL_free`

```
1005304 cbz x0, 100533c       ; not taken (`q ≠ 0`)
1005308 ldr x8, [x0]          ; ctx->aead
100530c cbz x8, 1005338       ; taken iff the context is cleared
1005310 stp x29, x30, [sp, #-32]!; ldr x8, [x8, #24]; str x19, [sp, #16]; mov x29, sp; mov x19, x0
1005324 blr x8                ; 0x1003b00: ret
1005328 mov x0, x19; str xzr, [x19]; ldr x19, [sp, #16]; ldp x29, x30, [sp], #32
1005338 b OPENSSL_free        ; tail call (`free_tail`): `OsslOk.free` of the block `(q - 8, 584)`
```
`free_tail`: from the states at `0x1005338` (entry registers but `x8`, entry `sp`, bytes written
only in the stack below `sp` and the object) the runs reach the field's postcondition through
`OsslOk.free`, whose secrets are the caller's plus the stack below `sp` and the object.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem hook_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *; omega

theorem errStatic_not_heapStatic {a : BitVec 64} (h : ErrStatic a) : ¬ HeapStatic a := by
  simp only [ErrStatic, HeapStatic, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, BitVec.toNat_ofNat] at *
  omega

theorem errStatic_not_errno {a : BitVec 64} (h : ErrStatic a) : ¬ InErrno a := by
  simp only [ErrStatic, InErrno, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, errnoAddr, BitVec.toNat_ofNat] at *
  omega

theorem readLe_congr {m m' : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) →
    readLe m' a n = readLe m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [readLe]
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [h0, readLe_congr (m := m) (m' := m') n (a + 1#64) (fun i hi => by
      have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e]; exact h (i + 1) (by omega))]

theorem lowEqMono {S T : Secrets} (h : Secrets.Sub S T) {s₁ s₂ : State} (hl : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hvl, hvh, hf, hm⟩ := h
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, rest⟩ := hl
  exact ⟨fun i hi => lreg i (fun h' => hi (hr i h')), fun i hi => lvlo i (fun h' => hi (hvl i h')),
    fun i hi => lvhi i (fun h' => hi (hvh i h')), fun hi => lfl (fun h' => hi (hf h')), lperm, lvm,
    fun a ha => lmem a (fun h' => ha (hm a h')), rest⟩

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.InitKey
/-!
# q798: the method's key store

`aead_chacha20_poly1305_init` loads the 32 key bytes with `ldp q1, q0, [x1]` and stores them with
`stur q0, [x0, #0x18]; stur q1, [x0, #8]` after the tag-length byte (`strb w8, [x0, #0x238]`):
`key_store` reads the 32 bytes at `q + 8` back.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem cat8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (j : Nat) (hj : j < 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * j) 8 =
      [b0, b1, b2, b3, b4, b5, b6, b7][j]'(by simp; omega) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i < 8 := hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, List.getElem_cons_succ,
      List.getElem_cons_zero]
    simp (disch := omega) only [decide_eq_true, Bool.true_and, if_pos, if_neg, Nat.reduceMul]
    congr 1 <;> omega

theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  unfold Mem.read64
  rw [cat8 _ _ _ _ _ _ _ _ j hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cat_lo (hi lo : BitVec 64) (j : Nat) (hj : j < 8) :
    (hi ++ lo).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : i < 8 := hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp (disch := omega) only [decide_eq_true, Bool.true_and, if_pos]

theorem cat_hi (hi lo : BitVec 64) (j : Nat) (hj : 8 ≤ j) (hj' : j < 16) :
    (hi ++ lo).extractLsb' (8 * j) 8 = hi.extractLsb' (8 * (j - 8)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : i < 8 := hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp (disch := omega) only [decide_eq_true, Bool.true_and, if_neg]
  congr 1; omega

theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  unfold Mem.read128
  by_cases h : j < 8
  · rw [cat_lo _ _ j h, read64_byte _ _ j h]
  · rw [cat_hi _ _ j (by omega) hj, read64_byte _ _ (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

theorem ext_lo (v : BitVec 128) (i : Nat) (hi : i < 8) :
    (v.extractLsb' 0 64).extractLsb' (8 * i) 8 = v.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  have : j < 8 := hj
  simp (disch := omega) only [decide_eq_true, Bool.true_and]
  congr 1; omega

theorem ext_hi (v : BitVec 128) (i : Nat) (hi : i < 8) :
    (v.extractLsb' 64 64).extractLsb' (8 * i) 8 = v.extractLsb' (8 * (i + 8)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  have : j < 8 := hj
  simp (disch := omega) only [decide_eq_true, Bool.true_and]
  congr 1; omega

theorem off_lt (a : BitVec 64) (i d n : Nat) (hi : i < d) (hd : d < 2 ^ 32)
    (hn' : n + 2 ^ 32 ≤ 2 ^ 64) :
    Off (a + BitVec.ofNat 64 i) (a + BitVec.ofNat 64 d) n := by
  unfold Off
  have e : a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 d) = BitVec.ofNat 64 i - BitVec.ofNat 64 d := by
    bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem off_ge (a : BitVec 64) (i d n : Nat) (hi : d + n ≤ i) (hi' : i < 2 ^ 32) :
    Off (a + BitVec.ofNat 64 i) (a + BitVec.ofNat 64 d) n := by
  unfold Off
  have e : a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 d) = BitVec.ofNat 64 (i - d) := by
    rw [show i = d + (i - d) by omega, BitVec.ofNat_add]
    rw [show d + (i - d) - d = i - d by omega]
    bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Byte `i` of a 16-byte store. -/
theorem read8_write128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (i : Nat) (hi : i < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write128
  by_cases h : i < 8
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      read8_write64_off _ _ _ _ (off_lt a i 8 8 h (by omega) (by omega)),
      r8w64_in _ _ _ i h, ext_lo _ _ h]
  · have e : a + BitVec.ofNat 64 i = a + 8#64 + BitVec.ofNat 64 (i - 8) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      congr 2; omega
    rw [e, r8w64_in _ _ _ (i - 8) (by omega), ext_hi _ _ (by omega)]
    congr 2; omega

/-- A byte outside a 16-byte store (numerically, all below `2^32` from `a`). -/
theorem read8_write128_out (m : Memory) (a : BitVec 64) (v : BitVec 128) (i d : Nat)
    (h : i < d ∨ d + 16 ≤ i) (hi : i < 2 ^ 32) (hd : d + 8 < 2 ^ 32) :
    (m.write128 (a + BitVec.ofNat 64 d) v).read8 (a + BitVec.ofNat 64 i) =
      m.read8 (a + BitVec.ofNat 64 i) := by
  unfold Mem.write128
  have e : a + BitVec.ofNat 64 d + 8#64 = a + BitVec.ofNat 64 (d + 8) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  rw [e]
  rcases h with h | h
  · rw [read8_write64_off _ _ _ _ (off_lt a i (d + 8) 8 (by omega) (by omega) (by omega)),
      read8_write64_off _ _ _ _ (off_lt a i d 8 (by omega) (by omega) (by omega))]
  · rw [read8_write64_off _ _ _ _ (off_ge a i (d + 8) 8 (by omega) hi),
      read8_write64_off _ _ _ _ (off_ge a i d 8 (by omega) hi)]

/-- The method's stores read back: the 32 bytes at `q + 8` are the key's. -/
theorem key_store (m1 : Memory) (q kp : BitVec 64) (t : BitVec 8) (j : Nat) (hj : j < 32) :
    (((m1.write8 (q + 0x238#64) t).write128 (q + 0x18#64) (m1.read128 (kp + 16#64))).write128
      (q + 8#64) (m1.read128 kp)).read8 (q + BitVec.ofNat 64 (8 + j)) =
      m1.read8 (kp + BitVec.ofNat 64 j) := by
  have e8 : (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 := rfl
  have e18 : (q + 0x18#64 : BitVec 64) = q + BitVec.ofNat 64 24 := rfl
  have e238 : (q + 0x238#64 : BitVec 64) = q + BitVec.ofNat 64 568 := rfl
  by_cases h : j < 16
  · rw [← add_add_ofNat, ← e8, read8_write128_in _ _ _ j h, read128_byte _ _ j h]
  · rw [e8, read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega),
      show 8 + j = 24 + (j - 16) by omega, ← add_add_ofNat, e18,
      read8_write128_in _ _ _ (j - 16) (by omega), read128_byte _ _ (j - 16) (by omega),
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat,
      show 16 + (j - 16) = j by omega]

/-- The tag-length byte survives the key stores. -/
theorem tag_store (m1 : Memory) (q : BitVec 64) (t : BitVec 8) (v0 v1 : BitVec 128) :
    (((m1.write8 (q + 0x238#64) t).write128 (q + 0x18#64) v0).write128 (q + 8#64) v1).read8
      (q + 0x238#64) = t := by
  have e8 : (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 := rfl
  have e18 : (q + 0x18#64 : BitVec 64) = q + BitVec.ofNat 64 24 := rfl
  have e238 : (q + 0x238#64 : BitVec 64) = q + BitVec.ofNat 64 568 := rfl
  rw [e8, e18, e238, read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega),
    read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega), read8_write8, if_pos rfl]

theorem wrote_then8 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 8)
    (w : Wrote A m m') (ha : A a) (h : IsRw m a) : Wrote A m (m'.write8 a v) :=
  w.trans (Wrote.w8 v ha (w.isRw h))

theorem wrote_then128 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 128)
    (w : Wrote A m m') (ha : InSet A a 16) (h : RwN m a 16) : Wrote A m (m'.write128 a v) := by
  unfold Mem.write128
  have h1 : InSet A a 8 := fun i hi => ha i (by omega)
  have h2 : InSet A (a + 8#64) 8 := fun i hi => by
    have := ha (8 + i) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  have r1 : RwN m a 8 := fun i hi => h i (by omega)
  have r2 : RwN m (a + 8#64) 8 := fun i hi => by
    have := h (8 + i) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  exact (w.then64_q806x _ h1 r1).then64_q806x _ h2 r2

/-! ## The contract's pieces, named -/

/-- The object's bound, from `ObjOk` and `HeapOk.live`. -/
theorem obj_bound {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {s : State} (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p sh s)
    (hobj : ObjOk p) : p.q.toNat + ctxSize ≤ 2 ^ 48 := by
  obtain ⟨h0, e, he, _, hine⟩ := hobj
  have hl := ((hH.live _ _ _ _ _ _ _ hA.1).2 e he).1
  have h1 := hine p.q ⟨h0, by unfold InRange ctxSize; omega⟩
  unfold InRange at h1
  have hq : p.q.toNat < 2 ^ 48 := by omega
  have h2 := hine (p.q + BitVec.ofNat 64 575) ⟨h0, by
    unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; unfold ctxSize; omega⟩
  unfold InRange at h2
  rw [toNat_add_of_q806x _ _ (by omega)] at h2
  unfold ctxSize; omega

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.InitC
/-!
# q798 `init`, path C: `key_len = 32`, `tag_len ≤ 16` (success)

From the method's entry (`MethodIn`):
```
1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
1003aa0 cmp x8, #17; b.lo 1003ad8                       ; taken
1003ad8 cmp x2, #32; b.ne ...                           ; not taken
1003ae0 ldp q1, q0, [x1]                                ; the key (secret)
1003ae4 strb w8, [x0, #0x238]
1003ae8 stur q0, [x0, #0x18]
1003aec stur q1, [x0, #8]
1003af0 mov w0, #1
1003af4 ret
100528c cbnz w0, 10052d4                                ; taken
10052d4 ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem rwN1 {m : Memory} {a : BitVec 64} (h : IsRw m a) : RwN m a MemWidth.B8.bytes := by
  intro i hi
  have : i = 0 := by simp [MemWidth.bytes] at hi; omega
  subst this; rwa [BitVec.add_zero]

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.MethBase
/-!
# q798 `new`: the method `aead_chacha20_poly1305_init` (0x1003a94) as a reusable block

`EVP_AEAD_CTX_new` calls the method with `blr` from inside its own frame (return site
`0x10051e0`, not a direct-call site, so the method has no `CtCallOut` contract). `reach_meth`
(`MethC`, `MethB`) runs the method from states `U` meeting `MethIn` (an `ApiPre` of the
method's own shape `methShape` at `U`, the object's first word already `aead`) and hands the
continuation the method's `ApiPost`, its status and, on success, `CInv`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : State}

theorem meth_args (hA : ApiPre HInv EInv env p (methShape p) s) :
    s.regs.read 0#5 = p.q ∧ s.regs.read 1#5 = p.key.1 ∧ s.regs.read 2#5 = len64 p.key.2 ∧
      s.regs.read 3#5 = len64 p.k1 ∧ ∀ i : BitVec 5, i.toNat < 4 → ¬ p.sec.regs i := by
  obtain ⟨_, ⟨ha, _⟩, hreg, _⟩ := apiPre_parts hA
  refine ⟨ha 0 (by simp [methShape]) (by omega) (by simp [methShape]),
    ha 1 (by simp [methShape]) (by omega) (by simp [methShape]),
    ha 2 (by simp [methShape]) (by omega) (by simp [methShape]),
    ha 3 (by simp [methShape]) (by omega) (by simp [methShape]),
    fun i hi => hreg i (by simp [methShape]; omega) (by simp [methShape])⟩

theorem meth_key_facts (hA : ApiPre HInv EInv env p (methShape p) s) (hk : p.key.2 = 32) :
    p.key.1.toNat + 32 ≤ 2 ^ 48 ∧ ∀ j, j < 32 →
      IsReadable s.mem (p.key.1 + BitVec.ofNat 64 j) ∧
      ¬ stackBelow p.stackLo s.sp (p.key.1 + BitVec.ofNat 64 j) ∧
      ¬ CtxObj p.q (p.key.1 + BitVec.ofNat 64 j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbd, hrd, _, hall, _⟩ := hA
  have hin : p.key ∈ (methShape p).all := by simp [methShape, Shape.all]
  have hin2 : p.key ∈ (methShape p).ins ++ (methShape p).arrays := by simp [methShape]
  have hb := hbd _ hin
  rw [hk] at hb
  refine ⟨hb, fun j hj => ?_⟩
  have hI : InBuf p.key (p.key.1 + BitVec.ofNat 64 j) := by
    unfold InBuf InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  exact ⟨hrd _ hin2 _ hI, (hall _ hin _ hI).2.1, (hall _ hin _ hI).2.2.2⟩

end

/-- The object's first word survives the method's stores. -/
theorem obj_store_read64' (m : Memory) (q : BitVec 64) (t : BitVec 8) (v0 v1 : BitVec 128) :
    (((m.write8 (q + 0x238#64) t).write128 (q + 0x18#64) v0).write128
      (q + 8#64) v1).read64 q = m.read64 q := by
  have e8 : (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 := rfl
  have e18 : (q + 0x18#64 : BitVec 64) = q + BitVec.ofNat 64 24 := rfl
  have e238 : (q + 0x238#64 : BitVec 64) = q + BitVec.ofNat 64 568 := rfl
  refine read64_congr (m := m)
    (P := fun a => ∃ i, i < 8 ∧ a = q + BitVec.ofNat 64 i) ?_ q ?_
  · rintro a ⟨i, hi, rfl⟩
    rw [e8, e18, e238, read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega),
      read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega), read8_write8,
      if_neg (add_ofNat_ne q (by omega) (by omega) (by omega))]
  · intro i hi; exact ⟨i, hi, rfl⟩

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.MethB
/-!
# q798 `new`: the method, `tag_len > 16` (its `ERR_put_error`, status 0)

```
1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
1003aa0 cmp x8, #17; b.lo ...                           ; not taken
1003aa8 stp x29, x30, [sp, #-16]!
1003aac nop; adr x3, ...; mov w0, #30; mov w1, wzr; mov w2, #117; mov w4, #55; mov x29, sp
1003ac8 bl ERR_put_error
1003acc mov w0, wzr; ldp x29, x30, [sp], #16; ret
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem meth_B {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {ret : BitVec 64} {s₀ U : Bool → State}
    {Q : (Bool → State) → Prop} (hU : MethIn HInv EInv env p ret U)
    (hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (s₀ b).regs.read 30)
    (hsp0 : ∀ b, (U b).sp.toNat ≤ (s₀ b).sp.toNat)
    (hk16 : 16 < p.k1) (h : MethCont HInv EInv env p k s₀ U Q) :
    Reach k s₀ U Q := by
  have hA := hU.A
  have hobj := hU.obj
  have h0 : p.q ≠ 0#64 := hobj.1
  have hb := obj_bound hH (hA false) hobj
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have harg := fun b => meth_args (hA b)
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hstkOk : ∀ b, StackOk p.stackLo (ctxStackNeed - 64) (U b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hstk : ∀ b a, stackBelow p.stackLo (U b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlow' := hU.low
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  obtain ⟨B, hB⟩ : ∃ B, B = (U false).sp := ⟨_, rfl⟩
  have hUsp : ∀ b, (U b).sp = B := by
    intro b; cases b
    · exact hB.symm
    · exact lsp.symm.trans hB.symm
  have hsp0' := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hlo : p.stackLo.toNat + 32704 ≤ B.toNat := by
    rw [hB]; unfold ctxStackNeed at hsp0'; omega
  have hal : B.toNat % 16 = 0 := by rw [hB]; exact hU.al false
  have hB48 : B.toNat ≤ 2 ^ 48 := by rw [hB]; exact hsp48
  obtain ⟨C, hC⟩ : ∃ C, C = B - 16#64 := ⟨_, rfl⟩
  have hCn : C.toNat + 16 = B.toNat := by subst hC; rw [BitVec.toNat_sub]; simp; omega
  have eCB : C + 16#64 = B := by subst hC; bv_omega
  have halC : C.toNat % 16 = 0 := by omega
  have hstkC : ∀ o, o < 16 → stackBelow p.stackLo B (C + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hrwC : ∀ b o n, o + n ≤ 16 → RwN (U b).mem (C + BitVec.ofNat 64 o) n := by
    intro b o n hn i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkC (o + i) (by omega)
    rw [← hUsp b] at hs
    exact ((hstkOk b).2.2 _ hs).1
  have hInCs : ∀ o, o + 8 ≤ 16 → InSet (stackBelow p.stackLo B) (C + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hstkC (o + i) (by omega)
  have eC0 : C = C + BitVec.ofNat 64 0 := by simp
  have hWimg : ∀ a, stackBelow p.stackLo B a → ¬ InImage a := fun a h =>
    env.others_offImage a (hstk false a (by rw [hUsp false]; exact h))
  have hcode := fun b => code_of_loaded_q806x (hU.il b)
  have hUc : ∀ b, Code (U b).mem := hcode
  have hk1' : p.k1 < 2 ^ 64 := hU.k1
  have heT : effTagLen p.k1 = p.k1 := by unfold effTagLen; split <;> omega
  obtain ⟨T8, hT8⟩ : ∃ T8 : BitVec 64, T8 = BitVec.ofNat 64 (effTagLen p.k1) := ⟨_, rfl⟩
  have hT8n : T8.toNat = p.k1 := by
    rw [hT8, BitVec.toNat_ofNat, heT, Nat.mod_eq_of_lt hk1']
  -- cmp x3, #0
  refine stepA_q806x 0x1003a94#64 0x2a94 (.addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 3#5) (~~~((0#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) hU.pc
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- mov w8, #16
  refine stepA_q806x 0x1003a98#64 0x2a98 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0010#16 0)
    (fun _ t => { t with regs := t.regs.write 8#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- csel x8, x8, x3, eq
  refine stepA_q806x 0x1003a9c#64 0x2a9c (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 3#5) .EQ)
    (fun _ t => { t with regs := t.regs.write 8#5 T8, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_csel _ _ _ _ _ rfl rfl rfl]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.2.2.1, len64,
      csel_tag _ hk1', hT8]
  -- cmp x8, #17
  refine stepA_q806x 0x1003aa0#64 0x2aa0 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0x011#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~((0x011#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.lo (not taken)
  refine stepA_q806x 0x1003aa4#64 0x2aa4 (.bCond .CC 0x34#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, cc_sub]
    try rw [if_neg (by rw [hT8n]; simp; omega)]
  -- stp x29, x30, [sp, #-16]!
  have eC : B + 0xfffffffffffffff0#64 = C := by rw [hC]; bv_omega
  refine stepStpPre_q806x 0x1003aa8#64 0x2aa8 (.gpr 29#5) (.gpr 30#5) 0xfffffffffffffff0#64 B
    (fun b => (U b).regs.read 29#5) (fun _ => ret)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨hUc b, hU.st b, hU.dit b⟩)
    (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => hUsp b)
    (fun b => spAligned_of' (by show (U b).sp.toNat % 16 = 0; rw [hUsp b]; exact hal))
    (fun b => by rw [eC, eC0]; exact hrwC b 0 8 (by omega))
    (fun b => by rw [eC]; exact hrwC b 8 8 (by omega))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte, hU.x30 b])
    ?_ (by rw [eC]; omega)
  rw [eC]
  refine reach_named fun V hV => ?_
  have vM : ∀ b, (V b).mem = ((U b).mem.write64 C ((U b).regs.read 29#5)).write64 (C + 8#64) ret :=
    fun b => by subst hV; rfl
  have vS : ∀ b, (V b).sp = C := fun b => by subst hV; rfl
  have vP : ∀ b, (V b).pc = 0x1003aac#64 := fun b => by subst hV; rfl
  have vF : ∀ b, (V b).status = .Running ∧ (V b).dit = true ∧ (V b).os = (U b).os ∧
      (V b).tpidrEl0 = (U b).tpidrEl0 ∧ (V b).vregs = (U b).vregs ∧
      (V b).fpsr = (U b).fpsr ∧ (V b).exclFails = (U b).exclFails := fun b => by
    subst hV
    exact ⟨hU.st b, hU.dit b, rfl, rfl, rfl, rfl, rfl⟩
  have vR : ∀ b (i : BitVec 5), i ≠ 8#5 → (V b).regs.read i = (U b).regs.read i := fun b i hi => by
    subst hV; simp only [rd_write_q806x, hi, ↓reduceIte]
  have wrM : ∀ b, Wrote (stackBelow p.stackLo B) (U b).mem (V b).mem :=
    fun b => by
      rw [vM b]
      exact ((Wrote.refl_q806x _ _).then64_q806x _ (by rw [eC0]; exact hInCs 0 (by omega))
        (by rw [eC0]; exact hrwC b 0 8 (by omega))).then64_q806x _ (hInCs 8 (by omega))
        (hrwC b 8 8 (by omega))
  have hgV : ∀ b, Code (V b).mem ∧ (V b).status = .Running ∧ (V b).dit = true := fun b =>
    ⟨code_wrote_q806x (hcode b) (wrM b) hWimg, (vF b).1, (vF b).2.1⟩
  -- nop
  refine stepA_q806x 0x1003aac#64 0x2aac .nop (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV vP (fun b => hra b _ (by decide)) (fun b => exec_nop _) ?_
  -- adr x3, ...
  refine stepA_q806x 0x1003ab0#64 0x2ab0 (.adr false (.gpr 3#5) 0xffffffffffffc816#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffc816#64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_adr _ _ _ rfl) ?_
  -- mov w0, #30
  refine stepA_q806x 0x1003ab4#64 0x2ab4 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov w1, wzr
  refine stepA_q806x 0x1003ab8#64 0x2ab8 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movwzr _ _ rfl) ?_
  -- mov w2, #117
  refine stepA_q806x 0x1003abc#64 0x2abc (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0075#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0075#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov w4, #55
  refine stepA_q806x 0x1003ac0#64 0x2ac0 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x0037#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x0037#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov x29, sp
  refine stepA_q806x 0x1003ac4#64 0x2ac4 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ t => { t with
      regs := t.regs.write 29#5 (t.sp + BitVec.zeroExtend 64 (0#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- bl ERR_put_error
  refine stepA_q806x 0x1003ac8#64 0x2ac8 (.bl 0x1470#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x1470#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U2 hU2 => ?_
  have uM : ∀ b, (U2 b).mem = (V b).mem := fun b => by subst hU2; rfl
  have uS : ∀ b, (U2 b).sp = C := fun b => by subst hU2; exact vS b
  have uP : ∀ b, (U2 b).pc = errPutAddr := fun b => by
    subst hU2; dsimp only; rw [vP b]; unfold errPutAddr; rfl
  have uF : ∀ b, (U2 b).status = .Running ∧ (U2 b).dit = true ∧ (U2 b).os = (U b).os ∧
      (U2 b).tpidrEl0 = (U b).tpidrEl0 ∧ (U2 b).vregs = (U b).vregs ∧
      (U2 b).fpsr = (U b).fpsr ∧ (U2 b).exclFails = (U b).exclFails := by
    intro b
    have h := vF b
    subst hU2; exact h
  have u30 : ∀ b, (U2 b).regs.read 30#5 = 0x1003acc#64 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rw [vP b]; rfl
  have u0 : ∀ b, ((U2 b).regs.read 0).setWidth 32 = BitVec.ofNat 32 30 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have u2 : ∀ b, ((U2 b).regs.read 2).setWidth 32 = BitVec.ofNat 32 117 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have uLo : ∀ i : BitVec 5, i.toNat ≤ 4 → (U2 false).regs.read i = (U2 true).regs.read i := by
    intro i hi
    have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
    subst hU2
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [vP false, vP true]
  have uK : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 →
      (U2 b).regs.read i = (V b).regs.read i := by
    intro b i h5 h29 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    subst hU2
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, h29, h30, ↓reduceIte]
  have wrU : ∀ b, Wrote (stackBelow p.stackLo B) (U b).mem (U2 b).mem := fun b => by
    rw [uM b]; exact wrM b
  -- the call
  have hq1 : ∀ b, Quiet (GWO p (methShape p) (U b)) (U b) (U2 b) := by
    intro b
    refine ⟨fun a ha => ⟨(wrU b).perm a, (wrU b).vm a, (wrU b).rd a ?_⟩,
      fun a _ => ⟨(wrU b).perm a, (wrU b).vm a⟩, (uF b).2.2.1, (uF b).2.2.2.1⟩
    intro h
    exact ha (Or.inl (Or.inl (by rw [hUsp b]; exact h)))
  have hspU : ∀ b, (U2 b).sp.toNat ≤ (U b).sp.toNat := fun b => by
    rw [uS b, hUsp b]; omega
  have hsec' : ∀ b a, (secG p B).mem a → p.sec.mem a ∨ GWO p (methShape p) (U b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl (by rw [hUsp b]; exact h)))
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secG p B).regs i := by
    rintro i hi ⟨h, -⟩; omega
  have h30' : ¬ (secG p B).regs 30 := by
    rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact h30s h
  refine reach_call (hErr.put env) (putArgs p (secG p B) 30 117)
    uP (fun b => (uF b).1) (fun b => imageLoaded_wrote (s := U b) (hU.il b)
      (wrU b) hWimg) ?_ (fun b => ?_) ?_
    (fun b => by rw [uS b]; have := hsp0 b; rw [hUsp b] at this; omega) (fun b w s' h => h.1.1.1)
    (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [uP b, show (U2 b).regs.read 30 = (U2 b).regs.read 30#5 from rfl, u30 b] at h
      exact absurd h (by decide)
    · rw [(uF b).1] at h; cases h
    · rw [(uF b).1] at h; cases h
  · refine ⟨(wrU b).envOk hWimg (uF b).2.2.2.1 (hU.env b),
      (uF b).2.1, by rw [uS b]; exact halC, by
        show (U2 b).regs.read 30#5 ∈ _
        rw [u30 b]; exact returnSites_put_method,
      errCallPre_ofO hH hErr (hA b) hobj rfl (hq1 b) (hspU b)
        (by rw [uS b]; unfold errStackNeed; omega) (hsec' b) h30' 30 117, u0 b, u2 b,
      (show (30 : Nat) < 2 ^ 32 by decide), (show (117 : Nat) < 2 ^ 32 by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [uS, uS], by rw [uP, uP],
      by rw [(uF false).2.2.2.1, (uF true).2.2.2.1]; exact ltp,
      by rw [(uF false).2.2.2.2.2.1, (uF true).2.2.2.2.2.1]; exact lfpsr,
      by rw [(uF false).2.1, (uF true).2.1],
      by rw [(uF false).2.2.2.2.2.2, (uF true).2.2.2.2.2.2]; exact lexcl,
      by rw [(uF false).1, (uF true).1],
      by rw [(uF false).2.2.1, (uF true).2.2.1]; exact los⟩
    · have hlt := i.isLt
      rcases Nat.lt_or_ge i.toNat 5 with h | h
      · exact uLo i (by omega)
      · have hs : ¬ p.sec.regs i := fun h' => hi ⟨h, Or.inr h'⟩
        have h29 : 29 < i.toNat := by
          rcases Nat.lt_or_ge 29 i.toNat with h' | h'
          · exact h'
          · exact absurd ⟨h, Or.inl h'⟩ hi
        rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
        · have : i = 30#5 := by bv_omega
          subst this; rw [u30, u30]
        · have : i = 31#5 := by bv_omega
          subst this
          rw [uK false _ (by decide) (by decide) (by decide), uK true _ (by decide) (by decide)
            (by decide), vR false _ (by decide), vR true _ (by decide)]
          exact lreg _ hs
    · rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvlo i hi
    · rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvhi i hi
    · rw [(wrU false).perm, (wrU true).perm]; exact lperm a
    · rw [(wrU false).vm, (wrU true).vm]; exact lvm a
    · have hns : ¬ stackBelow p.stackLo B a := fun h => ha (Or.inr h)
      rw [(wrU false).rd a hns, (wrU true).rd a hns]
      exact lmem a (fun h => ha (Or.inl h))
  -- after the put
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have tS : ∀ b, (T b).sp = C := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = 0x1003acc#64 := fun b => ((habi b).2.1).trans (u30 b)
  have tD : ∀ b, (T b).dit = true := fun b => ((hpT b).2.1).trans (uF b).2.1
  have tK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (U2 b).regs.read i := fun b i h1 h2 => (habi b).2.2.2.1 i h1 h2
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  have notfp : ∀ b a, stackBelow p.stackLo B a → C.toNat ≤ a.toNat →
      ¬ HeapCallFp env p.L p.stackLo (U2 b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha hge
    have hoth := hstk false a (by rw [hUsp false]; exact ha)
    have hni := env.others_offImage a hoth
    rintro (⟨-, h, -⟩ | h | h | h | h | h)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; rw [uS b] at h; omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · obtain ⟨e, he, hin⟩ := h
      exact (((hlive false).2 e (hOL e he)).2 a hin).2.1 hoth
  have tRd : ∀ b x, C.toNat ≤ x.toNat → x.toNat + 8 ≤ B.toNat →
      (T b).mem.read64 x = (U2 b).mem.read64 x := by
    intro b x h1 h2
    refine read64_congr (P := fun a => stackBelow p.stackLo B a ∧ C.toNat ≤ a.toNat)
      (fun a ha => ((hpost b).1.2.1 a (notfp b a ha.1 ha.2)).2.2) x ?_
    intro i hi
    have e := toNat_add_of_q806x x i (by omega)
    refine ⟨?_, by rw [e]; omega⟩
    unfold stackBelow; rw [e]; omega
  have tRw : ∀ b o, o + 8 ≤ 16 → RwN (T b).mem (C + BitVec.ofNat 64 o) 8 := by
    intro b o ho i hi
    have hs : stackBelow p.stackLo B (C + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstkC (o + i) (by omega)
    have h' := (hpost b).1.2.2.1 _ (Or.inl (hstk false _ (by rw [hUsp false]; exact hs)))
    exact isRw_congr ⟨h'.1.trans ((wrU b).perm _), h'.2.trans ((wrU b).vm _)⟩
      (hrwC b o 8 ho i hi)
  have tC8 : (C + 8#64).toNat = C.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have aCC : Apart C 8 (C + 8#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have tvC0 : ∀ b, (T b).mem.read64 C = (U b).regs.read 29#5 := fun b => by
    rw [tRd b C (Nat.le_refl _) (by omega), uM b, vM b, read64_write64_apart _ _ _ _ aCC,
      read64_write64_same]
  have tvC8 : ∀ b, (T b).mem.read64 (C + 8#64) = ret := fun b => by
    rw [tRd b _ (by rw [tC8]; omega) (by rw [tC8]; omega), uM b, vM b, read64_write64_same]
  have hgT : ∀ b, Code (T b).mem ∧ (T b).status = .Running ∧ (T b).dit = true := fun b =>
    ⟨code_of_loaded_q806x (hilT b), (habi b).1, tD b⟩
  -- mov w0, wzr
  refine stepA_q806x 0x1003acc#64 0x2acc (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT tP (fun b => hra b _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- ldp x29, x30, [sp], #16
  refine stepLdpPost 0x1003ad0#64 0x2ad0 29#5 30#5 0x10#64 C
    (fun b => (U b).regs.read 29#5) (fun _ => ret)
    (by rfl) rfl (by omega) (by omega) rfl rfl
    (fun b => hgT b) (fun b => by show (T b).pc + 4#64 = _; rw [tP b]; rfl)
    (fun b => hra b _ (by decide)) tS
    (fun b => spAligned_of' (by show (T b).sp.toNat % 16 = 0; rw [tS b]; exact halC))
    (fun b => by rw [eC0]; exact tRw b 0 (by omega)) (fun b => tRw b 8 (by omega))
    (fun b => tvC0 b) (fun b => tvC8 b) ?_
    (fun b => by rw [eCB]; have := hsp0 b; rw [hUsp b] at this; omega)
  -- ret
  refine stepA_q806x 0x1003ad4#64 0x2ad4 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hgT b) (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  refine reach_named fun T' hT' => ?_
  have t'M : ∀ b, (T' b).mem = (T b).mem := fun b => by subst hT'; rfl
  have t'S : ∀ b, (T' b).sp = B := fun b => by subst hT'; exact eCB
  have t'P : ∀ b, (T' b).pc = ret := fun b => by
    subst hT'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have t'F : ∀ b, (T' b).status = .Running ∧ (T' b).dit = true ∧ (T' b).os = (T b).os ∧
      (T' b).tpidrEl0 = (T b).tpidrEl0 ∧ (T' b).vregs = (T b).vregs ∧
      (T' b).fpsr = (T b).fpsr ∧ (T' b).exclFails = (T b).exclFails ∧
      (T' b).pstate = (T b).pstate := fun b => by
    subst hT'; exact ⟨(habi b).1, tD b, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have t'R : ∀ b (i : BitVec 5), (T' b).regs.read i = if i = 30#5 then ret
      else if i = 29#5 then (U b).regs.read 29#5 else if i = 0#5 then 0#64
      else (T b).regs.read i := fun b i => by
    subst hT'; simp only [rd_write_q806x]
  have t'K : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T' b).regs.read i = (U b).regs.read i := by
    intro b i h1 h2
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h1
    have n30 : i ≠ 30#5 := by rintro rfl; simp at h2
    rw [t'R, if_neg n30]
    by_cases e29 : i = 29#5
    · rw [if_pos e29, e29]
    rw [if_neg e29, if_neg n0, tK b i h1 h2, uK b i (by omega) e29 n30,
      vR b i (by rintro rfl; simp at h1)]
  have hY := hlT
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  have hdec : decide (p.k1 ≤ 16) = false := by simp; omega
  refine h T' (N, errPush p.Q (errPack 30 117))
    (fun b => imageLoaded_wrote (s := T b) (A := fun _ => False) (hilT b)
      (by rw [t'M b]; exact Wrote.refl_q806x _ _) (fun _ h => h.elim)) ?_ fun b => ?_
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_,
      fun a ha => ?_, by rw [t'S, t'S], by rw [t'P, t'P],
      by rw [(t'F false).2.2.2.1, (t'F true).2.2.2.1]; exact ttp,
      by rw [(t'F false).2.2.2.2.2.1, (t'F true).2.2.2.2.2.1]; exact tfpsr,
      by rw [(t'F false).2.1, (t'F true).2.1],
      by rw [(t'F false).2.2.2.2.2.2.1, (t'F true).2.2.2.2.2.2.1]; exact texcl,
      by rw [(t'F false).1, (t'F true).1],
      by rw [(t'F false).2.2.1, (t'F true).2.2.1]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases e0 : i = 0#5
      · subst e0; rw [t'R, t'R]; simp
      have h19 : 19 ≤ i.toNat := by
        rcases Nat.lt_or_ge i.toNat 19 with h' | h'
        · exact absurd (Or.inr ⟨by omega, e0⟩) hi
        · exact h'
      rcases Nat.lt_or_ge i.toNat 30 with h' | h'
      · rw [t'K false i h19 (by omega), t'K true i h19 (by omega)]; exact lreg i hs
      by_cases e30 : i = 30#5
      · subst e30; rw [t'R, t'R]; simp
      have e31 : i = 31#5 := by
        have : i.toNat = 31 := by
          rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
          · exact absurd (by bv_omega) e30
          · exact e
        bv_omega
      subst e31
      rw [t'R, t'R]
      simp only [show (31#5 : BitVec 5) ≠ 30#5 by decide, show (31#5 : BitVec 5) ≠ 29#5 by decide,
        show (31#5 : BitVec 5) ≠ 0#5 by decide, if_false]
      refine treg _ ?_
      rintro (⟨-, h | h⟩ | ⟨h, -⟩)
      · exact absurd h (by decide)
      · exact hs h
      · exact absurd h (by decide)
    · have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
      rw [(t'F false).2.2.2.2.1, (t'F true).2.2.2.2.1, (habi false).2.2.2.2 i h8.1 h8.2,
        (habi true).2.2.2.2 i h8.1 h8.2, (uF false).2.2.2.2.1, (uF true).2.2.2.2.1]
      exact lvlo i (fun h => hi (Or.inl h))
    · rw [t'M, t'M]; exact tperm a
    · rw [t'M, t'M]; exact tvm a
    · rw [t'M, t'M]
      refine tmem a ?_
      rintro ((h | h) | h)
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inl (by rw [← hB]; exact h))))
      · refine ha (Or.inr (Or.inr (Or.inl ?_)))
        have h' : stackBelow p.stackLo (U2 false).sp a := h
        unfold stackBelow at h' ⊢
        rw [uS] at h'
        rw [← hB]; omega
  · have hq' : Quiet (GWO p (methShape p) (U b)) (T b) (T' b) :=
      ⟨fun a _ => by rw [t'M b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [t'M b]; exact ⟨rfl, rfl⟩,
        (t'F b).2.2.1, (t'F b).2.2.2.1⟩
    have hret : AbiReturn (U b) (T' b) :=
      ⟨(t'F b).1, by rw [t'P b]; exact (hU.x30 b).symm, by rw [t'S b, hUsp b], fun i h1 h2 => t'K b i h1 h2,
        fun i h1 h2 => by
          rw [(t'F b).2.2.2.2.1, (habi b).2.2.2.2 i h1 h2, (uF b).2.2.2.2.1]⟩
    obtain ⟨hpost', hek⟩ :=
      apiPost_putO hH hErr (hA b) hobj (hq1 b) (hspU b) (hpost b) (hpT b).1 hq' hret
    refine ⟨hek, (t'F b).2.1.trans (hU.dit b).symm, hpost', ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    rw [hdec]; unfold retInt boolInt
    rw [show (T' b).regs.read 0 = (T' b).regs.read 0#5 from rfl, t'R]
    simp

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.MethC
/-!
# q798 `new`: the method, `tag_len ≤ 16` (success)

```
1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
1003aa0 cmp x8, #17; b.lo 1003ad8                       ; taken
1003ad8 cmp x2, #32; b.ne ...                           ; not taken
1003ae0 ldp q1, q0, [x1]; strb w8, [x0, #0x238]; stur q0, [x0, #0x18]; stur q1, [x0, #8]
1003af0 mov w0, #1; ret
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem meth_C {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {ret : BitVec 64} {s₀ U : Bool → State}
    {Q : (Bool → State) → Prop} (hU : MethIn HInv EInv env p ret U)
    (hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (s₀ b).regs.read 30)
    (hk16 : p.k1 ≤ 16) (h : MethCont HInv EInv env p k s₀ U Q) :
    Reach k s₀ U Q := by
  have hA := hU.A
  have hobj := hU.obj
  have hk32 := hU.k32
  have h0 : p.q ≠ 0#64 := hobj.1
  have hb := obj_bound hH (hA false) hobj
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have harg := fun b => meth_args (hA b)
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hobjF : ∀ b a, CtxObj p.q a → IsRw (U b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
    intro b a ha
    obtain ⟨_, e, he, _, hine⟩ := hobj
    exact ((hlive b).2 e he).2 a (hine a ha)
  let W : BitVec 64 → Prop := CtxObj p.q
  have hWimg : ∀ a, W a → ¬ InImage a := fun a h => (hobjF false a h).2.2
  have hcode := fun b => code_of_loaded_q806x (hU.il b)
  have he16 : effTagLen p.k1 ≤ 16 := (effTagLen_le p.k1).2 hk16
  obtain ⟨T8, hT8⟩ : ∃ T8 : BitVec 64, T8 = BitVec.ofNat 64 (effTagLen p.k1) := ⟨_, rfl⟩
  have hkf := fun b => meth_key_facts (hA b) hk32
  have hq568 : CtxObj p.q (p.q + 0x238#64) := ctxObj_add h0 hb (i := 568) (by unfold ctxSize; omega)
  have hInQ16 : ∀ o, o + 16 ≤ 576 → InSet W (p.q + BitVec.ofNat 64 o) 16 := by
    intro o ho i hi
    rw [add_add_ofNat]
    exact ctxObj_add h0 hb (by unfold ctxSize; omega)
  have hrwQ16 : ∀ b o, o + 16 ≤ 576 → RwN (U b).mem (p.q + BitVec.ofNat 64 o) 16 := by
    intro b o ho i hi
    rw [add_add_ofNat]
    exact (hobjF b _ (ctxObj_add h0 hb (by unfold ctxSize; omega))).1
  let M6 : Bool → Memory := fun b =>
    ((((U b).mem.write8 (p.q + 0x238#64) (T8.truncate 8)).write128 (p.q + 0x18#64)
      ((U b).mem.read128 (p.key.1 + 16#64))).write128 (p.q + 8#64) ((U b).mem.read128 p.key.1))
  have wA : ∀ b, Wrote W (U b).mem ((U b).mem.write8 (p.q + 0x238#64) (T8.truncate 8)) :=
    fun b => wrote_then8 _ (Wrote.refl_q806x _ _) hq568 (hobjF b _ hq568).1
  have wB : ∀ b, Wrote W (U b).mem (((U b).mem.write8 (p.q + 0x238#64)
      (T8.truncate 8)).write128 (p.q + 0x18#64) ((U b).mem.read128 (p.key.1 + 16#64))) :=
    fun b => wrote_then128 _ (wA b) (hInQ16 24 (by omega)) (hrwQ16 b 24 (by omega))
  have wC : ∀ b, Wrote W (U b).mem (M6 b) :=
    fun b => wrote_then128 _ (wB b) (hInQ16 8 (by omega)) (hrwQ16 b 8 (by omega))
  have hUc : ∀ b, Code (U b).mem := hcode
  -- cmp x3, #0
  refine stepA_q806x 0x1003a94#64 0x2a94 (.addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 3#5) (~~~((0#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) hU.pc
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- mov w8, #16
  refine stepA_q806x 0x1003a98#64 0x2a98 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0010#16 0)
    (fun _ t => { t with regs := t.regs.write 8#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- csel x8, x8, x3, eq
  refine stepA_q806x 0x1003a9c#64 0x2a9c (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 3#5) .EQ)
    (fun _ t => { t with regs := t.regs.write 8#5 T8, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_csel _ _ _ _ _ rfl rfl rfl]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.2.2.1, len64,
      csel_tag _ hU.k1, hT8]
  -- cmp x8, #17
  refine stepA_q806x 0x1003aa0#64 0x2aa0 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0x011#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~((0x011#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.lo (taken)
  have hT8n : T8.toNat = effTagLen p.k1 := by
    rw [hT8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine stepA_q806x 0x1003aa4#64 0x2aa4 (.bCond .CC 0x34#64)
    (fun _ t => { t with pc := t.pc + 0x34#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, cc_sub]
    try rw [if_pos (by rw [hT8n]; simp; omega)]
  -- cmp x2, #32
  refine stepA_q806x 0x1003ad8#64 0x2ad8 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x020#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 2#5) (~~~((0x020#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.ne (not taken)
  have hx2 : ∀ b, (U b).regs.read 2#5 = 32#64 := fun b => by rw [(harg b).2.2.1, hk32]; rfl
  refine stepA_q806x 0x1003adc#64 0x2adc (.bCond .NE 0x1c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, z_sub, hx2 b]
    try rfl
  -- ldp q1, q0, [x1]
  have hkr : ∀ b j, j < 32 → IsReadable (U b).mem (p.key.1 + BitVec.ofNat 64 j) := fun b j hj =>
    ((hkf b).2 j hj).1
  refine stepLdpQ 0x1003ae0#64 0x2ae0 1#5 0#5 (.Offset (.gpr 1#5) 0#64) p.key.1
    (fun b => (U b).mem.read128 p.key.1) (fun b => (U b).mem.read128 (p.key.1 + 16#64))
    (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => rfl) (fun b => rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((1#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.1, BitVec.add_zero]
  · exact canRead_r fun i hi => hkr b i (by omega)
  · refine canRead_r fun i hi => ?_
    have := hkr b (16 + i) (by omega)
    rw [← add_add_ofNat] at this
    exact this
  -- strb w8, [x0, #0x238]
  refine stepStr_q806x 0x1003ae4#64 0x2ae4 .B8 (.gpr 8#5) (.Offset (.gpr 0#5) 0x238#64)
    (p.q + 0x238#64) (fun _ => T8) (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => rwN1 (hobjF b _ hq568).1)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
      try rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).1]
  -- name the state after the tag byte
  refine reach_named fun V hV => ?_
  have vM : ∀ b, (V b).mem = (U b).mem.write8 (p.q + 0x238#64) (T8.truncate 8) := fun b => by
    subst hV; rfl
  have vP : ∀ b, (V b).pc = 0x1003ae8#64 := fun b => by subst hV; rfl
  have vF : ∀ b, (V b).status = .Running ∧ (V b).dit = true ∧ (V b).os = (U b).os ∧
      (V b).tpidrEl0 = (U b).tpidrEl0 ∧ (V b).fpsr = (U b).fpsr ∧
      (V b).exclFails = (U b).exclFails ∧ (V b).sp = (U b).sp := fun b => by
    subst hV; exact ⟨hU.st b, hU.dit b, rfl, rfl, rfl, rfl, rfl⟩
  have vV : ∀ b, (V b).vregs = (((U b).vregs.write 1#5 ((U b).mem.read128 p.key.1)).write 0#5
      ((U b).mem.read128 (p.key.1 + 16#64))) := fun b => by subst hV; rfl
  have v0 : ∀ b, (V b).regs.read 0#5 = p.q := fun b => by
    subst hV; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).1]
  have vR : ∀ b (i : BitVec 5), i ≠ 8#5 → (V b).regs.read i = (U b).regs.read i := fun b i hi => by
    subst hV; simp only [rd_write_q806x, hi, ↓reduceIte]
  have vC : ∀ b, Code (V b).mem := fun b => by rw [vM b]; exact code_wrote_q806x (hcode b) (wA b) hWimg
  -- stur q0, [x0, #0x18]
  refine stepStrQ 0x1003ae8#64 0x2ae8 0#5 (.UnscaledOffset (.gpr 0#5) 0x18#64) (p.q + 0x18#64)
    (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨vC b, (vF b).1, (vF b).2.1⟩) vP
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => by rw [vM b]; exact (wA b).rwN_q806x (hrwQ16 b 24 (by omega)))
    (fun b => (U b).mem.read128 (p.key.1 + 16#64))
    (fun b => by rw [vV b]; exact vread_write_eq _ _ _) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp), v0 b]
  -- stur q1, [x0, #8]
  have wB' : ∀ b, Wrote W (U b).mem ((V b).mem.write128 (p.q + 0x18#64)
      ((U b).mem.read128 (p.key.1 + 16#64))) := fun b => by rw [vM b]; exact wB b
  refine stepStrQ 0x1003aec#64 0x2aec 1#5 (.UnscaledOffset (.gpr 0#5) 0x8#64) (p.q + 8#64)
    (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨code_wrote_q806x (hcode b) (wB' b) hWimg, (vF b).1, (vF b).2.1⟩)
    (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => (wB' b).rwN_q806x (hrwQ16 b 8 (by omega))) (fun b => (U b).mem.read128 p.key.1)
    (fun b => by
      show (V b).vregs.read 1#5 = _
      rw [vV b]; exact (vread_write_ne' _ _ _ _ (by decide)).trans (vread_write_eq _ _ _)) ?_
  · show evalAddrMode { V b with mem := _, pc := _ } _ = _
    simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp), v0 b]
  -- name the state after the key stores
  refine reach_named fun X hX => ?_
  have xM : ∀ b, (X b).mem = M6 b := fun b => by subst hX; show _ = _; simp only [vM b]; rfl
  have xP : ∀ b, (X b).pc = 0x1003af0#64 := fun b => by subst hX; rfl
  have xF : ∀ b, (X b).status = .Running ∧ (X b).dit = true ∧ (X b).os = (U b).os ∧
      (X b).tpidrEl0 = (U b).tpidrEl0 ∧ (X b).fpsr = (U b).fpsr ∧
      (X b).exclFails = (U b).exclFails ∧ (X b).sp = (U b).sp ∧ (X b).vregs = (V b).vregs ∧
      (X b).regs = (V b).regs := fun b => by
    subst hX; exact ⟨(vF b).1, (vF b).2.1, (vF b).2.2.1, (vF b).2.2.2.1, (vF b).2.2.2.2.1,
      (vF b).2.2.2.2.2.1, (vF b).2.2.2.2.2.2, rfl, rfl⟩
  have xC : ∀ b, Code (X b).mem := fun b => by rw [xM b]; exact code_wrote_q806x (hcode b) (wC b) hWimg
  -- mov w0, #1
  refine stepA_q806x 0x1003af0#64 0x2af0 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨xC b, (xF b).1, (xF b).2.1⟩) xP
    (fun b => hra b _ (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- ret
  refine stepA_q806x 0x1003af4#64 0x2af4 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨xC b, (xF b).1, (xF b).2.1⟩)
    (fun b => by show (X b).pc + 4#64 = _; rw [xP b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sM : ∀ b, (S' b).mem = M6 b := fun b => by subst hS'; exact xM b
  have sR : ∀ b (i : BitVec 5), (S' b).regs.read i =
      if i = 0#5 then BitVec.zeroExtend 64 (0x0001#16 : BitVec 16)
      else if i = 8#5 then T8 else (U b).regs.read i := fun b i => by
    subst hS'
    show ((X b).regs.write 0#5 _).read i = _
    rw [(xF b).2.2.2.2.2.2.2.2]
    by_cases e0 : i = 0#5
    · subst e0; simp [rd_write_q806x]
    by_cases e8 : i = 8#5
    · subst e8; subst hV; simp [rd_write_q806x]
    rw [rd_write_q806x, if_neg e0, if_neg e0, if_neg e8, vR b i e8]
  have F : FinI U S' W := by
    refine ⟨fun b => by rw [sM b]; exact wC b, fun b => ?_, fun b i hi => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, ?_,
      fun b i hi => ?_⟩
    · subst hS'; exact (xF b).1.trans (hU.st b).symm
    · have n0 : i ≠ 0#5 := by rintro rfl; simp at hi
      have n1 : i ≠ 1#5 := by rintro rfl; simp at hi
      subst hS'
      show (X b).vregs.read i = _
      rw [(xF b).2.2.2.2.2.2.2.1, vV b, vread_write_ne' _ _ _ _ n0, vread_write_ne' _ _ _ _ n1]
    · subst hS'; exact (xF b).2.2.2.1
    · subst hS'; exact (xF b).2.2.2.2.1
    · subst hS'; exact (xF b).2.1.trans (hU.dit b).symm
    · subst hS'; exact (xF b).2.2.2.2.2.1
    · subst hS'; exact (xF b).2.2.1
    · subst hS'; exact (xF b).2.2.2.2.2.2.1
    · subst hS'
      show ((X b).regs.write 0#5 (BitVec.zeroExtend 64 (0x0001#16 : BitVec 16))).read 30#5 = _
      rw [rd_write_q806x, if_neg (by decide), (xF b).2.2.2.2.2.2.2.2, vR b _ (by decide)]
    · rw [sR, sR, if_pos rfl, if_pos rfl]
    · have n0 : i ≠ 0#5 := by rintro rfl; simp at hi
      have n8 : i ≠ 8#5 := by rintro rfl; simp at hi
      rw [sR, if_neg n0, if_neg n8]
  have hWG : ∀ b a, W a → GWO p (methShape p) (U b) a := fun b a h => Or.inr h
  refine h S' ([], p.Q) (fun b => imageLoaded_wrote (hU.il b) (F.wrote b) hWimg)
    (finI_lowEq F hU.low h30s (fun a h => Or.inr (Or.inr (Or.inl h)))) fun b => ?_
  obtain ⟨hpost, hek⟩ := apiPost_quietO hH hErr (hA b) hobj (finI_quiet F (hWG b) b)
    (finI_abi F b (hU.st b))
  have hdec : decide (p.k1 ≤ 16) = true := by simp [hk16]
  refine ⟨hek, F.dit b, hpost, ?_, fun _ => rfl, fun _ => ?_⟩
  · rw [hdec]; unfold retInt boolInt
    rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, sR, if_pos rfl]
    rfl
  · refine ⟨h0, hb, fun h => absurd h (by simp), fun _ => ⟨?_, ?_, ?_, he16, show 1 ≤ effTagLen p.k1 by unfold effTagLen; split <;> omega⟩⟩
    · rw [sM b]; show (M6 b).read64 p.q = _
      simp only [M6]
      rw [obj_store_read64', hU.aead b]
    · rw [sM b]
      show readBytes (M6 b) (p.q + 8#64) 32 = readBytes (U b).mem p.key.1 p.key.2
      rw [hk32]
      unfold readBytes
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.1 hj
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      simp only [M6]
      rw [key_store _ _ _ _ j hj']
    · rw [sM b]; show ((M6 b).read8 (p.q + 0x238#64)).toNat = _
      simp only [M6]
      rw [tag_store, BitVec.toNat_setWidth, hT8n]
      omega

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewBase
/-!
# q798 `new` (`EVP_AEAD_CTX_new`): the plan and the shared pieces

Frame `B = sp - 64`: `[B]` x29, `[B+8]` x30, `[B+16]` x23, `[B+32]` x22, `[B+40]` x21,
`[B+48]` x20, `[B+56]` x19; then `x22 = aead`, `x21 = key`, `x20 = key_len`, `x19 = tag_len`.

1. `NewPro`: the prologue, `OPENSSL_malloc(576)` (`OsslOk.malloc`: a fresh block `(u - 8, 584)`,
   never null, so `cbz x0` falls through), `memset(u, 0, 576)` (`MemOk.memset`), `x23 = u`:
   the states `NewMid` at 0x10051b4.
2. From `NewMid`, `ldr x8, [x22, #8]` is the method (non-null), `ldrb w9, [x22]` is 32:
   - `key_len ≠ 32`: `ERR_put_error(30, 0, 120, ..., 87)` (`NewA`);
   - else `ctx->aead = aead`, `blr x8`: the method (`reach_meth`, `MethB`/`MethC`) on the
     parameter `newP p u 4` (`ApiPre` of `methShape` at the call), then `cbz w0`;
   - failure (`NewTail`): `str xzr, [u]`, `OPENSSL_free(u)` (`OsslOk.free`, the block's index
     `L.length`), `x0 = 0`;
   - the epilogue restores the frame (`NewEpi`) and `NewFin` assembles `ApiPost` with the
     credits: success keeps the block (`K = [(u - 8, 584)]`), failure refunds it.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem malloc_site : (0x10051a0#64 : BitVec 64) ∈ returnSites osslMallocAddr := by decide +kernel
theorem memset_site : (0x10051b4#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel
theorem put_site_new : (0x1005224#64 : BitVec 64) ∈ returnSites errPutAddr := by decide +kernel
theorem free_site_new : (0x1005230#64 : BitVec 64) ∈ returnSites osslFreeAddr := by decide +kernel

theorem osK_trans {s₀ s₁ s₂ : State} (h₁ : OsK s₀ s₁) (h₂ : OsK s₁ s₂) : OsK s₀ s₂ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h₂
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

theorem osK_of_eq {s₀ s : State} (h : s.os = s₀.os) : OsK s₀ s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewPro1
/-!
# q798 `new`: the prologue, up to `bl OPENSSL_malloc`

```
1005174 stp x29, x30, [sp, #-64]!; stp x22, x21, [sp, #32]; mov x22, x0; mov w0, #576
1005184 str x23, [sp, #16]; mov x29, sp; mov x21, x1; stp x20, x19, [sp, #48]
1005194 mov x19, x3; mov x20, x2
100519c bl OPENSSL_malloc
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem frameMem_reads (m : Memory) (B v29 v30 v22 v21 v23 v20 v19 : BitVec 64)
    (hB : B.toNat + 64 ≤ 2 ^ 48) :
    let F := frameMem m B v29 v30 v22 v21 v23 v20 v19
    F.read64 B = v29 ∧ F.read64 (B + 8#64) = v30 ∧ F.read64 (B + 0x10#64) = v23 ∧
    F.read64 (B + 0x20#64) = v22 ∧ F.read64 (B + 0x28#64) = v21 ∧
    F.read64 (B + 0x30#64) = v20 ∧ F.read64 (B + 0x38#64) = v19 := by
  have t : ∀ o, o ≤ 64 → (B + BitVec.ofNat 64 o).toNat = B.toNat + o := fun o ho =>
    toNat_add_of_q806x _ _ (by omega)
  have e28 : B + 0x20#64 + 8#64 = B + 0x28#64 := by bv_omega
  have e38 : B + 0x30#64 + 8#64 = B + 0x38#64 := by bv_omega
  have a : ∀ o o', o + 8 ≤ o' ∨ o' + 8 ≤ o → o ≤ 56 → o' ≤ 56 →
      Apart (B + BitVec.ofNat 64 o) 8 (B + BitVec.ofNat 64 o') 8 := by
    intro o o' h h1 h2
    exact apart_of_lt (by rw [t o (by omega)]; omega) (by rw [t o' (by omega)]; omega)
      (by rw [t o (by omega), t o' (by omega)]; omega)
  have aB : ∀ o', 8 ≤ o' → o' ≤ 56 → Apart B 8 (B + BitVec.ofNat 64 o') 8 := fun o' h1 h2 =>
    apart_of_lt (by omega) (by rw [t o' (by omega)]; omega) (Or.inl (by rw [t o' (by omega)]; omega))
  simp only [frameMem, e28, e38]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read64_write64_apart _ _ _ _ (aB 56 (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (aB 48 (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (aB 16 (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (aB 40 (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (aB 32 (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (aB 8 (by omega) (by omega)),
      read64_write64_same]
  · rw [read64_write64_apart _ _ _ _ (a 8 56 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 8 48 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 8 16 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 8 40 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 8 32 (by omega) (by omega) (by omega)),
      read64_write64_same]
  · rw [read64_write64_apart _ _ _ _ (a 16 56 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 16 48 (by omega) (by omega) (by omega)),
      read64_write64_same]
  · rw [read64_write64_apart _ _ _ _ (a 32 56 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 32 48 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 32 16 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 32 40 (by omega) (by omega) (by omega)),
      read64_write64_same]
  · rw [read64_write64_apart _ _ _ _ (a 40 56 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 40 48 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (a 40 16 (by omega) (by omega) (by omega)),
      read64_write64_same]
  · rw [read64_write64_apart _ _ _ _ (a 48 56 (by omega) (by omega) (by omega)),
      read64_write64_same]
  · rw [read64_write64_same]

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewPro2
/-!
# q798 `new`: `OPENSSL_malloc(576)` and `memset(u, 0, 576)`, to `NewMid`

```
100519c bl OPENSSL_malloc      ; OsslOk.malloc: a fresh block (u - 8, 584), u ≠ 0
10051a0 cbz x0, 1005234        ; not taken
10051a4 mov w1, wzr; mov w2, #576; mov x23, x0
10051b0 bl memset              ; MemOk.memset
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem hook_not_heapStatic {a : BitVec 64} (h : OsslHookBytes a) : ¬ HeapStatic a := by
  simp only [OsslHookBytes, HeapStatic, InRange, osslHooksAddr, mallocCtxAddr, mallocLockAddr,
    mallocReplacedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hook_not_errno {a : BitVec 64} (h : OsslHookBytes a) : ¬ InErrno a := by
  simp only [OsslHookBytes, InErrno, InRange, osslHooksAddr, errnoAddr, BitVec.toNat_ofNat] at *
  omega

theorem inImage_of_writable' {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  simp only [InWritableImage, InRange, InImage, BitVec.toNat_ofNat] at h ⊢
  omega

theorem envOk_kept' {s s' : State} (h : EnvOk s) (hk : EnvKept s s') : EnvOk s' :=
  envOk_of h hk.1
    (fun a ha hrw => isRw_of_kept (hk.2.1 a (inImage_of_writable' ha)).1
      (hk.2.1 a (inImage_of_writable' ha)).2 hrw)
    (fun a ha => hk.2.2 a (Or.inr (Or.inr (Or.inl ha))))

set_option maxHeartbeats 16000000 in
theorem new_pro2 {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State} {Q : (Bool → State) → Prop}
    (hil : ∀ b, ImageLoaded (pair s₁ s₂ b))
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    {S : Bool → State} (hS : AtMalloc p (pair s₁ s₂) S)
    (hcont : ∀ U u, AtMset HInv EInv env p (pair s₁ s₂) U u → Reach k (pair s₁ s₂) U Q) :
    Reach k (pair s₁ s₂) S Q := by
  have hE : ∀ b, EnvOk (pair s₁ s₂ b) := fun b => (hpre b).1
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hA := fun b => (hpre b).2.2.2.2.1
  have hq0 : p.q = 0#64 := (hpre false).2.2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q806x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have harg := fun b => new_args_q806x (hA b)
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hsecm : ∀ a, p.sec.mem a → CallerMem env p.L p.O a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA false
    exact h
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := by
    intro b; cases b
    · rfl
    · exact lsp.symm
  have hlo : p.stackLo.toNat + 32704 ≤ B.toNat := by unfold ctxStackNeed at hsp0; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have hSsp : ∀ b, (S b).sp = B := fun b => by rw [hS.sp b, hB]
  have hsbB : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (pair s₁ s₂ b).sp a := by
    intro b a ha; unfold stackBelow at ha ⊢; rw [hspeq b]; omega
  have hframeB : ∀ o, o < 64 → stackBelow p.stackLo (pair s₁ s₂ false).sp (B + BitVec.ofNat 64 o) := by
    intro o ho; unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  let W : BitVec 64 → Prop := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a
  have hWimg : ∀ a, W a → ¬ InImage a := fun a h => env.others_offImage a (hstk false a h)
  have wS : ∀ b, Wrote W (pair s₁ s₂ b).mem (S b).mem := by
    intro b
    rw [hS.mem b]
    unfold frameMem
    have hIn : ∀ o, o + 8 ≤ 64 → InSet W (B + BitVec.ofNat 64 o) 8 := by
      intro o ho i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hframeB (o + i) (by omega)
    have hrwS : ∀ o, o + 8 ≤ 64 → RwN (pair s₁ s₂ b).mem (B + BitVec.ofNat 64 o) 8 := by
      intro o ho i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ((hstkOk b).2.2 _ (by rw [hspeq b]; exact hframeB (o + i) (by omega))).1
    have i0 : InSet W B 8 := by simpa using hIn 0 (by omega)
    have r0 : RwN (pair s₁ s₂ b).mem B 8 := by simpa using hrwS 0 (by omega)
    rw [← hB, show B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 40 by bv_omega,
      show B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 56 by bv_omega,
      show B + 0x10#64 = B + BitVec.ofNat 64 16 from rfl,
      show B + 0x20#64 = B + BitVec.ofNat 64 32 from rfl,
      show B + 0x30#64 = B + BitVec.ofNat 64 48 from rfl,
      show B + 8#64 = B + BitVec.ofNat 64 8 from rfl]
    exact (((((((Wrote.refl_q806x W _).then64_q806x _ i0 r0).then64_q806x _
      (hIn 8 (by omega)) (hrwS 8 (by omega))).then64_q806x _ (hIn 32 (by omega))
      (hrwS 32 (by omega))).then64_q806x _ (hIn 40 (by omega)) (hrwS 40 (by omega))).then64_q806x _
      (hIn 16 (by omega)) (hrwS 16 (by omega))).then64_q806x _ (hIn 48 (by omega))
      (hrwS 48 (by omega))).then64_q806x _ (hIn 56 (by omega)) (hrwS 56 (by omega))
  have hqS : ∀ b, Quiet (GW p (newShape p) (pair s₁ s₂ b)) (pair s₁ s₂ b) (S b) := by
    intro b
    refine ⟨fun a ha => ⟨(wS b).perm a, (wS b).vm a, (wS b).rd a ?_⟩,
      fun a _ => ⟨(wS b).perm a, (wS b).vm a⟩, hS.os b, hS.tp b⟩
    intro hw; exact ha (Or.inl (by rw [hspeq b]; exact hw))
  have hilS : ∀ b, ImageLoaded (S b) := fun b =>
    imageLoaded_wrote (s := pair s₁ s₂ b) (hil b) (wS b) hWimg
  have hhook : ∀ b, OsslHooksOff (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hBlt : B.toNat < (pair s₁ s₂ false).sp.toNat := by omega
  refine reach_call (hOs.malloc env) (mallocArgs p (pair s₁ s₂ false).sp) hS.pc hS.st hilS
    (fun b => ?_) (fun b => ?_) ?_ (fun b => by rw [hSsp b, hspeq b]; exact hBlt)
    (fun b w s' h => h.1.1.1) (fun T1 w1 hcs1 hil1 hl1 hp1 => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hS.pc b, show (S b).regs.read 30 = (S b).regs.read 30#5 from rfl, hS.x30 b] at h
      exact absurd h (by decide)
    · rw [hS.st b] at h; cases h
    · rw [hS.st b] at h; cases h
  · have hst := hstkOk b
    have hAb := hA b
    obtain ⟨_, _, _, hph, hcn, hby, _, hal8, _⟩ := hAb
    refine ⟨(wS b).envOk hWimg (hS.tp b) (hE b), hS.dit b, by rw [hSsp b]; exact hal, by
        show (S b).regs.read 30#5 ∈ _; rw [hS.x30 b]; exact malloc_site, ?_, hS.x0 b,
        by show ctxSize + 8 < 2 ^ 64; unfold ctxSize; omega, hal8 (ctxSize + 8) (by simp [newShape]), ?_, ?_, ?_⟩
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · exact hH.frame _ _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
          (heapFrame_of_quiet hH (hA b) (fun a h => h) (hqS b))
      · rintro a (h | h)
        · rcases hsecm a h with h' | h'
          · exact Or.inl h'.1
          · exact Or.inr h'
        · exact Or.inr (hstk false a h)
      · rintro (⟨h, -⟩ | h)
        · simp at h
        · exact (harg b).2.2.2.2 0 (by decide) h
      · rintro (⟨-, h⟩ | h)
        · simp at h
        · exact h30s h
      · refine ⟨?_, ?_, fun a ha => ?_⟩
        · show p.stackLo.toNat + heapStackNeed ≤ (S b).sp.toNat
          rw [hSsp b]; unfold heapStackNeed; omega
        · show (S b).sp.toNat ≤ 2 ^ 48; rw [hSsp b]; omega
        · change stackBelow p.stackLo (S b).sp a at ha
          rw [hSsp b] at ha
          have h' := hsbB b a ha
          exact ⟨(wS b).isRw (hst.2.2 a h').1, (hst.2.2 a h').2⟩
      · intro a ha
        change stackBelow p.stackLo (S b).sp a at ha
        rw [hSsp b] at ha
        exact hstk b a (hsbB b a ha)
      · intro a ha
        have hni : ¬ W a := fun h => hWimg a h (hook_image ha)
        obtain ⟨h1, h2⟩ := hhook b a ha
        exact ⟨isReadable_congr ⟨(wS b).perm a, (wS b).vm a⟩ h1, by rw [(wS b).rd a hni]; exact h2⟩
      · rintro a ha (h | h)
        · rcases hsecm a h with ⟨⟨f, hf, hin⟩, -⟩ | h'
          · exact (((hlive false).2 f hf).2 a hin).2.2 (hook_image ha)
          · exact env.others_offImage a h' (hook_image ha)
        · exact env.others_offImage a (hstk false a h) (hook_image ha)
      · refine ⟨?_, ?_, fun a ha => ?_⟩
        · show p.stackLo.toNat + osslStackNeed ≤ (S b).sp.toNat
          rw [hSsp b]; unfold osslStackNeed heapStackNeed; omega
        · show (S b).sp.toNat ≤ 2 ^ 48; rw [hSsp b]; omega
        · change stackBelow p.stackLo (S b).sp a at ha
          rw [hSsp b] at ha
          have h' := hsbB b a ha
          exact ⟨(wS b).isRw (hst.2.2 a h').1, (hst.2.2 a h').2⟩
    · show mallocPhysCost (ctxSize + 8) ≤ p.b
      simp [apiPhys, newShape] at hph; omega
    · show mapCountCost (ctxSize + 8) ≤ p.n
      simp [apiCount, newShape] at hcn; omega
    · show mapByteCost (ctxSize + 8) ≤ p.t
      simp [apiBytes, newShape] at hby; omega
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hSsp, hSsp],
      by rw [hS.pc, hS.pc], by rw [hS.tp, hS.tp]; exact ltp, by rw [hS.fpsr, hS.fpsr]; exact lfpsr,
      by rw [hS.dit, hS.dit], by rw [hS.excl, hS.excl]; exact lexcl, by rw [hS.st, hS.st],
      by rw [hS.os, hS.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h' => hi (Or.inr h')
      have hlt := i.isLt
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 30 ∨ i.toNat = 31 ∨
        (3 ≤ i.toNat ∧ i.toNat ≤ 29)) with e | e | e | e | e | e
      · have : i = 0#5 := by bv_omega
        subst this; rw [hS.x0, hS.x0]
      · have : i = 1#5 := by bv_omega
        subst this; rw [hS.x1, hS.x1]
      · have : i = 2#5 := by bv_omega
        subst this; rw [hS.x2, hS.x2]
      · have : i = 30#5 := by bv_omega
        subst this; rw [hS.x30, hS.x30]
      · have : i = 31#5 := by bv_omega
        subst this
        rw [hS.keep false _ (Or.inr (Or.inr rfl)), hS.keep true _ (Or.inr (Or.inr rfl))]
        exact lreg _ hs
      · exact absurd (Or.inl e) hi
    · show ((S false).vregs.read i).extractLsb' 0 64 = ((S true).vregs.read i).extractLsb' 0 64
      rw [hS.vregs, hS.vregs]; exact lvlo i (fun h => hi (Or.inl h))
    · show (S false).mem.perm a = (S true).mem.perm a
      rw [(wS false).perm, (wS true).perm]; exact lperm a
    · show (S false).mem.vmMeta a = (S true).mem.vmMeta a
      rw [(wS false).vm, (wS true).vm]; exact lvm a
    · show (S false).mem.read8 a = (S true).mem.read8 a
      have hnW : ¬ W a := fun h => ha (Or.inr h)
      rw [(wS false).rd a hnW, (wS true).rd a hnW]
      exact lmem a (fun h => ha (Or.inl h))
  -- after `OPENSSL_malloc`
  have pT := fun b => (hp1 b).2.2
  have abi := fun b => (pT b).1.1
  have t1P : ∀ b, (T1 b).pc = 0x10051a0#64 := fun b => (abi b).2.1.trans (hS.x30 b)
  have t1S : ∀ b, (T1 b).sp = B := fun b => (abi b).2.2.1.trans (hSsp b)
  have t1R : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T1 b).regs.read i = (S b).regs.read i :=
    fun b => (abi b).2.2.2.1
  have hg1 : Good T1 := fun b =>
    ⟨code_of_loaded_q806x (hil1 b), (abi b).1, (hp1 b).2.1.trans (hS.dit b)⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (T1 false).regs.read 0#5 := ⟨_, rfl⟩
  have t1x0 : ∀ b, (T1 b).regs.read 0#5 = u := by
    intro b; cases b
    · exact hu.symm
    · rw [hu]; refine (hl1.1 0#5 ?_).symm
      rintro ((⟨h, -⟩ | h) | ⟨-, h⟩)
      · simp at h
      · exact (harg false).2.2.2.2 0 (by decide) h
      · exact h rfl
  have hfr1 : ∀ b, FreshBlock env.others p.L (T1 b).mem (u - 8#64) (ctxSize + 8) := by
    intro b; have := (pT b).2.1; rw [show (T1 b).regs.read 0 = (T1 b).regs.read 0#5 from rfl,
      t1x0 b] at this; exact this
  have hu0 : u ≠ 0#64 := by
    intro e; subst e
    have h2 := (hfr1 false).2.2.2.1
    exact absurd h2 (by decide)
  -- cbz x0 (not taken)
  refine stepA_q806x 0x10051a0#64 0x41a0 (.cbz .W64 false (.gpr 0#5) 0x94#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hg1 t1P (fun b => hra b _ (by decide))
    (fun b => exec_cbz_nz' _ _ _ rfl (by rw [t1x0 b]; exact hu0)) ?_
  -- mov w1, wzr
  refine stepA_q806x 0x10051a4#64 0x41a4 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hg1 (fun b => by simp only [t1P b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movwzr _ _ rfl) ?_
  -- mov w2, #576
  refine stepA_q806x 0x10051a8#64 0x41a8 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0240#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0240#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hg1 (fun b => by simp only [t1P b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov x23, x0
  refine stepA_q806x 0x10051ac#64 0x41ac (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hg1 (fun b => by simp only [t1P b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- bl memset
  refine stepA_q806x 0x10051b0#64 0x41b0 (.bl 0x8650#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x8650#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hg1 (fun b => by simp only [t1P b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U hU => ?_
  have uM : ∀ b, (U b).mem = (T1 b).mem := fun b => by subst hU; rfl
  have uS : ∀ b, (U b).sp = B := fun b => by subst hU; exact t1S b
  have uP : ∀ b, (U b).pc = memsetAddr := fun b => by
    subst hU; dsimp only; rw [t1P b]; rfl
  have uF : ∀ b, (U b).status = (T1 b).status ∧ (U b).dit = (T1 b).dit ∧ (U b).os = (T1 b).os ∧
      (U b).tpidrEl0 = (T1 b).tpidrEl0 ∧ (U b).vregs = (T1 b).vregs := fun b => by
    subst hU; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have uR : ∀ b (i : BitVec 5), i ≠ 1#5 → i ≠ 2#5 → i ≠ 23#5 → i ≠ 30#5 →
      (U b).regs.read i = (T1 b).regs.read i := by
    intro b i n1 n2 n23 n30
    subst hU; simp only [rd_write_q806x, n1, n2, n23, n30, if_false]
  have u0 : ∀ b, (U b).regs.read 0#5 = u := fun b =>
    (uR b _ (by decide) (by decide) (by decide) (by decide)).trans (t1x0 b)
  have u1 : ∀ b, (U b).regs.read 1#5 = 0#64 := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have u2 : ∀ b, (U b).regs.read 2#5 = len64 ctxSize := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have u23 : ∀ b, (U b).regs.read 23#5 = u := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact t1x0 b
  have u30 : ∀ b, (U b).regs.read 30#5 = 0x10051b4#64 := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rw [t1P b]; rfl
  have uRS : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 →
      (U b).regs.read i = (S b).regs.read i := fun b i h1 h2 h23 =>
    (uR b i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1) h23
      (by rintro rfl; simp at h2)).trans (t1R b i h1 h2)
  have mf1 := fun b => (pT b).1.2.1
  have pk1 := fun b => (pT b).1.2.2.1
  have hnfp : ∀ b a, ¬ HeapCallFp env p.L p.stackLo (pair s₁ s₂ b) (fun _ => False) a →
      ¬ HeapCallFp env p.L p.stackLo (S b) (fun _ => False) a := by
    rintro b a hn (h | h | h | h | h)
    · exact hn (Or.inl h)
    · exact hn (Or.inr (Or.inl h))
    · rw [hSsp b] at h; exact hn (Or.inr (Or.inr (Or.inl (hsbB b a h))))
    · exact hn (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact h.elim
  have hWs : ∀ b a, W a → stackBelow p.stackLo (pair s₁ s₂ b).sp a := fun b a h => by
    rw [hspeq b]; exact h
  have hEI : ∀ b, EInv env p.O p.Q (S b) := by
    intro b
    obtain ⟨_, hEI0, _⟩ := hA b
    have hfr := errFrame_of_quiet (N := []) hH (hA b) (fun a h => by
      obtain ⟨e, he, _⟩ := h; simp at he) (hqS b)
    exact hErr.frame _ _ _ _ _ hEI0 (by simpa using hfr)
  obtain ⟨mreg, mvlo, mvhi, mfl, mperm, mvm, mmem, msp, mpc, mtp, mfpsr, mdit, mexcl, mst, mos⟩ :=
    hl1
  refine hcont U u ⟨uP, fun b => (uF b).1.trans (abi b).1,
    fun b => (uF b).2.1.trans ((hp1 b).2.1.trans (hS.dit b)),
    fun b => imageLoaded_of_mem (hil1 b) (uM b), fun b => ?_, fun b => by rw [uS b, hB], u0, u1, u2,
    u30, fun b => (uRS b _ (by decide) (by decide) (by decide)).trans (hS.x19 b),
    fun b => (uRS b _ (by decide) (by decide) (by decide)).trans (hS.x20 b),
    fun b => (uRS b _ (by decide) (by decide) (by decide)).trans (hS.x21 b),
    fun b => (uRS b _ (by decide) (by decide) (by decide)).trans (hS.x22 b), u23,
    fun b i h1 h2 => ?_, fun b i h1 h2 => ?_, fun b a ha => ?_, fun b => by rw [uM b]; exact hfr1 b,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b a ha => ?_, fun b a ha => ?_,
    fun b => osK_trans (osK_of_eq (hS.os b)) (osK_trans (pT b).1.2.2.2 (osK_of_eq (uF b).2.2.1)),
    ?_⟩
  · refine envKept_trans ⟨hS.tp b, fun a _ => ⟨(wS b).perm a, (wS b).vm a⟩,
      fun a ha => (wS b).rd a (fun h => hWimg a h (frozen_image ha))⟩
      (envKept_trans (hp1 b).1 ⟨(uF b).2.2.2.1, fun a _ => by rw [uM b]; exact ⟨rfl, rfl⟩,
        fun a _ => by rw [uM b]⟩)
  · have hne : i ≠ 23#5 := by rintro rfl; simp at h1
    rw [uRS b i (by omega) (by omega) hne]
    exact hS.keep b i (Or.inr (Or.inl ⟨by omega, h2⟩))
  · rw [(uF b).2.2.2.2, (abi b).2.2.2.2 i h1 h2, hS.vregs b]
  · rw [uM b]
    rw [← hB] at ha
    have hn : ¬ HeapCallFp env p.L p.stackLo (S b) (fun _ => False) a := by
      have hst : stackBelow p.stackLo (pair s₁ s₂ false).sp a := by
        unfold InRange at ha; unfold stackBelow; omega
      have ho := hstk false a hst
      have hni := env.others_offImage a ho
      rintro (⟨-, h, -⟩ | h | h | h | h)
      · exact h ho
      · exact hni (heapStatic_image h)
      · rw [hSsp b] at h; unfold InRange at ha; unfold stackBelow at h; omega
      · exact hni (errno_image h)
      · exact h
    rw [(mf1 b a hn).2.2, hS.mem b]
  · have := (pT b).2.2.1
    rw [show (T1 b).regs.read 0 = (T1 b).regs.read 0#5 from rfl, t1x0 b] at this
    rw [readLe_congr 8 _ (fun i _ => by rw [uM b])]; exact this
  · have := (pT b).2.2.2
    rw [show (T1 b).regs.read 0 = (T1 b).regs.read 0#5 from rfl, t1x0 b] at this
    refine hH.frame _ _ _ _ _ _ _ _ this ⟨fun a => by rw [uM b]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [uM b], by rw [(uF b).2.2.1], by rw [(uF b).2.2.1], ?_, (uF b).2.2.2.1⟩
    show (U b).os.physMemAvail = (T1 b).os.physMemAvail; rw [(uF b).2.2.1]
  · have e1 : ErrFrame p.O (S b) (T1 b) := by
      refine ⟨fun a ha => mf1 b a ?_, (hp1 b).1.1⟩
      rcases ha with hs | ⟨e, heO, hin⟩
      · have hi := errStatic_image hs
        rintro (⟨-, -, h⟩ | h | h | h | h)
        · exact h hi
        · exact errStatic_not_heapStatic hs h
        · rw [hSsp b] at h; exact env.others_offImage a (hstk b a (hsbB b a h)) hi
        · exact errStatic_not_errno hs h
        · exact h
      · have hf := ((hlive b).2 e (hOL e heO)).2 a hin
        rintro (⟨h, -, -⟩ | h | h | h | h)
        · exact h ⟨e, hOL e heO, hin⟩
        · exact hf.2.2 (heapStatic_image h)
        · rw [hSsp b] at h; exact hf.2.1 (hstk b a (hsbB b a h))
        · exact hf.2.2 (errno_image h)
        · exact h
    refine hErr.frame _ _ _ _ _ (hErr.frame _ _ _ _ _ (hEI b) e1) ⟨fun a _ => ?_, (uF b).2.2.2.1⟩
    rw [uM b]; exact ⟨rfl, rfl, rfl⟩
  · have hn := ha
    have hnW : ¬ W a := fun h => hn (Or.inr (Or.inr (Or.inl (hWs b a h))))
    rw [uM b, (mf1 b a (hnfp b a hn)).1, (mf1 b a (hnfp b a hn)).2.1, (mf1 b a (hnfp b a hn)).2.2,
      (wS b).perm, (wS b).vm, (wS b).rd a hnW]
    exact ⟨rfl, rfl, rfl⟩
  · have := pk1 b a (ha.elim Or.inl (fun h => Or.inr ⟨h, id⟩))
    rw [uM b, this.1, this.2, (wS b).perm, (wS b).vm]
    exact ⟨rfl, rfl⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [uS, uS],
      by rw [uP, uP], by rw [(uF false).2.2.2.1, (uF true).2.2.2.1]; exact mtp,
      by subst hU; exact mfpsr, by rw [(uF false).2.1, (uF true).2.1]; exact mdit,
      by subst hU; exact mexcl, by rw [(uF false).1, (uF true).1]; exact mst,
      by rw [(uF false).2.2.1, (uF true).2.2.1]; exact mos⟩
    · show (U false).regs.read i = (U true).regs.read i
      by_cases e1 : i = 1#5
      · subst e1; rw [u1, u1]
      by_cases e2 : i = 2#5
      · subst e2; rw [u2, u2]
      by_cases e30 : i = 30#5
      · subst e30; rw [u30, u30]
      have e23 : i ≠ 23#5 := by rintro rfl; exact hi (Or.inl ⟨by decide, by decide⟩)
      rw [uR false i e1 e2 e23 e30, uR true i e1 e2 e23 e30]
      refine mreg i ?_
      rintro (h | ⟨h1, h2⟩)
      · exact hi h
      · have : ¬ (3 ≤ i.toNat ∧ i.toNat ≤ 29) := fun h => hi (Or.inl h)
        have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
        rcases this with e | e | e
        · exact h2 (by bv_omega)
        · exact e1 (by bv_omega)
        · exact e2 (by bv_omega)
    · show ((U false).vregs.read i).extractLsb' 0 64 = ((U true).vregs.read i).extractLsb' 0 64
      rw [(uF false).2.2.2.2, (uF true).2.2.2.2]
      exact mvlo i (fun h => hi (h.elim id Or.inr))
    · show (U false).mem.perm a = (U true).mem.perm a
      rw [uM, uM]; exact mperm a
    · show (U false).mem.vmMeta a = (U true).mem.vmMeta a
      rw [uM, uM]; exact mvm a
    · show (U false).mem.read8 a = (U true).mem.read8 a
      rw [uM, uM]
      refine mmem a ?_
      rintro (h | h)
      · exact ha h
      · change stackBelow p.stackLo (S false).sp a at h
        rw [hSsp false] at h
        exact ha (Or.inr (hsbB false a h))

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewPro3
/-!
# q798 `new`: `memset(u, 0, 576)` (`MemOk.memset`), from `AtMset` to `NewMid`

```
10051b0 bl memset              ; the output (u, 576) lies in the fresh block (u - 8, 584)
10051b4 ...                    ; NewMid
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem new_mset {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State} {Q : (Bool → State) → Prop}
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    {U : Bool → State} {u : BitVec 64} (hU : AtMset HInv EInv env p (pair s₁ s₂) U u)
    (hcont : ∀ M, NewMid HInv EInv env p (pair s₁ s₂) M u → Reach k (pair s₁ s₂) M Q) :
    Reach k (pair s₁ s₂) U Q := by
  have hE : ∀ b, EnvOk (pair s₁ s₂ b) := fun b => (hpre b).1
  have hA := fun b => (hpre b).2.2.2.2.1
  have harg := fun b => new_args_q806x (hA b)
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := by
    intro b; cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.1.symm
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have uS : ∀ b, (U b).sp = B := fun b => by rw [hU.sp b, hB]
  have hsbB : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (pair s₁ s₂ b).sp a := by
    intro b a ha; unfold stackBelow at ha ⊢; rw [hspeq b]; omega
  -- the block
  have hf0 := hU.fresh false
  have hu8 : u.toNat = (u - 8#64).toNat + 8 := by
    have := hf0.2.2.2.1; unfold ctxSize at this; bv_omega
  have hinB : ∀ a, InBuf (u, ctxSize) a → InRange (u - 8#64) (ctxSize + 8) a := by
    intro a ha; unfold InBuf InRange at ha; unfold InRange; simp only at ha; omega
  have hfr : ∀ b a, InBuf (u, ctxSize) a →
      IsRw (U b).mem a ∧ ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a := fun b a ha =>
    (hU.fresh b).2.2.2.2 a (hinB a ha)
  have hout : ∀ a, PlainOut (setShape (msetArgs p (pair s₁ s₂ false).sp u)) a →
      InBuf (u, ctxSize) a := by
    rintro a ⟨x, hx, h⟩
    simp [setShape, msetArgs] at hx; subst hx; exact h
  have hstB : ∀ (_b : Bool) a, stackBelow p.stackLo B a → env.others a := fun _ a h =>
    hstk false a (hsbB false a h)
  refine reach_call hM.memset (msetArgs p (pair s₁ s₂ false).sp u) hU.pc hU.st hU.il
    (fun b => ?_) (fun b => ?_) hU.low (fun b => by rw [uS b, hspeq b]; omega)
    (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hU.st b] at h; cases h
    · rw [hU.st b] at h; cases h
  · refine ⟨envOk_kept' (hE b) (hU.ek b), hU.dit b, by rw [uS b]; exact hal,
      by show (U b).regs.read 30#5 ∈ _; rw [hU.x30 b]; exact memset_site, ?_, ?_⟩
    · refine ⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [setShape])⟩, by simp [setShape],
        by simp [setShape], by simp [setShape], fun i hi h => ?_, fun h => ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · have : i = 0 := by simp [setShape, msetArgs] at hi; omega
        subst this
        exact hU.x0 b
      · have : i.toNat < 3 := by simpa [setShape] using hi
        rcases h with ⟨h, -⟩ | h
        · omega
        · exact (harg false).2.2.2.2 i (by omega) h
      · rcases h with ⟨-, h⟩ | h
        · exact absurd h (by decide)
        · exact h30s h
      · intro x hx
        simp [setShape, msetArgs] at hx
        subst hx
        have := hf0.2.2.2.1
        exact ⟨by show ctxSize < 2 ^ 64; unfold ctxSize; omega,
          by show u.toNat + ctxSize ≤ 2 ^ 64; unfold ctxSize at this ⊢; omega⟩
      · intro x hx; simp [setShape] at hx
      · intro x hx a ha
        simp [setShape, msetArgs] at hx; subst hx
        exact (hfr b a ha).1
      · intro x hx a ha hs
        simp [setShape, msetArgs] at hx
        subst hx
        rw [uS b] at hs
        exact (hfr b a ha).2.2.1 (hstB b a hs)
      · intro x hx a ha hf
        simp [setShape, msetArgs] at hx; subst hx
        exact (hfr b a ha).2.2.2 (frozen_image hf)
      · refine ⟨by show p.stackLo.toNat + 256 ≤ (U b).sp.toNat; rw [uS b]; unfold ctxStackNeed at hsp0; omega,
          by rw [uS b]; omega, fun a ha => ?_⟩
        rw [uS b] at ha
        have h' := hsbB b a ha
        have hk := hU.pk b a (Or.inl (hstk b a h'))
        exact ⟨isRw_of_kept hk.1 hk.2 ((hstkOk b).2.2 a h').1, ((hstkOk b).2.2 a h').2⟩
    · refine ⟨?_, hU.x2 b⟩
      show ((U b).regs.read 1#5).setWidth 8 = 0#8
      rw [hU.x1 b]; rfl
  -- after `memset`
  have pp := fun b => (hpT b).2.2.1
  have tS : ∀ b, (T b).sp = B := fun b => (pp b).1.2.2.1.trans (uS b)
  have tR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i :=
    fun b => (pp b).1.2.2.2.1
  have tMF : ∀ b a, ¬ InBuf (u, ctxSize) a → ¬ stackBelow p.stackLo B a →
      (T b).mem.perm a = (U b).mem.perm a ∧ (T b).mem.vmMeta a = (U b).mem.vmMeta a ∧
      (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a h1 h2
    refine (pp b).2.1 a ?_
    rintro (h | h)
    · exact h1 (hout a h)
    · rw [uS b] at h; exact h2 h
  have tPK : ∀ b a, (T b).mem.perm a = (U b).mem.perm a ∧ (T b).mem.vmMeta a = (U b).mem.vmMeta a :=
    fun b a => (pp b).2.2.1 a trivial
  have tOs : ∀ b, (T b).os = (U b).os := fun b => (pp b).2.2.2.1
  have tTp : ∀ b, (T b).tpidrEl0 = (U b).tpidrEl0 := fun b => (pp b).2.2.2.2.1
  have hek : ∀ b, EnvKept (pair s₁ s₂ b) (T b) := fun b => envKept_trans (hU.ek b) (hpT b).1
  -- the frame bytes
  have hB48 : B.toNat + 64 ≤ 2 ^ 48 := by omega
  have hTF : ∀ b a, InRange B 64 a → (T b).mem.read8 a =
      (frameMem (pair s₁ s₂ b).mem B ((pair s₁ s₂ b).regs.read 29#5)
        ((pair s₁ s₂ b).regs.read 30#5) ((pair s₁ s₂ b).regs.read 22#5)
        ((pair s₁ s₂ b).regs.read 21#5) ((pair s₁ s₂ b).regs.read 23#5)
        ((pair s₁ s₂ b).regs.read 20#5) ((pair s₁ s₂ b).regs.read 19#5)).read8 a := by
    intro b a ha
    have hst : stackBelow p.stackLo (pair s₁ s₂ false).sp a := by
      unfold InRange at ha; unfold stackBelow; unfold ctxStackNeed at hsp0; omega
    have ho := hstk false a hst
    rw [(tMF b a (fun h => (hfr b a h).2.2.1 ho)
      (by unfold InRange at ha; unfold stackBelow; omega)).2.2]
    have := hU.frame b a (by rw [← hB]; exact ha)
    rw [← hB] at this
    exact this
  have hrd : ∀ b (o : Nat), o + 8 ≤ 64 → (T b).mem.read64 (B + BitVec.ofNat 64 o) =
      (frameMem (pair s₁ s₂ b).mem B ((pair s₁ s₂ b).regs.read 29#5)
        ((pair s₁ s₂ b).regs.read 30#5) ((pair s₁ s₂ b).regs.read 22#5)
        ((pair s₁ s₂ b).regs.read 21#5) ((pair s₁ s₂ b).regs.read 23#5)
        ((pair s₁ s₂ b).regs.read 20#5) ((pair s₁ s₂ b).regs.read 19#5)).read64
        (B + BitVec.ofNat 64 o) := by
    intro b o ho
    refine read64_congr (P := InRange B 64) (hTF b) _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InRange
    rw [toNat_add_of_q806x _ _ (by omega)]
    omega
  have FR := fun b => frameMem_reads (pair s₁ s₂ b).mem B ((pair s₁ s₂ b).regs.read 29#5)
        ((pair s₁ s₂ b).regs.read 30#5) ((pair s₁ s₂ b).regs.read 22#5)
        ((pair s₁ s₂ b).regs.read 21#5) ((pair s₁ s₂ b).regs.read 23#5)
        ((pair s₁ s₂ b).regs.read 20#5) ((pair s₁ s₂ b).regs.read 19#5) hB48
  have hrd0 : ∀ b, (T b).mem.read64 B = _ := fun b => by
    simpa using hrd b 0 (by omega)
  refine hcont T ⟨fun b => (pp b).1.2.1.trans (hU.x30 b), fun b => (pp b).1.1,
    fun b => (hpT b).2.1.trans (hU.dit b), hilT, fun b => envOk_kept' (hE b) (hek b),
    fun b => by rw [tS b, hB],
    fun b => (tR b _ (by decide) (by decide)).trans (hU.r19 b),
    fun b => (tR b _ (by decide) (by decide)).trans (hU.r20 b),
    fun b => (tR b _ (by decide) (by decide)).trans (hU.r21 b),
    fun b => (tR b _ (by decide) (by decide)).trans (hU.r22 b),
    fun b => (tR b _ (by decide) (by decide)).trans (hU.r23 b),
    fun b i h1 h2 => (tR b i (by omega) (by omega)).trans (hU.keep b i h1 h2),
    fun b i h1 h2 => ((pp b).1.2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2),
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b a ha => ?_, fun b a ha => ?_,
    fun b => osK_trans (hU.os b) (osK_of_eq (tOs b)), hek, ?_⟩
  · rw [← hB, hrd0 b]; exact (FR b).1
  · rw [← hB, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hrd b 8 (by omega)]
    exact (FR b).2.1
  · rw [← hB, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hrd b 16 (by omega)]
    exact (FR b).2.2.1
  · rw [← hB, show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, hrd b 32 (by omega)]
    exact (FR b).2.2.2.1
  · rw [← hB, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, hrd b 40 (by omega)]
    exact (FR b).2.2.2.2.1
  · rw [← hB, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, hrd b 48 (by omega)]
    exact (FR b).2.2.2.2.2.1
  · rw [← hB, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, hrd b 56 (by omega)]
    exact (FR b).2.2.2.2.2.2
  · obtain ⟨f1, f2, f3, f4, f5⟩ := hU.fresh b
    exact ⟨f1, f2, f3, f4, fun a ha => ⟨isRw_of_kept (tPK b a).1 (tPK b a).2 (f5 a ha).1,
      (f5 a ha).2⟩⟩
  · rw [readLe_congr 8 _ (fun i hi => ?_)]
    · exact hU.hdr b
    · have hin : InRange (u - 8#64) (ctxSize + 8) (u - 8#64 + BitVec.ofNat 64 i) := by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; unfold ctxSize; omega
      have hno := ((hU.fresh b).2.2.2.2 _ hin).2.2.1
      refine (tMF b _ ?_ (fun h => hno (hstB b _ h))).2.2
      unfold InBuf InRange; simp only; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  · refine hH.frame _ _ _ _ _ _ _ _ (hU.hinv b) ⟨fun a => tPK b a, fun a hL ho _ => ?_,
      by rw [tOs b], by rw [tOs b], ?_, tTp b⟩
    · refine (tMF b a (fun h => hL ⟨blkOf u, by simp, hinB a h⟩) (fun h => ho (hstB b a h))).2.2
    · show (T b).os.physMemAvail = (U b).os.physMemAvail; rw [tOs b]
  · refine hErr.frame _ _ _ _ _ (hU.einv b) ⟨fun a ha => tMF b a ?_ ?_, tTp b⟩
    · intro hb
      have hf := hfr b a hb
      rcases ha with hs | ⟨e, heO, hin⟩
      · exact hf.2.2.2 (errStatic_image hs)
      · exact hf.2.1 ⟨e, hOL e heO, hin⟩
    · intro hs
      have ho := hstB b a hs
      rcases ha with h | ⟨e, heO, hin⟩
      · exact env.others_offImage a ho (errStatic_image h)
      · exact (((hlive b).2 e (hOL e heO)).2 a hin).2.1 ho
  · have h0 := hU.mf b a ha
    have h1 := tMF b a (fun h => ha (Or.inl ⟨(hfr b a h).2.1, (hfr b a h).2.2.1, (hfr b a h).2.2.2⟩))
      (fun h => ha (Or.inr (Or.inr (Or.inl (hsbB b a h)))))
    rw [h1.1, h1.2.1, h1.2.2]; exact h0
  · have h0 := hU.pk b a ha
    rw [(tPK b a).1, (tPK b a).2]; exact h0
  · refine lowEqMono ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial,
      fun a h => ?_⟩ hlT
    · rcases h with (⟨h1, h2⟩ | h) | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr h
      · refine Or.inl ⟨?_, by omega⟩
        rcases Nat.eq_zero_or_pos i.toNat with e | e
        · exact absurd (by bv_omega) h2
        · omega
    · rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    · rcases h with ⟨h | h, -⟩ | h
      · exact Or.inl h
      · exact Or.inr h
      · change stackBelow p.stackLo (U false).sp a at h
        rw [uS false] at h
        exact Or.inr (hsbB false a h)

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewEpi
/-!
# q798 `new`: the epilogue at 0x1005234, shared by every path

```
1005234 ldp x20, x19, [sp, #48]
1005238 ldr x23, [sp, #16]
100523c ldp x22, x21, [sp, #32]
1005240 ldp x29, x30, [sp], #64
1005244 ret
```
`AtEpi`: the states at 0x1005234 with `x0 = x` (the object, or zero), the frame slots intact, and
what every path established (`fin`: `NewPost` for any state with the same memory that returns).
`new_epi`: from there the runs reach `NewQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 8000000 in
theorem new_epi {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    {E : Bool → State} {w : Live × List (BitVec 32)} {x : BitVec 64}
    (hE : AtEpi HInv EInv env p (pair s₁ s₂) E w x) :
    Reach k (pair s₁ s₂) E (NewQ HInv EInv env p (pair s₁ s₂)) := by
  have hA := fun b => (hpre b).2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q806x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := by
    intro b; cases b
    · rfl
    · exact lsp.symm
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have eS : ∀ b, (E b).sp = B := fun b => by rw [hE.sp b, hB]
  have hsp : ∀ b, (pair s₁ s₂ b).sp = B + 64#64 := by
    intro b; rw [hspeq b, hB]; bv_omega
  have hstkB : ∀ o, o < 64 → stackBelow p.stackLo (pair s₁ s₂ false).sp (B + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; unfold ctxStackNeed at hsp0; omega
  have hrwS : ∀ b o, o + 8 ≤ 64 → RwN (E b).mem (B + BitVec.ofNat 64 o) 8 := by
    intro b o h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkB (o + i) (by omega)
    have hs' := hs
    rw [← hspeq b] at hs'
    exact isRw_of_kept (hE.sk b _ hs).1 (hE.sk b _ hs).2 ((hstkOk b).2.2 _ hs').1
  have hgE : ∀ b, Code (E b).mem ∧ (E b).status = .Running ∧ (E b).dit = true := fun b =>
    ⟨code_of_loaded_q806x (hE.il b), hE.st b, hE.dit b⟩
  have e8 : (B + 8#64) = B + BitVec.ofNat 64 8 := rfl
  have e16 : (B + 0x10#64) = B + BitVec.ofNat 64 16 := rfl
  have e24 : (B + 0x10#64 + 8#64) = B + BitVec.ofNat 64 24 := by bv_omega
  have e32 : (B + 0x20#64) = B + BitVec.ofNat 64 32 := rfl
  have e40 : (B + 0x20#64 + 8#64) = B + BitVec.ofNat 64 40 := by bv_omega
  have e40' : (B + 0x28#64) = B + 0x20#64 + 8#64 := by bv_omega
  have e48 : (B + 0x30#64) = B + BitVec.ofNat 64 48 := rfl
  have e56 : (B + 0x30#64 + 8#64) = B + BitVec.ofNat 64 56 := by bv_omega
  have e56' : (B + 0x38#64) = B + 0x30#64 + 8#64 := by bv_omega
  have hf0 := hE.f0; have hf8 := hE.f8; have hf16 := hE.f16; have hf32 := hE.f32
  have hf40 := hE.f40; have hf48 := hE.f48; have hf56 := hE.f56
  rw [← hB] at hf0 hf8 hf16 hf32 hf40 hf48 hf56
  rw [e40'] at hf40
  rw [e56'] at hf56
  -- ldp x20, x19, [sp, #48]
  refine stepLdp 0x1005234#64 0x4234 20#5 19#5 (.Offset .sp 0x30#64) (B + 0x30#64)
    (fun b => (pair s₁ s₂ b).regs.read 20#5) (fun b => (pair s₁ s₂ b).regs.read 19#5)
    (by rfl) rfl (by omega) (by omega) rfl rfl hgE hE.pc (fun b => hra b _ (by decide))
    (fun b => by
      simp only [checkAddrSPAligned]
      exact spAligned_of' (by rw [eS b]; exact hal))
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, eS b])
    (fun b => by rw [e48]; exact hrwS b 48 (by omega))
    (fun b => by rw [e56]; exact hrwS b 56 (by omega)) hf48 hf56 ?_
  -- ldr x23, [sp, #16]
  refine stepLdr 0x1005238#64 0x4238 .W64 .X64 23#5 (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 23#5) (by rfl) rfl (by omega) (by omega) rfl
    hgE (fun b => rfl) (fun b => hra b _ (by decide))
    (fun b => by
      simp only [checkAddrSPAligned]
      exact spAligned_of' (by show (E b).sp.toNat % 16 = 0; rw [eS b]; exact hal))
    (fun b => by simp only [evalAddrMode, CpuState.readReg64]; rw [eS b])
    (fun b => by rw [e16]; exact hrwS b 16 (by omega))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [hf16 b]) ?_
  -- ldp x22, x21, [sp, #32]
  refine stepLdp 0x100523c#64 0x423c 22#5 21#5 (.Offset .sp 0x20#64) (B + 0x20#64)
    (fun b => (pair s₁ s₂ b).regs.read 22#5) (fun b => (pair s₁ s₂ b).regs.read 21#5)
    (by rfl) rfl (by omega) (by omega) rfl rfl hgE (fun b => rfl) (fun b => hra b _ (by decide))
    (fun b => by
      simp only [checkAddrSPAligned]
      exact spAligned_of' (by show (E b).sp.toNat % 16 = 0; rw [eS b]; exact hal))
    (fun b => by simp only [evalAddrMode, CpuState.readReg64]; rw [eS b])
    (fun b => by rw [e32]; exact hrwS b 32 (by omega))
    (fun b => by rw [e40]; exact hrwS b 40 (by omega)) hf32 hf40 ?_
  -- ldp x29, x30, [sp], #64
  refine stepLdpPost 0x1005240#64 0x4240 29#5 30#5 0x40#64 B
    (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) rfl rfl hgE (fun b => rfl)
    (fun b => hra b _ (by decide)) eS
    (fun b => spAligned_of' (by show (E b).sp.toNat % 16 = 0; rw [eS b]; exact hal))
    (fun b => by simpa using hrwS b 0 (by omega)) (fun b => by rw [e8]; exact hrwS b 8 (by omega))
    hf0 hf8 ?_ (fun b => by rw [hsp b]; exact Nat.le_refl _)
  -- ret
  refine stepA_q806x 0x1005244#64 0x4244 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgE (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sM : ∀ b, (S' b).mem = (E b).mem := fun b => by subst hS'; rfl
  have sS : ∀ b, (S' b).sp = (pair s₁ s₂ b).sp := fun b => by
    subst hS'; show B + 0x40#64 = _; rw [hsp b]
  have sP : ∀ b, (S' b).pc = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
    subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = true ∧ (S' b).os = (E b).os ∧
      (S' b).tpidrEl0 = (E b).tpidrEl0 ∧ (S' b).fpsr = (E b).fpsr ∧
      (S' b).exclFails = (E b).exclFails ∧ (S' b).vregs = (E b).vregs ∧
      (S' b).pstate = (E b).pstate := fun b => by
    subst hS'; exact ⟨hE.st b, hE.dit b, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sR : ∀ b (i : BitVec 5), (S' b).regs.read i =
      if i = 30#5 then (pair s₁ s₂ b).regs.read 30#5
      else if i = 29#5 then (pair s₁ s₂ b).regs.read 29#5
      else if i = 21#5 then (pair s₁ s₂ b).regs.read 21#5
      else if i = 22#5 then (pair s₁ s₂ b).regs.read 22#5
      else if i = 23#5 then (pair s₁ s₂ b).regs.read 23#5
      else if i = 19#5 then (pair s₁ s₂ b).regs.read 19#5
      else if i = 20#5 then (pair s₁ s₂ b).regs.read 20#5
      else (E b).regs.read i := fun b i => by
    subst hS'; simp only [rd_write_q806x]
  have s0 : ∀ b, (S' b).regs.read 0#5 = x := fun b => by
    rw [sR]; simp (config := { decide := true }) only [↓reduceIte]; exact hE.x0 b
  have sK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (S' b).regs.read i = (pair s₁ s₂ b).regs.read i := by
    intro b i h19 h30
    rw [sR]
    by_cases e : i = 30#5
    · rw [if_pos e, e]
    rw [if_neg e]
    by_cases e : i = 29#5
    · rw [if_pos e, e]
    rw [if_neg e]
    by_cases e : i = 21#5
    · rw [if_pos e, e]
    rw [if_neg e]
    by_cases e : i = 22#5
    · rw [if_pos e, e]
    rw [if_neg e]
    by_cases e : i = 23#5
    · rw [if_pos e, e]
    rw [if_neg e]
    by_cases e : i = 19#5
    · rw [if_pos e, e]
    rw [if_neg e]
    by_cases e : i = 20#5
    · rw [if_pos e, e]
    rw [if_neg e]
    exact hE.keep b i (by bv_omega) (by bv_omega)
  have s31 : ∀ b, (S' b).regs.read 31#5 = (E b).regs.read 31#5 := fun b => by
    rw [sR]; simp (config := { decide := true }) only [↓reduceIte]
  have hret : ∀ b, AbiReturn (pair s₁ s₂ b) (S' b) := fun b =>
    ⟨(sF b).1, sP b, sS b, fun i h1 h2 => sK b i h1 (by omega),
      fun i h1 h2 => by rw [(sF b).2.2.2.2.2.2.1, hE.vlo b i h1 h2]⟩
  have hfin := fun b => hE.fin b (S' b) (sM b) (sF b).2.2.1 (sF b).2.2.2.1 (s0 b) (hret b)
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hE.low
  refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩)
    ⟨fun b => imageLoaded_of_mem (hE.il b) (sM b), w, ?_, fun b => ⟨(hfin b).2,
      by rw [(sF b).2.1, (hpre b).2.1], (hfin b).1⟩⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
    fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
    by rw [sS, sS]; exact lsp, by rw [sP, sP]; exact lreg 30 h30s,
    by rw [(sF false).2.2.2.1, (sF true).2.2.2.1]; exact ttp,
    by rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1]; exact tfpsr,
    by rw [(sF false).2.1, (sF true).2.1],
    by rw [(sF false).2.2.2.2.2.1, (sF true).2.2.2.2.2.1]; exact texcl,
    by rw [(sF false).1, (sF true).1],
    by rw [(sF false).2.2.1, (sF true).2.2.1]; exact tos⟩
  · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
    have hlt := i.isLt
    by_cases h0 : i = 0#5
    · subst h0; rw [s0, s0]
    rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31)
      with h | h | h
    · exact absurd (Or.inr ⟨h, h0⟩) hi
    · rw [sK false i h.1 h.2, sK true i h.1 h.2]; exact lreg i hs
    · have : i = 31#5 := by bv_omega
      subst this
      rw [s31, s31]
      exact treg _ (fun h => h.elim (fun h => by simp at h) hs)
  · have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := by
      refine Classical.byContradiction fun h => hi (Or.inr h)
    rw [(sF false).2.2.2.2.2.2.1, (sF true).2.2.2.2.2.2.1, hE.vlo false i h8.1 h8.2,
      hE.vlo true i h8.1 h8.2]
    exact lvlo i (fun h => hi (Or.inl h))
  · rw [sM, sM]; exact tperm a
  · rw [sM, sM]; exact tvm a
  · rw [sM, sM]
    refine tmem a fun h => ?_
    rcases h with (h | h) | h
    · exact ha (Or.inl h)
    · exact ha (Or.inr (Or.inr (Or.inl h)))
    · refine ha (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      rw [show (S' false).regs.read 0 = (S' false).regs.read 0#5 from rfl, s0]; exact h

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewFree
/-!
# q798 `new`: the failure tail at 0x1005224 (`OPENSSL_free` of the object)

```
1005224 mov x0, x23
1005228 str xzr, [x23]
100522c bl OPENSSL_free        ; OsslOk.free of the block (u - 8, 584), index |L| of L ++ [blk] ++ N
1005230 mov x0, xzr
1005234 ...                    ; new_epi
```
`AtFree`: the states at 0x1005224 after an `ERR_put_error` (path A, or the method's), the
queue's first-use blocks `N` after the object's block. `new_free`: from there the runs reach `NewQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem eraseIdx_mid {α : Type} (L N : List α) (x : α) :
    (L ++ [x] ++ N).eraseIdx L.length = L ++ N := by
  induction L with
  | nil => simp
  | cons a L ih => simpa using ih

theorem blockAt_mid (L N : Live) (x : BitVec 64 × Nat) :
    blockAt (L ++ [x] ++ N) L.length = some x := by
  unfold blockAt; simp

theorem exec_movxzr' (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem hook_not_errStatic {a : BitVec 64} (h : OsslHookBytes a) : ¬ ErrStatic a := by
  simp only [OsslHookBytes, ErrStatic, InRange, osslHooksAddr, bsslThreadLocalAddr, muslTsdAddr,
    tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

set_option maxHeartbeats 16000000 in
theorem new_free {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    {F : Bool → State} {u : BitVec 64} {N : Live} {Q' : List (BitVec 32)}
    (hF : AtFree HInv EInv env p (pair s₁ s₂) F u N Q') :
    Reach k (pair s₁ s₂) F (NewQ HInv EInv env p (pair s₁ s₂)) := by
  have hE : ∀ b, EnvOk (pair s₁ s₂ b) := fun b => (hpre b).1
  have hA := fun b => (hpre b).2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q806x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hsecm : ∀ a, p.sec.mem a → CallerMem env p.L p.O a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA false
    exact h
  have hhook : ∀ b, OsslHooksOff (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := by
    intro b; cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.1.symm
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have fS : ∀ b, (F b).sp = B := fun b => by rw [hF.sp b, hB]
  have hsbB : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (pair s₁ s₂ b).sp a := by
    intro b a ha; unfold stackBelow at ha ⊢; rw [hspeq b]; omega
  have hstB : ∀ (_ : Bool) a, stackBelow p.stackLo B a → env.others a := fun _ a h =>
    hstk false a (hsbB false a h)
  -- the block
  have hub := hF.ub
  have hu8 : u.toNat = (u - 8#64).toNat + 8 := by unfold ctxSize at hub; bv_omega
  have hu0 : u ≠ 0#64 := by intro e; rw [e] at hu8; simp at hu8
  have hobjB : ∀ a, CtxObj u a → InRange (u - 8#64) (ctxSize + 8) a := by
    rintro a ⟨-, h1, h2⟩; unfold InRange; omega
  have hLL : ∀ a, InLive p.L a → InLive (p.L ++ [blkOf u] ++ N) a := by
    rintro a ⟨e, he, hin⟩; exact ⟨e, by simp [he], hin⟩
  have hbL : ∀ a, InRange (u - 8#64) (ctxSize + 8) a → InLive (p.L ++ [blkOf u] ++ N) a :=
    fun a h => ⟨blkOf u, by simp, h⟩
  have hNL : ∀ a, InLive N a → InLive (p.L ++ [blkOf u] ++ N) a := by
    rintro a ⟨e, he, hin⟩; exact ⟨e, by simp [he], hin⟩
  have hNb : ∀ (b : Bool) a, InLive N a → ¬ InLive p.L a ∧ ¬ InRange (u - 8#64) (ctxSize + 8) a ∧
      ¬ env.others a ∧ ¬ InImage a := by
    rintro b a ⟨e, he, hin⟩
    obtain ⟨-, -, -, -, h⟩ := hF.hN b e he
    obtain ⟨-, h1, h2, h3⟩ := h a hin
    exact ⟨fun h => h1 (by obtain ⟨f, hf, hi⟩ := h; exact ⟨f, by simp [hf], hi⟩),
      fun h => h1 ⟨blkOf u, by simp, h⟩, h2, h3⟩
  have hqO : ∀ i, i < 8 → CtxObj u (u + BitVec.ofNat 64 i) := fun i hi =>
    ctxObj_add hu0 (by unfold ctxSize at hub ⊢; omega) (by unfold ctxSize; omega)
  have hrwQ : ∀ b, RwN (F b).mem u 8 := fun b i hi => (hF.blk b _ (hobjB _ (hqO i hi))).1
  have hOimg : ∀ a, CtxObj u a → ¬ InImage a := fun a h => (hF.blk false a (hobjB a h)).2.2.2
  have hgF : ∀ b, Code (F b).mem ∧ (F b).status = .Running ∧ (F b).dit = true := fun b =>
    ⟨code_of_loaded_q806x (hF.il b), hF.st b, hF.dit b⟩
  -- mov x0, x23
  refine stepA_q806x 0x1005224#64 0x4224 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 23#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgF hF.pc (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- str xzr, [x23]
  refine stepStr_q806x 0x1005228#64 0x4228 .X64 .xzr (.Offset (.gpr 23#5) 0#64) u
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega)
    (fun b => hgF b) (fun b => by show (F b).pc + 4#64 = _; rw [hF.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => hrwQ b)
    (fun b => rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((23#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hF.x23 b, BitVec.add_zero]
  -- bl OPENSSL_free
  refine stepA_q806x 0x100522c#64 0x422c (.bl 0xf6c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xf6c#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hgF b).1 ((Wrote.refl_q806x _ _).then64_q806x _ hqO (hrwQ b)) hOimg, hF.st b,
      hF.dit b⟩) (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun G hG => ?_
  have gM : ∀ b, (G b).mem = (F b).mem.write64 u 0#64 := fun b => by subst hG; rfl
  have gS : ∀ b, (G b).sp = B := fun b => by subst hG; exact fS b
  have gP : ∀ b, (G b).pc = osslFreeAddr := fun b => by subst hG; rfl
  have gF : ∀ b, (G b).status = .Running ∧ (G b).dit = true ∧ (G b).os = (F b).os ∧
      (G b).tpidrEl0 = (F b).tpidrEl0 ∧ (G b).fpsr = (F b).fpsr ∧
      (G b).exclFails = (F b).exclFails ∧ (G b).vregs = (F b).vregs ∧
      (G b).pstate = (F b).pstate := fun b => by
    subst hG; exact ⟨hF.st b, hF.dit b, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have gR : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 30#5 → (G b).regs.read i = (F b).regs.read i := by
    intro b i h0 h30; subst hG; simp only [rd_write_q806x, h0, h30, if_false]
  have g0 : ∀ b, (G b).regs.read 0#5 = u := fun b => by
    subst hG; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hF.x23 b
  have g30 : ∀ b, (G b).regs.read 30#5 = 0x1005230#64 := fun b => by
    subst hG; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have wG : ∀ b, Wrote (CtxObj u) (F b).mem (G b).mem := fun b => by
    rw [gM b]; exact (Wrote.refl_q806x _ _).then64_q806x _ hqO (hrwQ b)
  have hilG : ∀ b, ImageLoaded (G b) := fun b =>
    imageLoaded_wrote (s := F b) (hF.il b) (wG b) hOimg
  have ekG : ∀ b, EnvKept (F b) (G b) := fun b =>
    ⟨(gF b).2.2.2.1, fun a _ => ⟨(wG b).perm a, (wG b).vm a⟩,
      fun a ha => (wG b).rd a (fun h => hOimg a h (frozen_image ha))⟩
  -- the hooks
  have hhookF : ∀ b, OsslHooksOff (G b) := by
    intro b a ha
    have hi := hook_image ha
    have hnf : ¬ HeapCallFp env p.L p.stackLo (pair s₁ s₂ b)
        (fun a => ErrStatic a ∨ InLive p.O a) a := by
      rintro (⟨-, -, h⟩ | h | h | h | h | ⟨e, he, hin⟩)
      · exact h hi
      · exact hook_not_heapStatic ha h
      · exact env.others_offImage a (hstk b a h) hi
      · exact hook_not_errno ha h
      · exact hook_not_errStatic ha h
      · exact (((hlive b).2 e (hOL e he)).2 a hin).2.2 hi
    have h1 := hF.mf b a hnf
    obtain ⟨r1, r2⟩ := hhook b a ha
    refine ⟨isReadable_congr ⟨((wG b).perm a).trans h1.1, ((wG b).vm a).trans h1.2.1⟩ r1, ?_⟩
    rw [(wG b).rd a (fun h => hOimg a h hi), h1.2.2]; exact r2
  have hB48 : B.toNat ≤ 2 ^ 48 := by omega
  refine reach_call (hOs.free env) (freeA p (pair s₁ s₂ false).sp u N) gP (fun b => (gF b).1) hilG
    (fun b => ?_) (fun b => ?_) ?_ (fun b => by rw [gS b, hspeq b]; omega)
    (fun b w s' h => by obtain ⟨_, _, h, _⟩ := h; exact h.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [gP b, show (G b).regs.read 30 = (G b).regs.read 30#5 from rfl, g30 b] at h
      exact absurd h (by decide)
    · rw [(gF b).1] at h; cases h
    · rw [(gF b).1] at h; cases h
  · have hst := hstkOk b
    refine ⟨envOk_kept' (hE b) (envKept_trans (hF.ek b) (ekG b)), (gF b).2.1,
      by rw [gS b]; exact hal, by
        show (G b).regs.read 30#5 ∈ _; rw [g30 b]; exact free_site_new, ?_, ?_, ?_⟩
    · have hsR : ∀ a, stackBelow p.stackLo B a → IsRw (G b).mem a ∧ ¬ InImage a := by
        intro a ha
        have h' := hsbB b a ha
        have hk := hF.pk b a (Or.inl (hstk b a h'))
        exact ⟨(wG b).isRw (isRw_of_kept hk.1 hk.2 (hst.2.2 a h').1), (hst.2.2 a h').2⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hhookF b, ?_, ?_⟩
      · refine hH.frame _ _ _ _ _ _ _ _ (hF.hinv b) ⟨fun a => ⟨(wG b).perm a, (wG b).vm a⟩,
          fun a hL _ _ => (wG b).rd a (fun h => hL (hbL a (hobjB a h))), by rw [(gF b).2.2.1],
          by rw [(gF b).2.2.1], ?_, (gF b).2.2.2.1⟩
        show (G b).os.physMemAvail = (F b).os.physMemAvail; rw [(gF b).2.2.1]
      · rintro a (h | h | h)
        · rcases hsecm a h with h' | h'
          · exact Or.inl (hLL a h'.1)
          · exact Or.inr h'
        · exact Or.inr (hstk false a h)
        · exact Or.inl (hbL a (hobjB a h))
      · rintro (⟨h, -⟩ | h)
        · simp at h
        · rcases hpre false with ⟨-, -, -, -, hA', -⟩
          exact (new_args_q806x hA').2.2.2.2 0 (by decide) h
      · rintro (⟨-, h⟩ | h)
        · simp at h
        · exact h30s h
      · refine ⟨?_, ?_, fun a ha => ?_⟩
        · show p.stackLo.toNat + heapStackNeed ≤ (G b).sp.toNat
          rw [gS b]; unfold ctxStackNeed at hsp0; unfold heapStackNeed; omega
        · show (G b).sp.toNat ≤ 2 ^ 48; rw [gS b]; exact hB48
        · change stackBelow p.stackLo (G b).sp a at ha
          rw [gS b] at ha; exact hsR a ha
      · intro a ha
        change stackBelow p.stackLo (G b).sp a at ha
        rw [gS b] at ha; exact hstB b a ha
      · rintro a ha (h | h | h)
        · rcases hsecm a h with ⟨⟨f, hf, hin⟩, -⟩ | h'
          · exact (((hlive false).2 f hf).2 a hin).2.2 (hook_image ha)
          · exact env.others_offImage a h' (hook_image ha)
        · exact env.others_offImage a (hstk false a h) (hook_image ha)
        · exact hOimg a h (hook_image ha)
      · refine ⟨?_, ?_, fun a ha => ?_⟩
        · show p.stackLo.toNat + osslStackNeed ≤ (G b).sp.toNat
          rw [gS b]; unfold ctxStackNeed at hsp0; unfold osslStackNeed heapStackNeed; omega
        · show (G b).sp.toNat ≤ 2 ^ 48; rw [gS b]; exact hB48
        · change stackBelow p.stackLo (G b).sp a at ha
          rw [gS b] at ha; exact hsR a ha
    · show OsslBlock (p.L ++ [blkOf u] ++ N) p.L.length _ ((G b).regs.read 0#5) ctxSize
      rw [g0 b]
      refine ⟨blockAt_mid _ _ _, ?_⟩
      show readLe (G b).mem (u - 8#64) 8 = ctxSize
      rw [readLe_congr 8 _ (fun i hi => (wG b).rd _ ?_)]
      · exact hF.hdr b
      · rintro ⟨-, h1, -⟩
        rw [toNat_add_of_q806x _ _ (by omega)] at h1; omega
    · show ∀ a, OsslPrefix ((G b).regs.read 0#5) a → _
      rw [g0 b]
      intro a ha
      have hin : InRange (u - 8#64) (ctxSize + 8) a := by
        unfold OsslPrefix InRange at ha; unfold InRange ctxSize; omega
      rintro (h | h | ⟨-, h1, -⟩)
      · rcases hsecm a h with ⟨h', -⟩ | h'
        · exact (hF.blk false a hin).2.1 h'
        · exact (hF.blk false a hin).2.2.1 h'
      · exact (hF.blk false a hin).2.2.1 (hstk false a h)
      · unfold OsslPrefix InRange at ha; omega
  · obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hF.low
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [gS, gS],
      by rw [gP, gP], by rw [(gF false).2.2.2.1, (gF true).2.2.2.1]; exact ltp,
      by rw [(gF false).2.2.2.2.1, (gF true).2.2.2.2.1]; exact lfpsr,
      by rw [(gF false).2.1, (gF true).2.1],
      by rw [(gF false).2.2.2.2.2.1, (gF true).2.2.2.2.2.1]; exact lexcl,
      by rw [(gF false).1, (gF true).1],
      by rw [(gF false).2.2.1, (gF true).2.2.1]; exact los⟩
    · show (G false).regs.read i = (G true).regs.read i
      by_cases h0 : i = 0#5
      · subst h0; rw [g0, g0]
      by_cases h30 : i = 30#5
      · subst h30; rw [g30, g30]
      rw [gR false i h0 h30, gR true i h0 h30]; exact lreg i hi
    · show ((G false).vregs.read i).extractLsb' 0 64 = ((G true).vregs.read i).extractLsb' 0 64
      rw [(gF false).2.2.2.2.2.2.1, (gF true).2.2.2.2.2.2.1]; exact lvlo i hi
    · show (G false).mem.perm a = (G true).mem.perm a
      rw [(wG false).perm, (wG true).perm]; exact lperm a
    · show (G false).mem.vmMeta a = (G true).mem.vmMeta a
      rw [(wG false).vm, (wG true).vm]; exact lvm a
    · show (G false).mem.read8 a = (G true).mem.read8 a
      have hn : ¬ CtxObj u a := fun h => ha (Or.inr (Or.inr h))
      rw [(wG false).rd a hn, (wG true).rd a hn]; exact lmem a ha
  -- after `OPENSSL_free`
  have pT : ∀ b, HeapCallPost env (p.L ++ [blkOf u] ++ N) p.stackLo
      (InRange (u - 8#64) (ctxSize + 8)) (InRange (u - 8#64) (ctxSize + 8)) (G b) (T b) ∧
      HInv env (p.L ++ N) p.R
        (p.b - mallocPhysCost (ctxSize + 8) - apiKeptPhys N [] + freePhysRefund (ctxSize + 8))
        (p.n - mapCountCost (ctxSize + 8) - apiKeptCount N [] + mapCountCost (ctxSize + 8))
        (p.t - mapByteCost (ctxSize + 8) - apiKeptBytes N [] + mapByteCost (ctxSize + 8)) (T b) := by
    intro b
    obtain ⟨e, hbe, hcp, hinv⟩ := (hpT b).2.2
    have ee : e = blkOf u := by
      change blockAt (p.L ++ [blkOf u] ++ N) p.L.length = some e at hbe
      rw [blockAt_mid] at hbe; exact (Option.some.inj hbe).symm
    subst ee
    change HInv env ((p.L ++ [blkOf u] ++ N).eraseIdx p.L.length) p.R
      (p.b - mallocPhysCost (ctxSize + 8) - apiKeptPhys N [] + freePhysRefund (ctxSize + 8))
      (p.n - mapCountCost (ctxSize + 8) - apiKeptCount N [] + mapCountCost (ctxSize + 8))
      (p.t - mapByteCost (ctxSize + 8) - apiKeptBytes N [] + mapByteCost (ctxSize + 8)) (T b) at hinv
    rw [eraseIdx_mid] at hinv
    exact ⟨hcp, hinv⟩
  have abi := fun b => (pT b).1.1
  have tS : ∀ b, (T b).sp = B := fun b => (abi b).2.2.1.trans (gS b)
  have tP : ∀ b, (T b).pc = 0x1005230#64 := fun b => (abi b).2.1.trans (g30 b)
  have tMF := fun b => (pT b).1.2.1
  have tPK := fun b => (pT b).1.2.2.1
  have hgT : ∀ b, Code (T b).mem ∧ (T b).status = .Running ∧ (T b).dit = true := fun b =>
    ⟨code_of_loaded_q806x (hilT b), (abi b).1, (hpT b).2.1.trans (gF b).2.1⟩
  -- facts about addresses outside the free's footprint
  have nfp : ∀ b a, (InLive p.L a ∨ env.others a ∨ InImage a) → ¬ HeapStatic a →
      ¬ stackBelow p.stackLo B a → ¬ InErrno a → ¬ InRange (u - 8#64) (ctxSize + 8) a →
      ¬ HeapCallFp env (p.L ++ [blkOf u] ++ N) p.stackLo (G b) (InRange (u - 8#64) (ctxSize + 8)) a := by
    intro b a h1 h2 h3 h4 h5
    rintro (⟨hl, ho, hi⟩ | h | h | h | h)
    · rcases h1 with h | h | h
      · exact hl (hLL a h)
      · exact ho h
      · exact hi h
    · exact h2 h
    · rw [gS b] at h; exact h3 h
    · exact h4 h
    · exact h5 h
  -- mov x0, xzr
  refine stepA_q806x 0x1005230#64 0x4230 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT tP (fun b => hra b _ (by decide)) (fun b => exec_movxzr' _ _ rfl) ?_
  refine reach_named fun E hE' => ?_
  have eM : ∀ b, (E b).mem = (T b).mem := fun b => by subst hE'; rfl
  have eR : ∀ b (i : BitVec 5), i ≠ 0#5 → (E b).regs.read i = (T b).regs.read i := by
    intro b i h0; subst hE'; simp only [rd_write_q806x, h0, if_false]
  have e0 : ∀ b, (E b).regs.read 0#5 = 0#64 := fun b => by
    subst hE'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have eF : ∀ b, (E b).status = (T b).status ∧ (E b).dit = (T b).dit ∧ (E b).os = (T b).os ∧
      (E b).tpidrEl0 = (T b).tpidrEl0 ∧ (E b).vregs = (T b).vregs ∧ (E b).sp = (T b).sp := fun b => by
    subst hE'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- the frame bytes survive the free
  have tRd : ∀ b x, B.toNat ≤ x.toNat → x.toNat + 8 ≤ (pair s₁ s₂ false).sp.toNat →
      (T b).mem.read64 x = (F b).mem.read64 x := by
    intro b x h1 h2
    refine read64_congr (P := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∧
      B.toNat ≤ a.toNat) (fun a ha => ?_) x ?_
    · have ho := hstk false a ha.1
      have hni := env.others_offImage a ho
      have hnb : ¬ InRange (u - 8#64) (ctxSize + 8) a := fun h => (hF.blk b a h).2.2.1 ho
      rw [(tMF b a (nfp b a (Or.inr (Or.inl ho)) (fun h => hni (heapStatic_image h))
        (fun h => by unfold stackBelow at h; omega) (fun h => hni (errno_image h)) hnb)).2.2,
        (wG b).rd a (fun h => hnb (hobjB a h))]
    · intro i hi
      have e := toNat_add_of_q806x x i (by omega)
      refine ⟨?_, by rw [e]; omega⟩
      unfold stackBelow; rw [e]; unfold ctxStackNeed at hsp0; omega
  have hB64 : (B + 64#64).toNat = B.toNat + 64 := toNat_add_of_q806x _ 64 (by omega)
  have tAt : ∀ b (o : Nat), o + 8 ≤ 64 →
      (E b).mem.read64 (B + BitVec.ofNat 64 o) = (F b).mem.read64 (B + BitVec.ofNat 64 o) := by
    intro b o ho
    rw [eM b]
    exact tRd b _ (by rw [toNat_add_of_q806x _ _ (by omega)]; omega)
      (by rw [toNat_add_of_q806x _ _ (by omega)]; omega)
  have tAt' : ∀ b (o : BitVec 64), o.toNat + 8 ≤ 64 →
      (E b).mem.read64 (B + o) = (F b).mem.read64 (B + o) := fun b o ho => by
    have := tAt b o.toNat ho; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hfr := hF.f0; have hf8 := hF.f8; have hf16 := hF.f16; have hf32 := hF.f32
  have hf40 := hF.f40; have hf48 := hF.f48; have hf56 := hF.f56
  rw [← hB] at hfr hf8 hf16 hf32 hf40 hf48 hf56
  refine new_epi hpre hlow (w := (N, Q')) (x := 0#64)
    ⟨fun b => by subst hE'; show (T b).pc + 4#64 = _; rw [tP b]; rfl,
    fun b => (eF b).1.trans (abi b).1, fun b => (eF b).2.1.trans (hgT b).2.2,
    fun b => imageLoaded_of_mem (hilT b) (eM b), fun b => by rw [(eF b).2.2.2.2.2, tS b, hB],
    e0, fun b i h1 h2 => ?_, fun b i h1 h2 => ?_,
    fun b => by
      rw [← hB]
      have := tAt b 0 (by omega)
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
      exact this.trans (hfr b),
    fun b => by rw [← hB]; exact (tAt' b 8#64 (by decide)).trans (hf8 b),
    fun b => by rw [← hB]; exact (tAt' b 0x10#64 (by decide)).trans (hf16 b),
    fun b => by rw [← hB]; exact (tAt' b 0x20#64 (by decide)).trans (hf32 b),
    fun b => by rw [← hB]; exact (tAt' b 0x28#64 (by decide)).trans (hf40 b),
    fun b => by rw [← hB]; exact (tAt' b 0x30#64 (by decide)).trans (hf48 b),
    fun b => by rw [← hB]; exact (tAt' b 0x38#64 (by decide)).trans (hf56 b),
    fun b a ha => ?_, ?_, fun b S' hm hos htp hx0 hret => ?_⟩
  · have hne0 : i ≠ 0#5 := by rintro rfl; simp at h1
    have hne30 : i ≠ 30#5 := by rintro rfl; simp at h2
    rw [eR b i hne0, (abi b).2.2.2.1 i (by omega) (by omega), gR b i hne0 hne30]
    exact hF.keep b i h1 h2
  · rw [(eF b).2.2.2.2.1, (abi b).2.2.2.2 i h1 h2, (gF b).2.2.2.2.2.2.1]; exact hF.vlo b i h1 h2
  · have ho := hstk false a ha
    have hk := hF.pk b a (Or.inl ho)
    have hk2 := tPK b a (Or.inl ho)
    rw [eM b, hk2.1, hk2.2, (wG b).perm, (wG b).vm, hk.1, hk.2]
    exact ⟨rfl, rfl⟩
  · -- the secrets
    obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
      hlT
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
      by rw [(eF false).2.2.2.2.2, (eF true).2.2.2.2.2]; exact tsp,
      by subst hE'; show (T false).pc + 4#64 = (T true).pc + 4#64; rw [tP, tP],
      by rw [(eF false).2.2.2.1, (eF true).2.2.2.1]; exact ttp,
      by subst hE'; exact tfpsr, by rw [(eF false).2.1, (eF true).2.1]; exact tdit,
      by subst hE'; exact texcl, by rw [(eF false).1, (eF true).1]; exact tst,
      by rw [(eF false).2.2.1, (eF true).2.2.1]; exact tos⟩
    · show (E false).regs.read i = (E true).regs.read i
      by_cases h0 : i = 0#5
      · subst h0; rw [e0, e0]
      rw [eR false i h0, eR true i h0]
      refine treg i ?_
      rintro ((h | h) | ⟨h1, h2⟩)
      · exact hi (Or.inl h)
      · exact hi (Or.inr h)
      · exact hi (Or.inl ⟨by
          rcases Nat.eq_zero_or_pos i.toNat with e | e
          · exact absurd (by bv_omega) h2
          · omega, by omega⟩)
    · show ((E false).vregs.read i).extractLsb' 0 64 = ((E true).vregs.read i).extractLsb' 0 64
      rw [(eF false).2.2.2.2.1, (eF true).2.2.2.2.1]
      exact tvlo i (fun h => hi (h.elim id Or.inr))
    · show (E false).mem.perm a = (E true).mem.perm a
      rw [eM, eM]; exact tperm a
    · show (E false).mem.vmMeta a = (E true).mem.vmMeta a
      rw [eM, eM]; exact tvm a
    · show (E false).mem.read8 a = (E true).mem.read8 a
      rw [eM, eM]
      refine tmem a ?_
      rintro ⟨((h | h | h) | h), hn⟩
      · exact ha (Or.inl (Or.inl h))
      · exact ha (Or.inl (Or.inr h))
      · exact hn ⟨blkOf u, blockAt_mid _ _ _, hobjB a h⟩
      · change stackBelow p.stackLo (G false).sp a at h
        rw [gS false] at h
        exact ha (Or.inl (Or.inr (hsbB false a h)))
  · -- the postcondition
    have hx0' : S'.regs.read 0 = 0#64 := hx0
    have hT := (pT b).2
    have hcp := (pT b).1
    obtain ⟨_, hmfT, hpkT, hbs, hfs, htr, hsa, hss, hsm, hspd⟩ := hcp
    have os3 : OsK (T b) S' := osK_of_eq (hos.trans (eF b).2.2.1)
    have os2 : OsK (G b) (T b) := ⟨hbs, hfs, htr, hsa, hss, hsm, hspd⟩
    have osE : OsK (pair s₁ s₂ b) S' :=
      osK_trans (hF.os b) (osK_trans (osK_of_eq (gF b).2.2.1) (osK_trans os2 os3))
    have ekS : EnvKept (pair s₁ s₂ b) S' := envKept_trans (hF.ek b) (envKept_trans (ekG b)
      (envKept_trans (hpT b).1 ⟨htp.trans (eF b).2.2.2.1, fun a _ => by rw [hm, eM b]; exact ⟨rfl, rfl⟩,
        fun a _ => by rw [hm, eM b]⟩))
    have hfr' : HeapFrame env (p.L ++ N) (T b) S' := ⟨fun a => by rw [hm, eM b]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [hm, eM b], by rw [hos, (eF b).2.2.1], by rw [hos, (eF b).2.2.1],
      by show S'.os.physMemAvail = (T b).os.physMemAvail; rw [hos, (eF b).2.2.1],
      htp.trans (eF b).2.2.2.1⟩
    refine ⟨?_, ekS⟩
    simp only [NewPost, hx0', ne_eq, not_true_eq_false, false_iff, if_pos, false_implies,
      and_true]
    refine ⟨by simp [hF.bad], ?_⟩
    refine ⟨⟨hret, fun a ha => ?_, fun a ha => ?_, osE.1, osE.2.1, osE.2.2.1, osE.2.2.2.1,
      osE.2.2.2.2.1, osE.2.2.2.2.2.1, osE.2.2.2.2.2.2⟩, hF.wO, fun e he => ?_, ?_, ?_⟩
    · -- memory frame
      have hnb : ¬ InRange (u - 8#64) (ctxSize + 8) a := fun h =>
        ha (Or.inl ⟨(hF.blk b a h).2.1, (hF.blk b a h).2.2.1, (hF.blk b a h).2.2.2⟩)
      have h1 := hF.mf b a (fun h => ha (by
        rcases h with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      have h3 := hmfT a (by
        rintro (⟨hl, ho, hi⟩ | h | h | h | h)
        · refine ha (Or.inl ⟨fun h => hl (hLL a h), ho, hi⟩)
        · exact ha (Or.inr (Or.inl h))
        · rw [gS b] at h; exact ha (Or.inr (Or.inr (Or.inl (hsbB b a h))))
        · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact hnb h)
      rw [hm, eM b, h3.1, h3.2.1, h3.2.2, (wG b).perm, (wG b).vm,
        (wG b).rd a (fun h => hnb (hobjB a h)), h1.1, h1.2.1, h1.2.2]
      exact ⟨rfl, rfl, rfl⟩
    · -- permissions
      have hk := hF.pk b a (ha.elim Or.inl (fun h => Or.inr h.1))
      have hk2 := hpkT a (by
        rcases ha with h | ⟨h, -⟩
        · exact Or.inl h
        · refine Or.inr ⟨hLL a h, fun hb => ?_⟩
          exact (hF.blk b a hb).2.1 h)
      rw [hm, eM b, hk2.1, hk2.2, (wG b).perm, (wG b).vm, hk.1, hk.2]
      exact ⟨rfl, rfl⟩
    · -- the queue's blocks
      rw [List.append_nil] at he
      obtain ⟨f1, f2, f3, f4, f5⟩ := hF.hN b e he
      refine ⟨f1, f2, f3, f4, fun a ha => ?_⟩
      obtain ⟨r1, r2, r3, r4⟩ := f5 a ha
      have hNa : InLive N a := ⟨e, he, ha⟩
      have hk2 := hpkT a (Or.inr ⟨hNL a hNa, (hNb b a hNa).2.1⟩)
      refine ⟨?_, fun h => r2 (by obtain ⟨g, hg, hi⟩ := h; exact ⟨g, by simp [hg], hi⟩), r3, r4⟩
      rw [hm, eM b]
      exact isRw_of_kept hk2.1 hk2.2 ((wG b).isRw r1)
    · -- the allocator
      rw [List.append_nil]
      refine hH.frame _ _ _ _ _ _ _ _ (hH.mono _ _ _ _ _ _ _ _ _ _ hT ?_ ?_ ?_) hfr'
      · unfold freePhysRefund apiKeptPhys; simp only [List.map_nil, List.sum_nil]; omega
      · unfold apiKeptCount; simp only [List.map_nil, List.sum_nil]; omega
      · unfold apiKeptBytes; simp only [List.map_nil, List.sum_nil]; omega
    · -- the queue
      refine hErr.frame _ _ _ _ _ (hF.einv b) ⟨fun a ha => ?_, ?_⟩
      · have hnb : ¬ InRange (u - 8#64) (ctxSize + 8) a ∧ (InLive (p.L ++ [blkOf u] ++ N) a ∨
            InImage a) ∧ ¬ HeapStatic a ∧ ¬ env.others a ∧ ¬ InErrno a := by
          rcases ha with hs | hl
          · have hi := errStatic_image hs
            exact ⟨fun h => (hF.blk b a h).2.2.2 hi, Or.inr hi, errStatic_not_heapStatic hs,
              fun h => env.others_offImage a h hi, errStatic_not_errno hs⟩
          · rcases inLive_append.1 hl with ⟨e, he, hin⟩ | hN'
            · have hf := ((hlive b).2 e (hOL e he)).2 a hin
              exact ⟨fun h => (hF.blk b a h).2.1 ⟨e, hOL e he, hin⟩, Or.inl (hLL a ⟨e, hOL e he, hin⟩),
                fun h => hf.2.2 (heapStatic_image h), hf.2.1, fun h => hf.2.2 (errno_image h)⟩
            · have hf := hNb b a hN'
              exact ⟨hf.2.1, Or.inl (hNL a hN'), fun h => hf.2.2.2 (heapStatic_image h), hf.2.2.1,
                fun h => hf.2.2.2 (errno_image h)⟩
        obtain ⟨n1, n2, n3, n4, n5⟩ := hnb
        have h3 := hmfT a (by
          rintro (⟨hl, ho, hi⟩ | h | h | h | h)
          · rcases n2 with h | h
            · exact hl h
            · exact hi h
          · exact n3 h
          · rw [gS b] at h; exact n4 (hstB b a h)
          · exact n5 h
          · exact n1 h)
        rw [hm, eM b, h3.1, h3.2.1, h3.2.2, (wG b).perm, (wG b).vm,
          (wG b).rd a (fun h => n1 (hobjB a h))]
        exact ⟨rfl, rfl, rfl⟩
      · rw [htp, (eF b).2.2.2.1, ← (gF b).2.2.2.1]; exact (hpT b).1.1

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewBr
/-!
# q798 `new`: the method-table checks after `memset`

```
10051b4 ldr x8, [x22, #8]      ; aead->init = 0x1003a94, non-null
10051b8 cbz x8, 10051ec        ; not taken
10051bc ldrb w9, [x22]         ; aead->key_len = 32
10051c0 cmp x20, x9
10051c4 b.ne 1005208           ; taken iff key_len ≠ 32
```
`new_br`: from `NewMid`, the runs reach 0x1005208 (`key_len ≠ 32`) or 0x10051c8 (`= 32`), in states
`BrOut`: `x8` the method, `x9`, the flags and `pc` changed, nothing else.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem keyLen_lt_new {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : State} (hA : ApiPre HInv EInv env p (newShape p) s) : p.key.2 < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbd, _⟩ := hA
  have hin : p.key ∈ (newShape p).all := by simp [newShape, Shape.all]
  have hb := hbd _ hin
  omega

set_option maxHeartbeats 8000000 in
theorem new_br {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State} {Q : (Bool → State) → Prop}
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    {M : Bool → State} {u : BitVec 64} (hM : NewMid HInv EInv env p (pair s₁ s₂) M u)
    (hA : p.key.2 ≠ 32 → ∀ V, BrOut M V 0x1005208#64 → Reach k (pair s₁ s₂) V Q)
    (hB : p.key.2 = 32 → ∀ V, BrOut M V 0x10051c8#64 → Reach k (pair s₁ s₂) V Q) :
    Reach k (pair s₁ s₂) M Q := by
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q806x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hg : Good M := fun b => ⟨code_of_loaded_q806x (hM.il b), hM.st b, hM.dit b⟩
  -- ldr x8, [x22, #8]
  obtain ⟨ir, hir, hear, hval⟩ := init_slot p.ae
  refine stepLdrR 0x10051b4#64 0x41b4 .W64 .X64 8#5 (.Offset (.gpr 22#5) 0x8#64)
    (0x1000000#64 + BitVec.ofNat 64 ir) (fun _ => 0x1003a94#64) (by rfl) rfl (by omega) (by omega)
    rfl hg hM.pc (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((22#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp only [hM.r22 b, hear]
  · exact rodata_canRead (hM.il b) ir 8 hir
  · show Mem.read64 _ _ = _
    rw [rodata_read64 (hM.il b) ir hir, hval]
  -- cbz x8 (not taken)
  refine stepA_q806x 0x10051b8#64 0x41b8 (.cbz .W64 false (.gpr 8#5) 0x34#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hg (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => exec_cbz_nz' _ _ _ rfl (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])) ?_
  -- ldrb w9, [x22]
  obtain ⟨jk, hjk, hejk, hvjk⟩ := keyLen_slot p.ae
  refine stepLdrR 0x10051bc#64 0x41bc .W32 .B8 9#5 (.Offset (.gpr 22#5) 0#64)
    (0x1000000#64 + BitVec.ofNat 64 jk) (fun _ => BitVec.ofNat 64 32) (by rfl) rfl (by omega)
    (by omega) rfl hg (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((22#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hM.r22 b, hejk]
  · exact (rodata_read8 (hM.il b) jk hjk).1
  · exact ldrb_val _ _ _ (by rw [(rodata_read8 (hM.il b) jk hjk).2, hvjk])
  -- cmp x20, x9
  refine stepA_q806x 0x10051c0#64 0x41c0 (.addSubShift .W64 .SUBS .xzr (.gpr 20#5) (.gpr 9#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~(t.regs.read 9#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hg (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  -- b.ne
  have hkl := keyLen_lt_new (hpre false).2.2.2.2.1
  by_cases hk32 : p.key.2 = 32
  · refine stepA_q806x 0x10051c4#64 0x41c4 (.bCond .NE 0x44#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      hg (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hM.r20 b, hk32, z_sub]
      try rfl
    refine reach_named fun V hV => hB hk32 V ⟨fun b => by subst hV; rfl, fun b => by subst hV; rfl,
      fun b => by subst hV; rfl, fun b => by subst hV; rfl, fun b => by subst hV; rfl,
      fun b => by subst hV; rfl, fun b => by subst hV; rfl, fun b => by subst hV; rfl,
      fun b => by subst hV; rfl, fun b => by subst hV; rfl, fun b i h8 h9 => ?_, fun b => ?_⟩
    · subst hV; simp only [rd_write_q806x, h8, h9, if_false]
    · subst hV; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · have hne : len64 p.key.2 ≠ BitVec.ofNat 64 32 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [len64, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hkl] at this
      exact hk32 this
    refine stepA_q806x 0x10051c4#64 0x41c4 (.bCond .NE 0x44#64)
      (fun _ t => { t with pc := t.pc + 0x44#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      hg (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hM.r20 b, z_sub]
      rw [if_pos (by simpa using hne)]
    refine reach_named fun V hV => hA hk32 V ⟨fun b => by subst hV; rfl, fun b => by subst hV; rfl,
      fun b => by subst hV; rfl, fun b => by subst hV; rfl, fun b => by subst hV; rfl,
      fun b => by subst hV; rfl, fun b => by subst hV; rfl, fun b => by subst hV; rfl,
      fun b => by subst hV; rfl, fun b => by subst hV; rfl, fun b i h8 h9 => ?_, fun b => ?_⟩
    · subst hV; simp only [rd_write_q806x, h8, h9, if_false]
    · subst hV; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewA
/-!
# q798 `new`, path A: `key_len ≠ 32` (`ERR_put_error(30, 0, 120, …, 87)`, then the failure tail)

```
1005208 adrp x3, …; add x3, x3, #0x280; mov w0, #30; mov w1, wzr; mov w2, #120; mov w4, #87
1005220 bl ERR_put_error       ; ErrOk.put, the object's block live after L
1005224 ...                    ; AtFree, new_free
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem new_pathA {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    {M : Bool → State} {u : BitVec 64} (hM : NewMid HInv EInv env p (pair s₁ s₂) M u)
    (hk32 : p.key.2 ≠ 32) {V : Bool → State} (hV : BrOut M V 0x1005208#64) :
    Reach k (pair s₁ s₂) V (NewQ HInv EInv env p (pair s₁ s₂)) := by
  have hA := fun b => (hpre b).2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q806x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hsecm : ∀ a, p.sec.mem a → CallerMem env p.L p.O a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA false
    exact h
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := by
    intro b; cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.1.symm
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have hsbB : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (pair s₁ s₂ b).sp a := by
    intro b a ha; unfold stackBelow at ha ⊢; rw [hspeq b]; omega
  have mS : ∀ b, (M b).sp = B := fun b => by rw [hM.sp b, hB]
  have vS : ∀ b, (V b).sp = B := fun b => (hV.sp b).trans (mS b)
  have hgV : Good V := fun b =>
    ⟨by rw [hV.mem b]; exact code_of_loaded_q806x (hM.il b), by rw [hV.st b]; exact hM.st b,
      by rw [hV.dit b]; exact hM.dit b⟩
  -- adrp x3, ...; add x3, x3, #0x280
  refine stepA_q806x 0x1005208#64 0x4208 (.adr true (.gpr 3#5) 0xffffffffffffb000#64)
    (fun _ t => { t with regs := t.regs.write 3#5 0x1000000#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV hV.pc (fun b => hra b _ (by decide))
    (fun b => exec_adrp _ _ _ 0x1005208#64 _ rfl (hV.pc b) (by decide)) ?_
  refine stepA_q806x 0x100520c#64 0x420c (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 3#5 + BitVec.zeroExtend 64 (0x280#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005210#64 0x4210 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005214#64 0x4214 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA_q806x 0x1005218#64 0x4218 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0078#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0078#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x100521c#64 0x421c (.moveWide .W32 .MOVZ (.gpr 4#5) 0x0057#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x0057#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- bl ERR_put_error
  refine stepA_q806x 0x1005220#64 0x4220 (.bl 0xfffffffffffffd18#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xfffffffffffffd18#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U hU => ?_
  have uM : ∀ b, (U b).mem = (M b).mem := fun b => by subst hU; exact hV.mem b
  have uS : ∀ b, (U b).sp = B := fun b => by subst hU; exact vS b
  have uP : ∀ b, (U b).pc = errPutAddr := fun b => by
    subst hU; dsimp only; rw [hV.pc b]; unfold errPutAddr; rfl
  have uF : ∀ b, (U b).status = (M b).status ∧ (U b).dit = (M b).dit ∧ (U b).os = (M b).os ∧
      (U b).tpidrEl0 = (M b).tpidrEl0 ∧ (U b).vregs = (M b).vregs ∧
      (U b).fpsr = (M b).fpsr ∧ (U b).exclFails = (M b).exclFails := by
    intro b
    subst hU; exact ⟨hV.st b, hV.dit b, hV.os b, hV.tp b, hV.vregs b, hV.fpsr b, hV.excl b⟩
  have u30 : ∀ b, (U b).regs.read 30#5 = 0x1005224#64 := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rw [hV.pc b]; rfl
  have u0 : ∀ b, ((U b).regs.read 0).setWidth 32 = BitVec.ofNat 32 30 := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have u2 : ∀ b, ((U b).regs.read 2).setWidth 32 = BitVec.ofNat 32 120 := fun b => by
    subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have uLo : ∀ i : BitVec 5, i.toNat ≤ 4 → (U false).regs.read i = (U true).regs.read i := by
    intro i hi
    have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
    subst hU
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have uK : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 8#5 → i ≠ 9#5 → i ≠ 30#5 →
      (U b).regs.read i = (M b).regs.read i := by
    intro b i h5 h8 h9 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    rw [← hV.r b i h8 h9]
    subst hU
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, h30, ↓reduceIte]
  have hilU : ∀ b, ImageLoaded (U b) := fun b => imageLoaded_of_mem (hM.il b) (uM b)
  -- the call
  have hstB : ∀ (_ : Bool) a, stackBelow p.stackLo B a → env.others a := fun _ a h =>
    hstk false a (hsbB false a h)
  have hLL : ∀ a, InLive p.L a → InLive (p.L ++ [blkOf u]) a := by
    rintro a ⟨e, he, hin⟩; exact ⟨e, by simp [he], hin⟩
  have hfrM := fun b => hM.fresh b
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hM.low
  refine reach_call (hErr.put env) (putN p (pair s₁ s₂ false).sp u 120)
    uP (fun b => (uF b).1.trans (hM.st b)) hilU ?_ (fun b => ?_) ?_
    (fun b => by rw [uS b, hspeq b]; omega) (fun b w s' h => h.1.1.1)
    (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [uP b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, u30 b] at h
      exact absurd h (by decide)
    · rw [(uF b).1, hM.st b] at h; cases h
    · rw [(uF b).1, hM.st b] at h; cases h
  · have hst := hstkOk b
    obtain ⟨_, _, _, hph, _, _, hR, _⟩ := hA b
    refine ⟨envOk_kept' (hM.envOk b) ⟨(uF b).2.2.2.1, fun a _ => by rw [uM b]; exact ⟨rfl, rfl⟩,
        fun a _ => by rw [uM b]⟩, (uF b).2.1.trans (hM.dit b), by rw [uS b]; exact hal, by
        show (U b).regs.read 30#5 ∈ _
        rw [u30 b]; exact put_site_new, ⟨?_, ?_, ?_, ?_, hR, ?_, ?_, ?_, ?_⟩, u0 b, u2 b,
      (show (30 : Nat) < 2 ^ 32 by decide), (show (120 : Nat) < 2 ^ 32 by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), ?_⟩
    · exact hH.frame _ _ _ _ _ _ _ _ (hM.hinv b) ⟨fun a => by rw [uM b]; exact ⟨rfl, rfl⟩,
        fun a _ _ _ => by rw [uM b], by rw [(uF b).2.2.1], by rw [(uF b).2.2.1],
        by show (U b).os.physMemAvail = (M b).os.physMemAvail; rw [(uF b).2.2.1], (uF b).2.2.2.1⟩
    · exact hErr.frame _ _ _ _ _ (hM.einv b) ⟨fun a _ => by rw [uM b]; exact ⟨rfl, rfl, rfl⟩,
        (uF b).2.2.2.1⟩
    · intro e he; exact List.mem_append_left _ (hOL e he)
    · intro hO
      have hO' : p.O = [] := hO
      simp only [apiPhys, apiCount, apiBytes, apiFirst, hO', newShape, if_true,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.one_mul] at hph
      obtain ⟨_, _, _, _, hcn, hby, _⟩ := hA b
      simp only [apiCount, apiBytes, apiFirst, hO', newShape, if_true,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.one_mul] at hcn hby
      show _ ≤ p.b - _ ∧ _ ≤ p.n - _ ∧ _ ≤ p.t - _
      omega
    · rintro a (h | h)
      · rcases hsecm a h with ⟨h1, h2⟩ | h'
        · exact Or.inl ⟨hLL a h1, h2⟩
        · exact Or.inr h'
      · exact Or.inr (hstk false a h)
    · rintro ⟨-, h | h⟩
      · exact absurd h (by decide)
      · exact h30s h
    · refine ⟨?_, ?_, fun a ha => ?_⟩
      · show p.stackLo.toNat + errStackNeed ≤ (U b).sp.toNat
        rw [uS b]; unfold ctxStackNeed at hsp0; unfold errStackNeed; omega
      · show (U b).sp.toNat ≤ 2 ^ 48; rw [uS b]; omega
      · change stackBelow p.stackLo (U b).sp a at ha
        rw [uS b] at ha
        have h' := hsbB b a ha
        have hk := hM.pk b a (Or.inl (hstk b a h'))
        rw [uM b]
        exact ⟨isRw_of_kept hk.1 hk.2 (hst.2.2 a h').1, (hst.2.2 a h').2⟩
    · intro a ha
      change stackBelow p.stackLo (U b).sp a at ha
      rw [uS b] at ha; exact hstB b a ha
    · rintro i hi ⟨h, -⟩; omega
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [uS, uS], by rw [uP, uP],
      by rw [(uF false).2.2.2.1, (uF true).2.2.2.1]; exact ltp,
      by rw [(uF false).2.2.2.2.2.1, (uF true).2.2.2.2.2.1]; exact lfpsr,
      by rw [(uF false).2.1, (uF true).2.1]; exact ldit,
      by rw [(uF false).2.2.2.2.2.2, (uF true).2.2.2.2.2.2]; exact lexcl,
      by rw [(uF false).1, (uF true).1]; exact lst,
      by rw [(uF false).2.2.1, (uF true).2.2.1]; exact los⟩
    · have hlt := i.isLt
      rcases Nat.lt_or_ge i.toNat 5 with h | h
      · exact uLo i (by omega)
      · have hs : ¬ p.sec.regs i := fun h' => hi ⟨h, Or.inr h'⟩
        have h29 : 29 < i.toNat := by
          rcases Nat.lt_or_ge 29 i.toNat with h' | h'
          · exact h'
          · exact absurd ⟨h, Or.inl h'⟩ hi
        rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
        · have : i = 30#5 := by bv_omega
          subst this; rw [u30, u30]
        · have : i = 31#5 := by bv_omega
          subst this
          rw [uK false _ (by decide) (by decide) (by decide) (by decide),
            uK true _ (by decide) (by decide) (by decide) (by decide)]
          exact lreg _ (fun h => h.elim (fun h => by simp at h) hs)
    · show ((U false).vregs.read i).extractLsb' 0 64 = ((U true).vregs.read i).extractLsb' 0 64
      rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvlo i hi
    · show (U false).mem.perm a = (U true).mem.perm a
      rw [uM, uM]; exact lperm a
    · show (U false).mem.vmMeta a = (U true).mem.vmMeta a
      rw [uM, uM]; exact lvm a
    · show (U false).mem.read8 a = (U true).mem.read8 a
      rw [uM, uM]; exact lmem a ha
  -- after the put
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have hmfP := fun b => (hpost b).1.2.1
  have hpkP := fun b => (hpost b).1.2.2.1
  have tS : ∀ b, (T b).sp = B := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = 0x1005224#64 := fun b => ((habi b).2.1).trans (u30 b)
  have tK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (M b).regs.read i := fun b i h1 h2 =>
    ((habi b).2.2.2.1 i h1 h2).trans (uK b i (by omega) (by rintro rfl; simp at h1)
      (by rintro rfl; simp at h1) (by rintro rfl; simp at h2))
  have notfp : ∀ b a, (InLive p.L a ∨ env.others a ∨ InImage a ∨
        InRange (u - 8#64) (ctxSize + 8) a) → ¬ HeapStatic a →
      ¬ stackBelow p.stackLo B a → ¬ InErrno a → ¬ ErrStatic a → ¬ InLive p.O a →
      ¬ HeapCallFp env (p.L ++ [blkOf u]) p.stackLo (U b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a h1 h2 h3 h4 h5 h6
    rintro (⟨hl, ho, hi⟩ | h | h | h | h | h)
    · rcases h1 with h | h | h | h
      · exact hl (hLL a h)
      · exact ho h
      · exact hi h
      · exact hl ⟨blkOf u, by simp, h⟩
    · exact h2 h
    · rw [uS b] at h; exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
  have hblk : ∀ b a, InRange (u - 8#64) (ctxSize + 8) a → ¬ HeapCallFp env (p.L ++ [blkOf u])
      p.stackLo (U b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha
    obtain ⟨-, h1, h2, h3⟩ := (hfrM b).2.2.2.2 a ha
    refine notfp b a (Or.inr (Or.inr (Or.inr ha))) (fun h => h3 (heapStatic_image h))
      (fun h => h2 (hstB b a h)) (fun h => h3 (errno_image h)) (fun h => h3 (errStatic_image h))
      (fun h => h1 (by obtain ⟨e, he, hin⟩ := h; exact ⟨e, hOL e he, hin⟩))
  have hframeT : ∀ b x, B.toNat ≤ x.toNat → x.toNat + 8 ≤ (pair s₁ s₂ false).sp.toNat →
      (T b).mem.read64 x = (M b).mem.read64 x := by
    intro b x h1 h2
    refine read64_congr (P := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∧
      B.toNat ≤ a.toNat) (fun a ha => ?_) x ?_
    · have ho := hstk false a ha.1
      have hni := env.others_offImage a ho
      rw [(hmfP b a (notfp b a (Or.inr (Or.inl ho)) (fun h => hni (heapStatic_image h))
        (fun h => by unfold stackBelow at h; omega) (fun h => hni (errno_image h))
        (fun h => hni (errStatic_image h))
        (fun h => by
          obtain ⟨e, he, hin⟩ := h
          exact (((hlive false).2 e (hOL e he)).2 a hin).2.1 ho))).2.2, uM b]
    · intro i hi
      have e := toNat_add_of_q806x x i (by omega)
      refine ⟨?_, by rw [e]; omega⟩
      unfold stackBelow; rw [e]; unfold ctxStackNeed at hsp0; omega
  have tAt' : ∀ b (o : BitVec 64), o.toNat + 8 ≤ 64 →
      (T b).mem.read64 (B + o) = (M b).mem.read64 (B + o) := fun b o ho => by
    have e : (B + o).toNat = B.toNat + o.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    exact hframeT b _ (by rw [e]; omega) (by rw [e]; omega)
  have hf0 := hM.f0; have hf8 := hM.f8; have hf16 := hM.f16; have hf32 := hM.f32
  have hf40 := hM.f40; have hf48 := hM.f48; have hf56 := hM.f56
  rw [← hB] at hf0 hf8 hf16 hf32 hf40 hf48 hf56
  have ub := (hfrM false).2.2.2.1
  refine new_free hH hErr hOs hpre hlow (N := N) (Q' := errPush p.Q (errPack 30 120))
    ⟨tP, fun b => (habi b).1, fun b => ((hpT b).2.1).trans ((uF b).2.1.trans (hM.dit b)), hilT,
    fun b => by rw [tS b, hB], fun b => (tK b _ (by decide) (by decide)).trans (hM.r23 b),
    fun b i h1 h2 => (tK b i (by omega) (by omega)).trans (hM.keep b i h1 h2),
    fun b i h1 h2 => by rw [(habi b).2.2.2.2 i h1 h2, (uF b).2.2.2.2.1]; exact hM.vlo b i h1 h2,
    fun b => by rw [← hB, hframeT b B (by omega) (by omega)]; exact hf0 b,
    fun b => by rw [← hB, tAt' b 8#64 (by decide)]; exact hf8 b,
    fun b => by rw [← hB, tAt' b 0x10#64 (by decide)]; exact hf16 b,
    fun b => by rw [← hB, tAt' b 0x20#64 (by decide)]; exact hf32 b,
    fun b => by rw [← hB, tAt' b 0x28#64 (by decide)]; exact hf40 b,
    fun b => by rw [← hB, tAt' b 0x30#64 (by decide)]; exact hf48 b,
    fun b => by rw [← hB, tAt' b 0x38#64 (by decide)]; exact hf56 b,
    ub, fun b a ha => ?_, fun b => ?_, fun b => (hpost b).2.2.1, (hpost false).2.1,
    fun b => ?_, fun b => (hpost b).2.2.2.2, fun b a ha => ?_, fun b a ha => ?_, fun b => ?_,
    fun b => ?_, ?_, by simp [hk32]⟩
  · obtain ⟨r1, r2, r3, r4⟩ := (hfrM b).2.2.2.2 a ha
    have hk := hpkP b a (Or.inr ⟨⟨blkOf u, by simp [putN], ha⟩, id⟩)
    refine ⟨isRw_of_kept hk.1 hk.2 (by rw [uM b]; exact r1), fun h => r2 h, r3, r4⟩
  · rw [readLe_congr 8 _ (fun i hi => ?_)]
    · exact hM.hdr b
    · have hin : InRange (u - 8#64) (ctxSize + 8) (u - 8#64 + BitVec.ofNat 64 i) := by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by unfold ctxSize at ub; omega)]; unfold ctxSize; omega
      rw [(hmfP b _ (hblk b _ hin)).2.2, uM b]
  · have h := (hpost b).2.2.2.1
    simp only [putN] at h
    have e1 : (if N = [] then 0 else 1) * errFirstPhys = apiKeptPhys N [] := by
      simp [apiKeptPhys, apiNFirst]
    have e2 : (if N = [] then 0 else 1) * errFirstCount = apiKeptCount N [] := by
      simp [apiKeptCount, apiNFirst]
    have e3 : (if N = [] then 0 else 1) * errFirstBytes = apiKeptBytes N [] := by
      simp [apiKeptBytes, apiNFirst]
    rw [e1, e2, e3] at h; exact h
  · have hn := ha
    have h1 := hM.mf b a (fun h => hn (by
      rcases h with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact h.elim))
    have h2 := hmfP b a (by
      rintro (⟨hl, ho, hi⟩ | h | h | h | h)
      · exact hn (Or.inl ⟨fun h => hl (hLL a h), ho, hi⟩)
      · exact hn (Or.inr (Or.inl h))
      · rw [uS b] at h; exact hn (Or.inr (Or.inr (Or.inl (hsbB b a h))))
      · exact hn (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hn (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rw [h2.1, h2.2.1, h2.2.2, uM b]; exact h1
  · have h1 := hM.pk b a ha
    have h2 := hpkP b a (by
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hLL a h, id⟩)
    rw [h2.1, h2.2, uM b]; exact h1
  · obtain ⟨_, _, _, hbs, hfs, htr, hsa, hss, hsm, hspd⟩ := (hpost b).1
    exact osK_trans (hM.os b) (osK_trans (osK_of_eq (uF b).2.2.1) ⟨hbs, hfs, htr, hsa, hss, hsm, hspd⟩)
  · exact envKept_trans (hM.ek b) (envKept_trans ⟨(uF b).2.2.2.1, fun a _ => by rw [uM b]; exact ⟨rfl, rfl⟩,
      fun a _ => by rw [uM b]⟩ (hpT b).1)
  · refine lowEqMono ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial,
      fun a h => ?_⟩ hlT
    · rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr h2
      · refine Or.inl ⟨?_, by omega⟩
        rcases Nat.eq_zero_or_pos i.toNat with e | e
        · exact absurd (by bv_omega) h2
        · omega
    · rcases h with h | h
      · exact h
      · exact Or.inr h
    · rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · change stackBelow p.stackLo (U false).sp a at h
        rw [uS false] at h
        exact Or.inr (Or.inl (hsbB false a h))

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewB1
/-!
# q798 `new`, path B (`key_len = 32`): to the method's entry

```
10051c8 mov x0, x23; mov x1, x21; mov x2, x20; mov x3, x19
10051d8 str x22, [x23]         ; ctx->aead
10051dc blr x8                 ; the method (0x1003a94), returning to 0x10051e0
```
`AtMeth`: the states at the method's entry, `MethIn` for the parameter `newP … u 4` (the object
`u`, its block live after `L`, the secrets `secR … 4`), and what the epilogue and the
postconditions need of them.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem read8_write64_congr {m1 m2 : Memory} {a x v : BitVec 64} (h : m1.read8 a = m2.read8 a) :
    (m1.write64 x v).read8 a = (m2.write64 x v).read8 a := by
  unfold Mem.write64; simp only [read8_write8, h]

set_option maxHeartbeats 16000000 in
theorem new_toMeth {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State} {Q : (Bool → State) → Prop}
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    {M : Bool → State} {u : BitVec 64} (hM : NewMid HInv EInv env p (pair s₁ s₂) M u)
    (hk32 : p.key.2 = 32) {V : Bool → State} (hV : BrOut M V 0x10051c8#64)
    (hcont : ∀ W, AtMeth HInv EInv env p (pair s₁ s₂) W u → Reach k (pair s₁ s₂) W Q) :
    Reach k (pair s₁ s₂) V Q := by
  have hA := fun b => (hpre b).2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q806x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hsecm : ∀ a, p.sec.mem a → CallerMem env p.L p.O a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA false
    exact h
  have hhook : ∀ b, OsslHooksOff (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have harg := fun b => new_args_q806x (hA b)
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := by
    intro b; cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.1.symm
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have hsbB : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (pair s₁ s₂ b).sp a := by
    intro b a ha; unfold stackBelow at ha ⊢; rw [hspeq b]; omega
  have hstB : ∀ (_ : Bool) a, stackBelow p.stackLo B a → env.others a := fun _ a h =>
    hstk false a (hsbB false a h)
  have mS : ∀ b, (M b).sp = B := fun b => by rw [hM.sp b, hB]
  have hgV : Good V := fun b =>
    ⟨by rw [hV.mem b]; exact code_of_loaded_q806x (hM.il b), by rw [hV.st b]; exact hM.st b,
      by rw [hV.dit b]; exact hM.dit b⟩
  -- the block
  have hf0 := hM.fresh false
  have hub : (u - 8#64).toNat + (ctxSize + 8) ≤ 2 ^ 48 := hf0.2.2.2.1
  have hu8 : u.toNat = (u - 8#64).toNat + 8 := by unfold ctxSize at hub; bv_omega
  have hu0 : u ≠ 0#64 := by intro e; rw [e] at hu8; simp at hu8
  have hobjB : ∀ a, CtxObj u a → InRange (u - 8#64) (ctxSize + 8) a := by
    rintro a ⟨-, h1, h2⟩; unfold InRange; omega
  have hqO : ∀ i, i < 8 → CtxObj u (u + BitVec.ofNat 64 i) := fun i hi =>
    ctxObj_add hu0 (by unfold ctxSize at hub ⊢; omega) (by unfold ctxSize; omega)
  have hrwQ : ∀ b, RwN (M b).mem u 8 := fun b i hi =>
    ((hM.fresh b).2.2.2.2 _ (hobjB _ (hqO i hi))).1
  have hOimg : ∀ a, CtxObj u a → ¬ InImage a := fun a h =>
    ((hM.fresh false).2.2.2.2 a (hobjB a h)).2.2.2
  have hLL : ∀ a, InLive p.L a → InLive (p.L ++ [blkOf u]) a := by
    rintro a ⟨e, he, hin⟩; exact ⟨e, by simp [he], hin⟩
  -- the moves
  refine stepA_q806x 0x10051c8#64 0x41c8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 23#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV hV.pc (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x10051cc#64 0x41cc (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 21#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x10051d0#64 0x41d0 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 20#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x10051d4#64 0x41d4 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.regs.read 19#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [hV.pc b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- str x22, [x23]
  have v23 : ∀ b, (V b).regs.read 23#5 = u := fun b =>
    (hV.r b _ (by decide) (by decide)).trans (hM.r23 b)
  have v22 : ∀ b, (V b).regs.read 22#5 = aeadAddr p.ae := fun b =>
    (hV.r b _ (by decide) (by decide)).trans (hM.r22 b)
  refine stepStr_q806x 0x10051d8#64 0x41d8 .X64 (.gpr 22#5) (.Offset (.gpr 23#5) 0#64) u
    (fun _ => aeadAddr p.ae) (by rfl) rfl (by omega) (by omega)
    hgV (fun b => by simp only [hV.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => by rw [hV.mem b]; exact hrwQ b) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((23#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, v23 b, BitVec.add_zero]
  · simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x, v22 b]
  have wQ : ∀ b, Wrote (CtxObj u) (M b).mem ((M b).mem.write64 u (aeadAddr p.ae)) := fun b =>
    (Wrote.refl_q806x _ _).then64_q806x _ hqO (hrwQ b)
  -- blr x8
  refine stepA_q806x 0x10051dc#64 0x41dc (.blr (.gpr 8#5))
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.regs.read 8#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨by
        show Code ((V b).mem.writeSized .X64 u (aeadAddr p.ae))
        rw [hV.mem b]; exact code_wrote_q806x (code_of_loaded_q806x (hM.il b)) (wQ b) hOimg,
      by rw [hV.st b]; exact hM.st b, by rw [hV.dit b]; exact hM.dit b⟩)
    (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => exec_blr' _ _ rfl) ?_
  refine reach_named fun W hW => ?_
  have wM : ∀ b, (W b).mem = (M b).mem.write64 u (aeadAddr p.ae) := fun b => by
    subst hW; show (V b).mem.writeSized .X64 u (aeadAddr p.ae) = _; rw [hV.mem b]; rfl
  have wS : ∀ b, (W b).sp = B := fun b => by subst hW; exact (hV.sp b).trans (mS b)
  have wP : ∀ b, (W b).pc = 0x1003a94#64 := fun b => by
    subst hW; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hV.r8 b
  have wF : ∀ b, (W b).status = (M b).status ∧ (W b).dit = (M b).dit ∧ (W b).os = (M b).os ∧
      (W b).tpidrEl0 = (M b).tpidrEl0 ∧ (W b).vregs = (M b).vregs ∧
      (W b).fpsr = (M b).fpsr ∧ (W b).exclFails = (M b).exclFails := by
    intro b
    subst hW; exact ⟨hV.st b, hV.dit b, hV.os b, hV.tp b, hV.vregs b, hV.fpsr b, hV.excl b⟩
  have w30 : ∀ b, (W b).regs.read 30#5 = 0x10051e0#64 := fun b => by
    subst hW; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have w0 : ∀ b, (W b).regs.read 0#5 = u := fun b => by
    subst hW; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v23 b
  have w1 : ∀ b, (W b).regs.read 1#5 = p.key.1 := fun b => by
    subst hW; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact (hV.r b _ (by decide) (by decide)).trans (hM.r21 b)
  have w2 : ∀ b, (W b).regs.read 2#5 = len64 p.key.2 := fun b => by
    subst hW; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact (hV.r b _ (by decide) (by decide)).trans (hM.r20 b)
  have w3 : ∀ b, (W b).regs.read 3#5 = len64 p.k1 := fun b => by
    subst hW; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact (hV.r b _ (by decide) (by decide)).trans (hM.r19 b)
  have wK : ∀ b (i : BitVec 5), 10 ≤ i.toNat → i ≠ 30#5 → (W b).regs.read i = (M b).regs.read i := by
    intro b i h10 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h10
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h10
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h10
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h10
    have n8 : i ≠ 8#5 := by rintro rfl; simp at h10
    have n9 : i ≠ 9#5 := by rintro rfl; simp at h10
    rw [← hV.r b i n8 n9]
    subst hW
    simp only [rd_write_q806x, n0, n1, n2, n3, h30, ↓reduceIte]
  have wW : ∀ b, Wrote (CtxObj u) (M b).mem (W b).mem := fun b => by rw [wM b]; exact wQ b
  have hilW : ∀ b, ImageLoaded (W b) := fun b => imageLoaded_wrote (s := M b) (hM.il b) (wW b) hOimg
  have ekMW : ∀ b, EnvKept (M b) (W b) := fun b =>
    ⟨(wF b).2.2.2.1, fun a _ => ⟨(wW b).perm a, (wW b).vm a⟩,
      fun a ha => (wW b).rd a (fun h => hOimg a h (frozen_image ha))⟩
  have hkey : ∀ b a, InBuf p.key a → (M b).mem.read8 a = (pair s₁ s₂ b).mem.read8 a ∧
      CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo (pair s₁ s₂ false).sp a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hall, _⟩ := hA b
    have hin : p.key ∈ (newShape p).all := by simp [newShape, Shape.all]
    obtain ⟨hcm, hns, _, _⟩ := hall _ hin a ha
    have hni : ¬ InImage a := by
      rcases hcm with ⟨⟨e, he, hi⟩, -⟩ | h
      · exact (((hlive b).2 e he).2 a hi).2.2
      · exact env.others_offImage a h
    refine ⟨((hM.mf b) a ?_).2.2, hcm, by rw [← hspeq b]; exact hns⟩
    rintro (⟨h1, h2, -⟩ | h | h | h | h)
    · rcases hcm with ⟨hl, -⟩ | ho
      · exact h1 hl
      · exact h2 ho
    · exact hni (heapStatic_image h)
    · exact hns h
    · exact hni (errno_image h)
    · exact h
  have hkeyO : ∀ a, InBuf p.key a → ¬ InRange (u - 8#64) (ctxSize + 8) a := by
    intro a ha hr
    obtain ⟨-, h1, h2, -⟩ := (hM.fresh false).2.2.2.2 a hr
    rcases (hkey false a ha).2.1 with ⟨hl, -⟩ | ho
    · exact h1 hl
    · exact h2 ho
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hM.low
  have wR : ∀ b (o : BitVec 64), o.toNat + 8 ≤ 64 → (W b).mem.read64 (B + o) = (M b).mem.read64 (B + o) := by
    intro b o ho
    have e : (B + o).toNat = B.toNat + o.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    refine read64_congr (P := fun a => ¬ CtxObj u a) (fun a h => (wW b).rd a h) _ (fun i hi h => ?_)
    have e2 := toNat_add_of_q806x (B + o) i (by omega)
    have hs : stackBelow p.stackLo (pair s₁ s₂ false).sp (B + o + BitVec.ofNat 64 i) := by
      unfold stackBelow; rw [e2, e]; unfold ctxStackNeed at hsp0; omega
    exact ((hM.fresh false).2.2.2.2 _ (hobjB _ h)).2.2.1 (hstk false _ hs)
  have hf0 := hM.f0; have hf8 := hM.f8; have hf16 := hM.f16; have hf32 := hM.f32
  have hf40 := hM.f40; have hf48 := hM.f48; have hf56 := hM.f56
  rw [← hB] at hf0 hf8 hf16 hf32 hf40 hf48 hf56
  have hEI := fun b => hErr.frame _ _ _ _ _ (hM.einv b) ⟨fun a ha => ⟨(wW b).perm a, (wW b).vm a,
      (wW b).rd a (fun h => by
        rcases ha with hs | ⟨e, he, hin⟩
        · exact hOimg a h (errStatic_image hs)
        · exact ((hM.fresh b).2.2.2.2 a (hobjB a h)).2.1 ⟨e, hOL e he, hin⟩)⟩, (wF b).2.2.2.1⟩
  refine hcont W ⟨⟨fun b => ?_, ⟨hu0, blkOf u, by simp [newP], fun h => ?_, hobjB⟩,
    (hpre false).2.2.2.2.2.2, hk32, fun b => by
      show (W b).mem.read64 u = aeadAddr p.ae
      rw [wM b, read64_write64_same], fun b => envOk_kept'
      (hM.envOk b) (ekMW b), fun b => (wF b).2.1.trans (hM.dit b), fun b => (wF b).1.trans (hM.st b),
    hilW, wP, w30, fun b => by rw [wS b]; exact hal, ?_⟩, fun b => by rw [wS b, hB], fun b => ?_,
    fun b i h1 h2 => (wK b i (by omega) (by rintro rfl; simp at h2)).trans (hM.keep b i h1 h2),
    fun b i h1 h2 => by rw [(wF b).2.2.2.2.1]; exact hM.vlo b i h1 h2,
    fun b => by rw [← hB]; have := wR b 0#64 (by decide); simp only [BitVec.add_zero] at this
                rw [this]; exact hf0 b,
    fun b => by rw [← hB, wR b 8#64 (by decide)]; exact hf8 b,
    fun b => by rw [← hB, wR b 0x10#64 (by decide)]; exact hf16 b,
    fun b => by rw [← hB, wR b 0x20#64 (by decide)]; exact hf32 b,
    fun b => by rw [← hB, wR b 0x28#64 (by decide)]; exact hf40 b,
    fun b => by rw [← hB, wR b 0x30#64 (by decide)]; exact hf48 b,
    fun b => by rw [← hB, wR b 0x38#64 (by decide)]; exact hf56 b,
    hub, (hM.fresh false).1, (hM.fresh false).2.2.1, fun b a ha => ?_, fun b => ?_,
    fun b a ha => by rw [(wW b).rd a (fun h => hkeyO a ha (hobjB a h))]; exact (hkey b a ha).1,
    fun b a ha => ?_, fun b a ha => ?_, fun b => osK_trans (hM.os b) (osK_of_eq (wF b).2.2.1),
    fun b => envKept_trans (hM.ek b) (ekMW b)⟩
  · -- the method's `ApiPre`
    have hst := hstkOk b
    obtain ⟨_, _, _, hph, hcn, hby, hR, _, _, _, hbd, hrd, _, hall, _⟩ := hA b
    have hin : p.key ∈ (newShape p).all := by simp [newShape, Shape.all]
    refine ⟨?_, hEI b, fun e he => List.mem_append_left _ (hOL e he), ?_, ?_, ?_, hR,
      fun r hr => by simp [methShape] at hr, ?_, ⟨fun i hi _ _ => ?_, fun j hj => ?_⟩,
      fun x hx => ?_, fun x hx a ha => ?_, fun x hx => by simp [methShape] at hx,
      fun x hx a ha => ?_, by simp [methShape], fun j hj => by simp [methShape] at hj,
      fun o _ x hx => by simp [methShape] at hx, by simp [methShape],
      fun c hc => by simp [methShape] at hc, fun a ha => ?_, fun x hx => by simp [methShape] at hx,
      fun a ha => ?_, fun i hi _ => ?_, ?_, ⟨?_, ?_, fun a ha => ?_⟩, fun a ha => ?_⟩
    · exact hH.frame _ _ _ _ _ _ _ _ (hM.hinv b) ⟨fun a => ⟨(wW b).perm a, (wW b).vm a⟩,
        fun a hL _ _ => (wW b).rd a (fun h => hL ⟨blkOf u, by simp [newP], hobjB a h⟩),
        by rw [(wF b).2.2.1], by rw [(wF b).2.2.1],
        by show (W b).os.physMemAvail = (M b).os.physMemAvail; rw [(wF b).2.2.1], (wF b).2.2.2.1⟩
    · unfold apiPhys newShape at hph
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hph
      show apiFirst p * errFirstPhys + 0 ≤ p.b - mallocPhysCost (ctxSize + 8)
      omega
    · unfold apiCount newShape at hcn
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hcn
      show apiFirst p * errFirstCount + 0 ≤ p.n - mapCountCost (ctxSize + 8)
      omega
    · unfold apiBytes newShape at hby
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hby
      show apiFirst p * errFirstBytes + 0 ≤ p.t - mapByteCost (ctxSize + 8)
      omega
    · intro a ha
      have hi := hook_image ha
      have hnf : ¬ HeapCallFp env p.L p.stackLo (pair s₁ s₂ b) (fun _ => False) a := by
        rintro (⟨-, -, h⟩ | h | h | h | h)
        · exact h hi
        · exact hook_not_heapStatic ha h
        · exact env.others_offImage a (hstk b a h) hi
        · exact hook_not_errno ha h
        · exact h
      have h1 := hM.mf b a hnf
      obtain ⟨r1, r2⟩ := hhook b a ha
      refine ⟨isReadable_congr ⟨((wW b).perm a).trans h1.1, ((wW b).vm a).trans h1.2.1⟩ r1, ?_⟩
      rw [(wW b).rd a (fun h => hOimg a h hi), h1.2.2]; exact r2
    · simp only [methShape, newP, List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact w0 b
      · exact w1 b
      · exact w2 b
      · exact w3 b
    · simp [methShape] at hj; omega
    · simp only [methShape, newP, Shape.all, List.nil_append, List.append_nil,
        List.map_nil, List.mem_singleton] at hx
      subst hx; exact hbd _ hin
    · simp only [methShape, newP, List.append_nil, List.mem_singleton] at hx
      subst hx
      have hk := hM.pk b a (by
        rcases (hkey b a ha).2.1 with ⟨hl, -⟩ | ho
        · exact Or.inr hl
        · exact Or.inl ho)
      exact isReadable_congr ⟨((wW b).perm a).trans hk.1, ((wW b).vm a).trans hk.2⟩
        (hrd _ (by simp [newShape]) a ha)
    · simp only [methShape, newP, Shape.all, List.nil_append, List.append_nil,
        List.map_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨-, hcm, hns⟩ := hkey b a ha
      refine ⟨?_, fun h => hns (by rw [wS b] at h; exact hsbB false a h), ?_, ?_⟩
      · rcases hcm with ⟨hl, hO⟩ | ho
        · exact Or.inl ⟨hLL a hl, hO⟩
        · exact Or.inr ho
      · unfold StackArgBytes InRange; simp [methShape]
      · exact fun h => hkeyO a ha (hobjB a h)
    · rcases ha with h | h
      · rcases hsecm a h with ⟨hl, hO⟩ | ho
        · exact Or.inl ⟨hLL a hl, hO⟩
        · exact Or.inr ho
      · exact Or.inr (hstk false a h)
    · unfold StackArgBytes InRange at ha; simp [methShape] at ha; omega
    · simp only [methShape, newP, List.length_cons, List.length_nil] at hi
      rintro (⟨h, -⟩ | h)
      · omega
      · exact (harg b).2.2.2.2 i (by omega) h
    · rintro (⟨-, h⟩ | h)
      · simp at h
      · exact h30s h
    · show p.stackLo.toNat + (ctxStackNeed - 64) ≤ (W b).sp.toNat
      rw [wS b]; unfold ctxStackNeed at hsp0 ⊢; omega
    · show (W b).sp.toNat ≤ 2 ^ 48; rw [wS b]; omega
    · change stackBelow p.stackLo (W b).sp a at ha
      rw [wS b] at ha
      have h' := hsbB b a ha
      have hk := hM.pk b a (Or.inl (hstk b a h'))
      exact ⟨(wW b).isRw (isRw_of_kept hk.1 hk.2 (hst.2.2 a h').1), (hst.2.2 a h').2⟩
    · change stackBelow p.stackLo (W b).sp a at ha
      rw [wS b] at ha; exact hstB b a ha
  · simp only [newP] at h
    have hin : InRange (u - 8#64) (ctxSize + 8) (u - 8#64) :=
      ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by unfold ctxSize; omega)⟩
    exact ((hM.fresh false).2.2.2.2 (u - 8#64) hin).2.1 ⟨blkOf u, hOL _ h, hin⟩
  · -- the secrets at the method's entry
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [wS, wS], by rw [wP, wP],
      by rw [(wF false).2.2.2.1, (wF true).2.2.2.1]; exact ltp,
      by rw [(wF false).2.2.2.2.2.1, (wF true).2.2.2.2.2.1]; exact lfpsr,
      by rw [(wF false).2.1, (wF true).2.1]; exact ldit,
      by rw [(wF false).2.2.2.2.2.2, (wF true).2.2.2.2.2.2]; exact lexcl,
      by rw [(wF false).1, (wF true).1]; exact lst,
      by rw [(wF false).2.2.1, (wF true).2.2.1]; exact los⟩
    · show (W false).regs.read i = (W true).regs.read i
      have hlt := i.isLt
      have hs : ¬ p.sec.regs i := fun h => hi (Or.inr h)
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 30 ∨
        i.toNat = 31 ∨ (4 ≤ i.toNat ∧ i.toNat ≤ 29)) with e | e | e | e | e | e | e
      · have : i = 0#5 := by bv_omega
        subst this; rw [w0, w0]
      · have : i = 1#5 := by bv_omega
        subst this; rw [w1, w1]
      · have : i = 2#5 := by bv_omega
        subst this; rw [w2, w2]
      · have : i = 3#5 := by bv_omega
        subst this; rw [w3, w3]
      · have : i = 30#5 := by bv_omega
        subst this; rw [w30, w30]
      · have : i = 31#5 := by bv_omega
        subst this
        rw [wK false _ (by decide) (by decide), wK true _ (by decide) (by decide)]
        exact lreg _ (fun h => h.elim (fun h => by simp at h) hs)
      · exact absurd (Or.inl e) hi
    · show ((W false).vregs.read i).extractLsb' 0 64 = ((W true).vregs.read i).extractLsb' 0 64
      rw [(wF false).2.2.2.2.1, (wF true).2.2.2.2.1]; exact lvlo i hi
    · show (W false).mem.perm a = (W true).mem.perm a
      rw [(wW false).perm, (wW true).perm]; exact lperm a
    · show (W false).mem.vmMeta a = (W true).mem.vmMeta a
      rw [(wW false).vm, (wW true).vm]; exact lvm a
    · show (W false).mem.read8 a = (W true).mem.read8 a
      rw [wM, wM]; exact read8_write64_congr (lmem a ha)
  · exact (wK b _ (by decide) (by decide)).trans (hM.r23 b)
  · obtain ⟨r1, r2, r3, r4⟩ := (hM.fresh b).2.2.2.2 a ha
    exact ⟨(wW b).isRw r1, r2, r3, r4⟩
  · rw [readLe_congr 8 _ (fun i hi => (wW b).rd _ ?_)]
    · exact hM.hdr b
    · rintro ⟨-, h1, -⟩
      rw [toNat_add_of_q806x _ _ (by unfold ctxSize at hub; omega)] at h1; omega
  · have h1 := hM.mf b a ha
    rw [(wW b).perm, (wW b).vm, (wW b).rd a (fun h => ha (Or.inl ?_))]
    · exact h1
    · obtain ⟨-, h2, h3, h4⟩ := (hM.fresh b).2.2.2.2 a (hobjB a h)
      exact ⟨h2, h3, h4⟩
  · have h1 := hM.pk b a ha
    rw [(wW b).perm, (wW b).vm]; exact h1

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewB2
/-!
# q798 `new`, path B, success (`key_len = 32`, `tag_len ≤ 16`)

```
1003a94 …                      ; the method (`meth_C`), returning 1
10051e0 cbz w0, 1005224        ; not taken
10051e4 mov x0, x23
10051e8 b 1005234              ; the epilogue (`new_epi`)
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem new_ok {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    {W : Bool → State} {u : BitVec 64} (hW : AtMeth HInv EInv env p (pair s₁ s₂) W u)
    (hk16 : p.k1 ≤ 16) :
    Reach k (pair s₁ s₂) W (NewQ HInv EInv env p (pair s₁ s₂)) := by
  have hA := fun b => (hpre b).2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q806x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := by
    intro b; cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.1.symm
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hsbB : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (pair s₁ s₂ b).sp a := by
    intro b a ha; unfold stackBelow at ha ⊢; rw [hspeq b]; omega
  have wS : ∀ b, (W b).sp = B := fun b => by rw [hW.sp b, hB]
  -- the block
  have hub := hW.ub
  have hu8 : u.toNat = (u - 8#64).toNat + 8 := by unfold ctxSize at hub; bv_omega
  have hu0 : u ≠ 0#64 := by intro e; rw [e] at hu8; simp at hu8
  have hobjB : ∀ a, CtxObj u a → InRange (u - 8#64) (ctxSize + 8) a := by
    rintro a ⟨-, h1, h2⟩; unfold InRange; omega
  have hk32 : p.key.2 = 32 := hW.mi.k32
  have hLL : ∀ a, InLive p.L a → InLive (p.L ++ [blkOf u]) a := by
    rintro a ⟨e, he, hin⟩; exact ⟨e, by simp [he], hin⟩
  have hbL : ∀ a, InRange (u - 8#64) (ctxSize + 8) a → InLive (p.L ++ [blkOf u]) a :=
    fun a h => ⟨blkOf u, by simp, h⟩
  have hOO : ∀ a, InLive p.O a → InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a := by
    rintro a ⟨e, he, hin⟩
    have hf := ((hlive false).2 e (hOL e he)).2 a hin
    exact ⟨⟨e, hOL e he, hin⟩, hf.2.1, hf.2.2⟩
  refine meth_C hH hErr hW.mi hra hk16 (fun T w hilT hlT hpT => ?_)
  have hP := fun b => (hpT b).2.2
  have hAP := fun b => (hP b).1
  have abi := fun b => (hAP b).1.1
  have mfT := fun b => (hAP b).1.2.1
  have pkT := fun b => (hAP b).1.2.2.1
  have hw1 : w.1 = [] := (hP false).2.2.1 hk16
  have tS : ∀ b, (T b).sp = B := fun b => (abi b).2.2.1.trans (wS b)
  have tP : ∀ b, (T b).pc = 0x10051e0#64 := fun b => (abi b).2.1.trans (hW.mi.x30 b)
  have tD : ∀ b, (T b).dit = true := fun b => (hpT b).2.1.trans (hW.mi.dit b)
  have hgT : ∀ b, Code (T b).mem ∧ (T b).status = .Running ∧ (T b).dit = true := fun b =>
    ⟨code_of_loaded_q806x (hilT b), (abi b).1, tD b⟩
  have hr : ∀ b, ((T b).regs.read 0#5).setWidth 32 ≠ 0#32 := by
    intro b
    have h : retInt (T b) = boolInt (decide (p.k1 ≤ 16)) := (hP b).2.1
    rw [decide_eq_true hk16] at h
    unfold retInt at h
    rw [show (T b).regs.read 0#5 = (T b).regs.read 0 from rfl, h]; decide
  -- outside the method's footprint
  have nfp : ∀ b a, (InLive p.L a ∨ env.others a ∨ InImage a ∨
        InRange (u - 8#64) (ctxSize + 8) a) → ¬ HeapStatic a →
      ¬ stackBelow p.stackLo B a → ¬ InErrno a → ¬ ErrStatic a → ¬ InLive p.O a →
      ¬ CtxObj u a →
      ¬ HeapCallFp env (newP p (pair s₁ s₂ false).sp u 4).L p.stackLo (W b)
        (fun a => ErrStatic a ∨ InLive (newP p (pair s₁ s₂ false).sp u 4).O a ∨
          CtxObj (newP p (pair s₁ s₂ false).sp u 4).q a ∨
          ∃ x ∈ (methShape (newP p (pair s₁ s₂ false).sp u 4)).outs ++
            (methShape (newP p (pair s₁ s₂ false).sp u 4)).cells.map cellBuf, InBuf x a) a := by
    intro b a h1 h2 h3 h4 h5 h6 h7
    rintro (⟨hl, ho, hi⟩ | h | h | h | h | h | h | ⟨x, hx, -⟩)
    · rcases h1 with h | h | h | h
      · exact hl (hLL a h)
      · exact ho h
      · exact hi h
      · exact hl (hbL a h)
    · exact h2 h
    · rw [wS b] at h; exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · simp [methShape] at hx
  -- the frame bytes survive the method
  have tRd : ∀ b x, B.toNat ≤ x.toNat → x.toNat + 8 ≤ (pair s₁ s₂ false).sp.toNat →
      (T b).mem.read64 x = (W b).mem.read64 x := by
    intro b x h1 h2
    refine read64_congr (P := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∧
      B.toNat ≤ a.toNat) (fun a ha => ?_) x ?_
    · have ho := hstk false a ha.1
      have hni := env.others_offImage a ho
      exact (mfT b a (nfp b a (Or.inr (Or.inl ho)) (fun h => hni (heapStatic_image h))
        (fun h => by unfold stackBelow at h; omega) (fun h => hni (errno_image h))
        (fun h => hni (errStatic_image h)) (fun h => (hOO a h).2.1 ho)
        (fun h => (hW.blk b a (hobjB a h)).2.2.1 ho))).2.2
    · intro i hi
      have e := toNat_add_of_q806x x i (by omega)
      refine ⟨?_, by rw [e]; omega⟩
      unfold stackBelow; rw [e]; unfold ctxStackNeed at hsp0; omega
  -- cbz w0 (not taken)
  refine stepA_q806x 0x10051e0#64 0x41e0 (.cbz .W32 false (.gpr 0#5) 0x44#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT tP (fun b => hra b _ (by decide))
    (fun b => by rw [exec_cbz32 _ _ _ rfl, if_neg (hr b)]) ?_
  -- mov x0, x23
  refine stepA_q806x 0x10051e4#64 0x41e4 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 23#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 23#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT (fun b => by show (T b).pc + 4#64 = _; rw [tP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- b 1005234
  refine stepA_q806x 0x10051e8#64 0x41e8 (.b 0x4c#64)
    (fun _ t => { t with pc := t.pc + 0x4c#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [tP b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_b _ _) ?_
  refine reach_named fun E hE' => ?_
  have eM : ∀ b, (E b).mem = (T b).mem := fun b => by subst hE'; rfl
  have eR : ∀ b (i : BitVec 5), i ≠ 0#5 → (E b).regs.read i = (T b).regs.read i := by
    intro b i h0; subst hE'; simp only [rd_write_q806x, h0, if_false]
  have t23 : ∀ b, (T b).regs.read 23#5 = u := fun b =>
    ((abi b).2.2.2.1 23#5 (by decide) (by decide)).trans (hW.x23 b)
  have e0 : ∀ b, (E b).regs.read 0#5 = u := fun b => by
    subst hE'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact t23 b
  have eF : ∀ b, (E b).status = (T b).status ∧ (E b).dit = (T b).dit ∧ (E b).os = (T b).os ∧
      (E b).tpidrEl0 = (T b).tpidrEl0 ∧ (E b).vregs = (T b).vregs ∧ (E b).sp = (T b).sp := fun b => by
    subst hE'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have tAt : ∀ b (o : BitVec 64), o.toNat + 8 ≤ 64 →
      (E b).mem.read64 (B + o) = (W b).mem.read64 (B + o) := by
    intro b o ho
    rw [eM b]
    have e := toNat_add_of_q806x B o.toNat (by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    exact tRd b _ (by rw [e]; omega) (by rw [e]; omega)
  have hfr := hW.f0; have hf8 := hW.f8; have hf16 := hW.f16; have hf32 := hW.f32
  have hf40 := hW.f40; have hf48 := hW.f48; have hf56 := hW.f56
  rw [← hB] at hfr hf8 hf16 hf32 hf40 hf48 hf56
  refine new_epi hpre hlow (w := w) (x := u)
    ⟨fun b => by subst hE'; show (T b).pc + 4#64 + 4#64 + 0x4c#64 = _; rw [tP b]; rfl,
    fun b => (eF b).1.trans (abi b).1, fun b => (eF b).2.1.trans (tD b),
    fun b => imageLoaded_of_mem (hilT b) (eM b), fun b => by rw [(eF b).2.2.2.2.2, tS b, hB],
    e0, fun b i h1 h2 => ?_, fun b i h1 h2 => ?_,
    fun b => by
      rw [← hB]
      have := tAt b 0#64 (by decide)
      simp only [BitVec.add_zero] at this
      exact this.trans (hfr b),
    fun b => by rw [← hB]; exact (tAt b 8#64 (by decide)).trans (hf8 b),
    fun b => by rw [← hB]; exact (tAt b 0x10#64 (by decide)).trans (hf16 b),
    fun b => by rw [← hB]; exact (tAt b 0x20#64 (by decide)).trans (hf32 b),
    fun b => by rw [← hB]; exact (tAt b 0x28#64 (by decide)).trans (hf40 b),
    fun b => by rw [← hB]; exact (tAt b 0x30#64 (by decide)).trans (hf48 b),
    fun b => by rw [← hB]; exact (tAt b 0x38#64 (by decide)).trans (hf56 b),
    fun b a ha => ?_, ?_, fun b S' hm hos htp hx0 hret => ?_⟩
  · have hne0 : i ≠ 0#5 := by rintro rfl; simp at h1
    rw [eR b i hne0, (abi b).2.2.2.1 i (by omega) (by omega)]
    exact hW.keep b i h1 h2
  · rw [(eF b).2.2.2.2.1, (abi b).2.2.2.2 i h1 h2]; exact hW.vlo b i h1 h2
  · have ho := hstk false a ha
    have hk := hW.pk b a (Or.inl ho)
    have hk2 := pkT b a (Or.inl ho)
    rw [eM b, hk2.1, hk2.2, hk.1, hk.2]
    exact ⟨rfl, rfl⟩
  · -- the secrets
    obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
      hlT
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
      by rw [(eF false).2.2.2.2.2, (eF true).2.2.2.2.2]; exact tsp,
      by subst hE'; show (T false).pc + 4#64 + 4#64 + 0x4c#64 = (T true).pc + 4#64 + 4#64 + 0x4c#64
         rw [tP, tP],
      by rw [(eF false).2.2.2.1, (eF true).2.2.2.1]; exact ttp,
      by subst hE'; exact tfpsr, by rw [(eF false).2.1, (eF true).2.1]; exact tdit,
      by subst hE'; exact texcl, by rw [(eF false).1, (eF true).1]; exact tst,
      by rw [(eF false).2.2.1, (eF true).2.2.1]; exact tos⟩
    · show (E false).regs.read i = (E true).regs.read i
      by_cases h0 : i = 0#5
      · subst h0; rw [e0, e0]
      rw [eR false i h0, eR true i h0]
      refine treg i ?_
      rintro ((⟨h1, h2⟩ | h) | ⟨h1, h2⟩)
      · exact hi (Or.inl ⟨by omega, h2⟩)
      · exact hi (Or.inr h)
      · exact hi (Or.inl ⟨by
          rcases Nat.eq_zero_or_pos i.toNat with e | e
          · exact absurd (by bv_omega) h2
          · omega, by omega⟩)
    · show ((E false).vregs.read i).extractLsb' 0 64 = ((E true).vregs.read i).extractLsb' 0 64
      rw [(eF false).2.2.2.2.1, (eF true).2.2.2.2.1]
      exact tvlo i (fun h => hi (h.elim id Or.inr))
    · show (E false).mem.perm a = (E true).mem.perm a
      rw [eM, eM]; exact tperm a
    · show (E false).mem.vmMeta a = (E true).mem.vmMeta a
      rw [eM, eM]; exact tvm a
    · show (E false).mem.read8 a = (E true).mem.read8 a
      rw [eM, eM]
      refine tmem a ?_
      rintro ((h | h) | ⟨x, hx, -⟩ | h | h | h)
      · exact ha (Or.inl (Or.inl h))
      · exact ha (Or.inl (Or.inr h))
      · simp [methShape] at hx
      · change stackBelow p.stackLo (W false).sp a at h
        rw [wS false] at h
        exact ha (Or.inl (Or.inr (hsbB false a h)))
      · exact ha (Or.inr ⟨hu0, h⟩)
      · exact h
  · -- the postcondition
    have hx0' : S'.regs.read 0 = u := hx0
    have hcp := (hAP b).1
    obtain ⟨_, -, -, hbs, hfs, htr, hsa, hss, hsm, hspd⟩ := hcp
    have os3 : OsK (T b) S' := osK_of_eq (hos.trans (eF b).2.2.1)
    have os2 : OsK (W b) (T b) := ⟨hbs, hfs, htr, hsa, hss, hsm, hspd⟩
    have osE : OsK (pair s₁ s₂ b) S' := osK_trans (hW.os b) (osK_trans os2 os3)
    have ekS : EnvKept (pair s₁ s₂ b) S' := envKept_trans (hW.ek b) (envKept_trans (hpT b).1
      ⟨htp.trans (eF b).2.2.2.1, fun a _ => by rw [hm, eM b]; exact ⟨rfl, rfl⟩,
        fun a _ => by rw [hm, eM b]⟩)
    have hfr' : HeapFrame env (p.L ++ [blkOf u]) (T b) S' :=
      ⟨fun a => by rw [hm, eM b]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [hm, eM b], by rw [hos, (eF b).2.2.1], by rw [hos, (eF b).2.2.1],
      by show S'.os.physMemAvail = (T b).os.physMemAvail; rw [hos, (eF b).2.2.1],
      htp.trans (eF b).2.2.2.1⟩
    -- the block's bytes outside the object
    have hpre8 : ∀ a, InRange (u - 8#64) (ctxSize + 8) a → ¬ CtxObj u a →
        S'.mem.read8 a = (W b).mem.read8 a := by
      intro a ha hn
      have hb := hW.blk b a ha
      rw [hm, eM b]
      exact (mfT b a (nfp b a (Or.inr (Or.inr (Or.inr ha)))
        (fun h => hb.2.2.2 (heapStatic_image h))
        (fun h => hb.2.2.1 (hstk false a (hsbB false a h)))
        (fun h => hb.2.2.2 (errno_image h)) (fun h => hb.2.2.2 (errStatic_image h))
        (fun h => hb.2.1 (hOO a h).1) hn)).2.2
    refine ⟨?_, ekS⟩
    simp only [NewPost, hx0', if_neg hu0]
    refine ⟨by simp [hk32, hk16, hu0], ?_, fun _ => ⟨?_, ?_⟩⟩
    · refine ⟨⟨hret, fun a ha => ?_, fun a ha => ?_, osE.1, osE.2.1, osE.2.2.1, osE.2.2.2.1,
        osE.2.2.2.2.1, osE.2.2.2.2.2.1, osE.2.2.2.2.2.2⟩, fun _ => hw1, fun e he => ?_, ?_, ?_⟩
      · -- memory frame
        have hnb : ¬ InRange (u - 8#64) (ctxSize + 8) a := fun h =>
          ha (Or.inl ⟨(hW.blk b a h).2.1, (hW.blk b a h).2.2.1, (hW.blk b a h).2.2.2⟩)
        have h1 := hW.mf b a (fun h => ha (by
          rcases h with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact h.elim))
        have h3 := mfT b a (by
          rintro (⟨hl, ho, hi⟩ | h | h | h | h | h | h | ⟨x, hx, -⟩)
          · exact ha (Or.inl ⟨fun h => hl (hLL a h), ho, hi⟩)
          · exact ha (Or.inr (Or.inl h))
          · rw [wS b] at h; exact ha (Or.inr (Or.inr (Or.inl (hsbB b a h))))
          · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact hnb (hobjB a h)
          · simp [methShape] at hx)
        rw [hm, eM b, h3.1, h3.2.1, h3.2.2, h1.1, h1.2.1, h1.2.2]
        exact ⟨rfl, rfl, rfl⟩
      · -- permissions
        have hk := hW.pk b a (ha.elim Or.inl (fun h => Or.inr h.1))
        have hk2 := pkT b a (by
          rcases ha with h | ⟨h, -⟩
          · exact Or.inl h
          · exact Or.inr ⟨hLL a h, id⟩)
        rw [hm, eM b, hk2.1, hk2.2, hk.1, hk.2]
        exact ⟨rfl, rfl⟩
      · -- the block
        rw [hw1, List.nil_append, List.mem_singleton] at he
        subst he
        refine ⟨hW.ne, by show 0 < ctxSize + 8; omega, hW.al, hub, fun a ha => ?_⟩
        obtain ⟨r1, r2, r3, r4⟩ := hW.blk b a ha
        have hk2 := pkT b a (Or.inr ⟨hbL a ha, id⟩)
        refine ⟨?_, r2, r3, r4⟩
        rw [hm, eM b]
        exact isRw_of_kept hk2.1 hk2.2 r1
      · -- the allocator
        have hT : HInv env (p.L ++ [blkOf u]) p.R
            (p.b - mallocPhysCost (ctxSize + 8) - apiKeptPhys [] [])
            (p.n - mapCountCost (ctxSize + 8) - apiKeptCount [] [])
            (p.t - mapByteCost (ctxSize + 8) - apiKeptBytes [] []) (T b) := by
          have := (hAP b).2.2.2.1
          rw [hw1, List.append_nil, List.append_nil] at this
          exact this
        rw [hw1, List.append_nil]
        refine hH.frame _ _ _ _ _ _ _ _ (hH.mono _ _ _ _ _ _ _ _ _ _ hT ?_ ?_ ?_) hfr'
        · unfold apiKeptPhys apiNFirst; simp
        · unfold apiKeptCount apiNFirst; simp
        · unfold apiKeptBytes apiNFirst; simp
      · -- the queue
        refine hErr.frame _ _ _ _ _ ((hAP b).2.2.2.2) ⟨fun a _ => ?_, ?_⟩
        · rw [hm, eM b]; exact ⟨rfl, rfl, rfl⟩
        · exact htp.trans (eF b).2.2.2.1
    · -- the header
      rw [readLe_congr 8 _ (fun i hi => hpre8 _ ?_ ?_)]
      · exact hW.hdr b
      · unfold InRange; rw [toNat_add_of_q806x _ _ (by unfold ctxSize at hub; omega)]; omega
      · rintro ⟨-, h1, -⟩
        rw [toNat_add_of_q806x _ _ (by unfold ctxSize at hub; omega)] at h1; omega
    · -- the context
      have hc : Q791.Ctx.CInv env u ⟨p.ae, bufBytes (W b).mem p.key, effTagLen p.k1, false⟩ (T b) :=
        (hP b).2.2.2 hk16
      have hkb : p.key.1.toNat + 32 ≤ 2 ^ 48 := (meth_key_facts (hW.mi.A b) hk32).1
      have hbuf : bufBytes (W b).mem p.key = bufBytes (pair s₁ s₂ b).mem p.key := by
        unfold bufBytes
        refine readBytes_congr (P := InBuf p.key) (hW.key b) _ _ (fun j hj => ?_)
        unfold InBuf InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
      rw [hbuf] at hc
      unfold Q791.Ctx.CInv at hc ⊢
      rw [hm, eM b]; exact hc

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.NewB3
/-!
# q798 `new`, path B, failure (`key_len = 32`, `tag_len > 16`)

```
1003a94 …                      ; the method (`meth_B`), returning 0
10051e0 cbz w0, 1005224        ; taken: free the object (`new_free`)
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem new_bad {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    {W : Bool → State} {u : BitVec 64} (hW : AtMeth HInv EInv env p (pair s₁ s₂) W u)
    (hk16 : 16 < p.k1) :
    Reach k (pair s₁ s₂) W (NewQ HInv EInv env p (pair s₁ s₂)) := by
  have hA := fun b => (hpre b).2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q806x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := by
    intro b; cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.1.symm
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hsbB : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (pair s₁ s₂ b).sp a := by
    intro b a ha; unfold stackBelow at ha ⊢; rw [hspeq b]; omega
  have wS : ∀ b, (W b).sp = B := fun b => by rw [hW.sp b, hB]
  -- the block
  have hub := hW.ub
  have hu8 : u.toNat = (u - 8#64).toNat + 8 := by unfold ctxSize at hub; bv_omega
  have hu0 : u ≠ 0#64 := by intro e; rw [e] at hu8; simp at hu8
  have hobjB : ∀ a, CtxObj u a → InRange (u - 8#64) (ctxSize + 8) a := by
    rintro a ⟨-, h1, h2⟩; unfold InRange; omega
  have hk32 : p.key.2 = 32 := hW.mi.k32
  have hLL : ∀ a, InLive p.L a → InLive (p.L ++ [blkOf u]) a := by
    rintro a ⟨e, he, hin⟩; exact ⟨e, by simp [he], hin⟩
  have hbL : ∀ a, InRange (u - 8#64) (ctxSize + 8) a → InLive (p.L ++ [blkOf u]) a :=
    fun a h => ⟨blkOf u, by simp, h⟩
  have hOO : ∀ a, InLive p.O a → InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a := by
    rintro a ⟨e, he, hin⟩
    have hf := ((hlive false).2 e (hOL e he)).2 a hin
    exact ⟨⟨e, hOL e he, hin⟩, hf.2.1, hf.2.2⟩
  refine meth_B hH hErr hW.mi hra (fun b => by rw [wS b, hspeq b]; omega) hk16
    (fun T w hilT hlT hpT => ?_)
  have hP := fun b => (hpT b).2.2
  have hAP := fun b => (hP b).1
  have abi := fun b => (hAP b).1.1
  have mfT := fun b => (hAP b).1.2.1
  have pkT := fun b => (hAP b).1.2.2.1
  have tS : ∀ b, (T b).sp = B := fun b => (abi b).2.2.1.trans (wS b)
  have tP : ∀ b, (T b).pc = 0x10051e0#64 := fun b => (abi b).2.1.trans (hW.mi.x30 b)
  have tD : ∀ b, (T b).dit = true := fun b => (hpT b).2.1.trans (hW.mi.dit b)
  have hgT : ∀ b, Code (T b).mem ∧ (T b).status = .Running ∧ (T b).dit = true := fun b =>
    ⟨code_of_loaded_q806x (hilT b), (abi b).1, tD b⟩
  have hr : ∀ b, ((T b).regs.read 0#5).setWidth 32 = 0#32 := by
    intro b
    have h : retInt (T b) = boolInt (decide (p.k1 ≤ 16)) := (hP b).2.1
    rw [decide_eq_false (by omega)] at h
    unfold retInt at h
    rw [show (T b).regs.read 0#5 = (T b).regs.read 0 from rfl, h]; rfl
  -- outside the method's footprint
  have nfp : ∀ b a, (InLive p.L a ∨ env.others a ∨ InImage a ∨
        InRange (u - 8#64) (ctxSize + 8) a) → ¬ HeapStatic a →
      ¬ stackBelow p.stackLo B a → ¬ InErrno a → ¬ ErrStatic a → ¬ InLive p.O a →
      ¬ CtxObj u a →
      ¬ HeapCallFp env (newP p (pair s₁ s₂ false).sp u 4).L p.stackLo (W b)
        (fun a => ErrStatic a ∨ InLive (newP p (pair s₁ s₂ false).sp u 4).O a ∨
          CtxObj (newP p (pair s₁ s₂ false).sp u 4).q a ∨
          ∃ x ∈ (methShape (newP p (pair s₁ s₂ false).sp u 4)).outs ++
            (methShape (newP p (pair s₁ s₂ false).sp u 4)).cells.map cellBuf, InBuf x a) a := by
    intro b a h1 h2 h3 h4 h5 h6 h7
    rintro (⟨hl, ho, hi⟩ | h | h | h | h | h | h | ⟨x, hx, -⟩)
    · rcases h1 with h | h | h | h
      · exact hl (hLL a h)
      · exact ho h
      · exact hi h
      · exact hl (hbL a h)
    · exact h2 h
    · rw [wS b] at h; exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · simp [methShape] at hx
  -- the frame bytes survive the method
  have tRd : ∀ b x, B.toNat ≤ x.toNat → x.toNat + 8 ≤ (pair s₁ s₂ false).sp.toNat →
      (T b).mem.read64 x = (W b).mem.read64 x := by
    intro b x h1 h2
    refine read64_congr (P := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∧
      B.toNat ≤ a.toNat) (fun a ha => ?_) x ?_
    · have ho := hstk false a ha.1
      have hni := env.others_offImage a ho
      exact (mfT b a (nfp b a (Or.inr (Or.inl ho)) (fun h => hni (heapStatic_image h))
        (fun h => by unfold stackBelow at h; omega) (fun h => hni (errno_image h))
        (fun h => hni (errStatic_image h)) (fun h => (hOO a h).2.1 ho)
        (fun h => (hW.blk b a (hobjB a h)).2.2.1 ho))).2.2
    · intro i hi
      have e := toNat_add_of_q806x x i (by omega)
      refine ⟨?_, by rw [e]; omega⟩
      unfold stackBelow; rw [e]; unfold ctxStackNeed at hsp0; omega
  -- cbz w0 (taken)
  refine stepA_q806x 0x10051e0#64 0x41e0 (.cbz .W32 false (.gpr 0#5) 0x44#64)
    (fun _ t => { t with pc := t.pc + 0x44#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT tP (fun b => hra b _ (by decide))
    (fun b => by rw [exec_cbz32 _ _ _ rfl, if_pos (hr b)]) ?_
  refine reach_named fun F hF' => ?_
  have fM : ∀ b, (F b).mem = (T b).mem := fun b => by subst hF'; rfl
  have fR : ∀ b (i : BitVec 5), (F b).regs.read i = (T b).regs.read i := fun b i => by
    subst hF'; rfl
  have fF : ∀ b, (F b).status = (T b).status ∧ (F b).dit = (T b).dit ∧ (F b).os = (T b).os ∧
      (F b).tpidrEl0 = (T b).tpidrEl0 ∧ (F b).vregs = (T b).vregs ∧ (F b).sp = (T b).sp := fun b => by
    subst hF'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have tAt : ∀ b (o : BitVec 64), o.toNat + 8 ≤ 64 →
      (F b).mem.read64 (B + o) = (W b).mem.read64 (B + o) := by
    intro b o ho
    rw [fM b]
    have e := toNat_add_of_q806x B o.toNat (by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    exact tRd b _ (by rw [e]; omega) (by rw [e]; omega)
  have hfr := hW.f0; have hf8 := hW.f8; have hf16 := hW.f16; have hf32 := hW.f32
  have hf40 := hW.f40; have hf48 := hW.f48; have hf56 := hW.f56
  rw [← hB] at hfr hf8 hf16 hf32 hf40 hf48 hf56
  -- the block's bytes outside the object
  have hpre8 : ∀ b a, InRange (u - 8#64) (ctxSize + 8) a → ¬ CtxObj u a →
      (F b).mem.read8 a = (W b).mem.read8 a := by
    intro b a ha hn
    have hb := hW.blk b a ha
    rw [fM b]
    exact (mfT b a (nfp b a (Or.inr (Or.inr (Or.inr ha)))
      (fun h => hb.2.2.2 (heapStatic_image h))
      (fun h => hb.2.2.1 (hstk false a (hsbB false a h)))
      (fun h => hb.2.2.2 (errno_image h)) (fun h => hb.2.2.2 (errStatic_image h))
      (fun h => hb.2.1 (hOO a h).1) hn)).2.2
  refine new_free hH hErr hOs hpre hlow (N := w.1) (Q' := w.2)
    ⟨fun b => by subst hF'; show (T b).pc + 0x44#64 = _; rw [tP b]; rfl,
    fun b => (fF b).1.trans (abi b).1, fun b => (fF b).2.1.trans (tD b),
    fun b => imageLoaded_of_mem (hilT b) (fM b), fun b => by rw [(fF b).2.2.2.2.2, tS b, hB],
    fun b => by rw [fR b]; exact ((abi b).2.2.2.1 23#5 (by decide) (by decide)).trans (hW.x23 b),
    fun b i h1 h2 => ?_, fun b i h1 h2 => ?_,
    fun b => by
      rw [← hB]
      have := tAt b 0#64 (by decide)
      simp only [BitVec.add_zero] at this
      exact this.trans (hfr b),
    fun b => by rw [← hB]; exact (tAt b 8#64 (by decide)).trans (hf8 b),
    fun b => by rw [← hB]; exact (tAt b 0x10#64 (by decide)).trans (hf16 b),
    fun b => by rw [← hB]; exact (tAt b 0x20#64 (by decide)).trans (hf32 b),
    fun b => by rw [← hB]; exact (tAt b 0x28#64 (by decide)).trans (hf40 b),
    fun b => by rw [← hB]; exact (tAt b 0x30#64 (by decide)).trans (hf48 b),
    fun b => by rw [← hB]; exact (tAt b 0x38#64 (by decide)).trans (hf56 b),
    hub, fun b a ha => ?_, fun b => ?_, fun b e he => ?_, (hAP false).2.1, fun b => ?_,
    fun b => hErr.frame _ _ _ _ _ ((hAP b).2.2.2.2)
      ⟨fun a _ => by rw [fM b]; exact ⟨rfl, rfl, rfl⟩, (fF b).2.2.2.1⟩, fun b a ha => ?_, fun b a ha => ?_, fun b => ?_, fun b => ?_, ?_,
    decide_eq_false (fun h => absurd h.2 (by omega))⟩
  · rw [fR b, (abi b).2.2.2.1 i (by omega) (by omega)]
    exact hW.keep b i h1 h2
  · rw [(fF b).2.2.2.2.1, (abi b).2.2.2.2 i h1 h2]; exact hW.vlo b i h1 h2
  · -- the block
    obtain ⟨r1, r2, r3, r4⟩ := hW.blk b a ha
    have hk2 := pkT b a (Or.inr ⟨hbL a ha, id⟩)
    refine ⟨?_, r2, r3, r4⟩
    rw [fM b]
    exact isRw_of_kept hk2.1 hk2.2 r1
  · -- the header
    rw [readLe_congr 8 _ (fun i hi => hpre8 b _ ?_ ?_)]
    · exact hW.hdr b
    · unfold InRange; rw [toNat_add_of_q806x _ _ (by unfold ctxSize at hub; omega)]; omega
    · rintro ⟨-, h1, -⟩
      rw [toNat_add_of_q806x _ _ (by unfold ctxSize at hub; omega)] at h1; omega
  · -- the queue's blocks
    rw [fM b]
    exact (hAP b).2.2.1 e (List.mem_append_left _ he)
  · -- the allocator
    have := (hAP b).2.2.2.1
    rw [List.append_nil] at this
    refine hH.frame _ _ _ _ _ _ _ _ this ⟨fun a => by rw [fM b]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [fM b], by rw [(fF b).2.2.1], by rw [(fF b).2.2.1],
      by show (F b).os.physMemAvail = (T b).os.physMemAvail; rw [(fF b).2.2.1], (fF b).2.2.2.1⟩
  · -- memory frame
    have hnb : ¬ InRange (u - 8#64) (ctxSize + 8) a := fun h =>
      ha (Or.inl ⟨(hW.blk b a h).2.1, (hW.blk b a h).2.2.1, (hW.blk b a h).2.2.2⟩)
    have h1 := hW.mf b a (fun h => ha (by
      rcases h with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact h.elim))
    have h3 := mfT b a (by
      rintro (⟨hl, ho, hi⟩ | h | h | h | h | h | h | ⟨x, hx, -⟩)
      · exact ha (Or.inl ⟨fun h => hl (hLL a h), ho, hi⟩)
      · exact ha (Or.inr (Or.inl h))
      · rw [wS b] at h; exact ha (Or.inr (Or.inr (Or.inl (hsbB b a h))))
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact hnb (hobjB a h)
      · simp [methShape] at hx)
    rw [fM b, h3.1, h3.2.1, h3.2.2, h1.1, h1.2.1, h1.2.2]
    exact ⟨rfl, rfl, rfl⟩
  · -- permissions
    have hk := hW.pk b a ha
    have hk2 := pkT b a (by
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hLL a h, id⟩)
    rw [fM b, hk2.1, hk2.2, hk.1, hk.2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, -, hbs, hfs, htr, hsa, hss, hsm, hspd⟩ := (hAP b).1
    exact osK_trans (hW.os b) (osK_trans ⟨hbs, hfs, htr, hsa, hss, hsm, hspd⟩
      (osK_of_eq (fF b).2.2.1))
  · exact envKept_trans (hW.ek b) (envKept_trans (hpT b).1
      ⟨(fF b).2.2.2.1, fun a _ => by rw [fM b]; exact ⟨rfl, rfl⟩, fun a _ => by rw [fM b]⟩)
  · -- the secrets
    obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
      hlT
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
      by rw [(fF false).2.2.2.2.2, (fF true).2.2.2.2.2]; exact tsp,
      by subst hF'; show (T false).pc + 0x44#64 = (T true).pc + 0x44#64; rw [tP, tP],
      by rw [(fF false).2.2.2.1, (fF true).2.2.2.1]; exact ttp,
      by subst hF'; exact tfpsr, by rw [(fF false).2.1, (fF true).2.1]; exact tdit,
      by subst hF'; exact texcl, by rw [(fF false).1, (fF true).1]; exact tst,
      by rw [(fF false).2.2.1, (fF true).2.2.1]; exact tos⟩
    · show (F false).regs.read i = (F true).regs.read i
      rw [fR false i, fR true i]
      refine treg i ?_
      rintro ((⟨h1, h2⟩ | h) | ⟨h1, h2⟩)
      · exact hi (Or.inl ⟨by omega, h2⟩)
      · exact hi (Or.inr h)
      · exact hi (Or.inl ⟨by
          rcases Nat.eq_zero_or_pos i.toNat with e | e
          · exact absurd (by bv_omega) h2
          · omega, by omega⟩)
    · show ((F false).vregs.read i).extractLsb' 0 64 = ((F true).vregs.read i).extractLsb' 0 64
      rw [(fF false).2.2.2.2.1, (fF true).2.2.2.2.1]
      exact tvlo i (fun h => hi (h.elim id Or.inr))
    · show (F false).mem.perm a = (F true).mem.perm a
      rw [fM, fM]; exact tperm a
    · show (F false).mem.vmMeta a = (F true).mem.vmMeta a
      rw [fM, fM]; exact tvm a
    · show (F false).mem.read8 a = (F true).mem.read8 a
      rw [fM, fM]
      refine tmem a ?_
      rintro ((h | h) | ⟨x, hx, -⟩ | h | h | h)
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inl h))
      · simp [methShape] at hx
      · change stackBelow p.stackLo (W false).sp a at h
        rw [wS false] at h
        exact ha (Or.inr (Or.inl (hsbB false a h)))
      · exact ha (Or.inr (Or.inr h))
      · exact h

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.New
/-!
# q798: `CtxOk.new` (`EVP_AEAD_CTX_new`)

```
1005174 stp x29, x30, [sp, #-64]!; stp x22, x21, [sp, #32]; mov x22, x0; mov w0, #576
1005184 str x23, [sp, #16]; mov x29, sp; mov x21, x1; stp x20, x19, [sp, #48]
1005194 mov x19, x3; mov x20, x2
100519c bl OPENSSL_malloc      ; never null (`OsslOk.malloc`: a fresh block)
10051a0 cbz x0, 1005234        ; not taken
10051a4 mov w1, wzr; mov w2, #576; mov x23, x0
10051b0 bl memset
10051b4 ldr x8, [x22, #8]      ; aead->init, non-null
10051b8 cbz x8, 10051ec        ; not taken
10051bc ldrb w9, [x22]         ; 32
10051c0 cmp x20, x9
10051c4 b.ne 1005208           ; key_len ≠ 32: ERR_put_error(30, 0, 120, ..., 87)
10051c8 mov x0, x23; mov x1, x21; mov x2, x20; mov x3, x19
10051d8 str x22, [x23]         ; ctx->aead
10051dc blr x8                 ; the method's init (tag_len > 16: its ERR_put_error, 0)
10051e0 cbz w0, 1005224
10051e4 mov x0, x23; b 1005234
1005208 ...; bl ERR_put_error
1005224 mov x0, x23; str xzr, [x23]; bl OPENSSL_free; mov x0, xzr
1005234 ldp x20, x19, [sp, #48]; ldr x23, [sp, #16]; ldp x22, x21, [sp, #32]
1005240 ldp x29, x30, [sp], #64; ret
```
The pieces: `new_pro`, `new_pro2` (malloc), `new_mset` (memset), `new_br`; then `new_pathA`
(`key_len ≠ 32`), or `new_toMeth` and `new_ok` / `new_bad` (`tag_len ≤ 16` or not).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-- `nruns_of_reach` with secrets depending on the first run's final state. -/
theorem nruns_of_reach_dep {k : State → State} {W : Type} {s₁ s₂ : State} {SO : State → Secrets}
    {Post : W → State → State → Prop}
    (h : Q789.Reach k (pair s₁ s₂) (pair s₁ s₂) (fun S' => (∀ b, ImageLoaded (S' b)) ∧
      ∃ w : W, LowEq (SO (S' false)) (S' false) (S' true) ∧
        ∀ b, EnvKept (pair s₁ s₂ b) (S' b) ∧ (S' b).dit = (pair s₁ s₂ b).dit ∧
          Post w (pair s₁ s₂ b) (S' b))) :
    ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (Q789.NStop s₁) s₁ s₁' tr₁ ∧
      RunTo (kernelProgram k) (Q789.NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
      ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
      ∃ w, LowEq (SO s₁') s₁' s₂' ∧
        (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post w s₁ s₁') ∧
        (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post w s₂ s₂') := by
  obtain ⟨tr, S', hr, hc, he, hil, w, hlow, hp⟩ := h (fun _ => Nat.le_refl _)
  exact ⟨S' false, S' true, tr false, tr true, hr false, hr true, hc false, hc true, he,
    hil false, hil true, w, hlow, hp false, hp true⟩

theorem ctx_new_q806x_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (hOs : OsslOk (kernelProgram k) HInv) :
    ∀ env, CtCallOut (kernelProgram k) ctxNewAddr
    (fun p s => ApiPre HInv EInv env p (newShape p) s ∧ p.q = 0#64 ∧ p.k1 < 2 ^ 64)
    (fun p => p.sec)
    (fun p _ s₀ s => apiSecOut p (newShape p)
      (fun a => s.regs.read 0 ≠ 0#64 ∧ CtxObj (s.regs.read 0) a) s₀)
    (fun p w s₀ s =>
      let q := s.regs.read 0
      let ok := decide (p.key.2 = 32 ∧ p.k1 ≤ 16)
      (q ≠ 0#64 ↔ ok = true) ∧
      ApiPost HInv EInv env p (newShape p) (if q = 0#64 then [] else [(q - 8#64, ctxSize + 8)])
        w s₀ s ∧
      (q ≠ 0#64 → readLe s.mem (q - 8#64) 8 = ctxSize ∧
        Q791.Ctx.CInv env q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s))
:= by
  intro env
  refine Q789.ctCallOut_of_nruns k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ := pair_facts (Pre := NewPre HInv EInv env p)
    h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine nruns_of_reach_dep (SO := fun s => apiSecOut p (newShape p)
    (fun a => s.regs.read 0 ≠ 0#64 ∧ CtxObj (s.regs.read 0) a) s₁)
    (Post := fun w s₀ s => NewPost HInv EInv env p w s₀ s) ?_
  refine new_pro_q806x hpc hrun hil hpre hlow (fun S hS => ?_)
  refine new_pro2 hH hErr hOs hil hpre hlow hS (fun U u hU => ?_)
  refine new_mset hH hErr hM hpre hlow hU (fun M hMid => ?_)
  refine new_br hpre hMid (fun hk V hV => new_pathA hH hErr hOs hpre hlow hMid hk hV)
    (fun hk V hV => ?_)
  refine new_toMeth hH hErr hpre hlow hMid hk hV (fun W hW => ?_)
  by_cases hk16 : p.k1 ≤ 16
  · exact new_ok hH hErr hpre hlow hW hk16
  · exact new_bad hH hErr hOs hpre hlow hW (by omega)

end Q798.Init
end

theorem solution : type_of% @Q798.Init.ctx_new_q806x_oai := @Q798.Init.ctx_new_q806x_oai
