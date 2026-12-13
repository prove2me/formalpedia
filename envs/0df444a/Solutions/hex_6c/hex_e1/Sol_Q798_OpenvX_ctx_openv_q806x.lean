-- Prove2me | solution 1 for Q798.OpenvX.ctx_openv_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:08.097352+00:00
-- url     : https://prove2.me/submissions/dcb5d5c5-2eac-4ea0-ab9f-c6bc8baca09b

import Mathlib.Data.List.Basic
import Mathlib.Order.Basic
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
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
import Theorems.hex_53.hex_f3.Thm_Q789_stepStp_q806x
import Theorems.hex_e7.hex_08.Thm_Q789_stepStr_q806x
import Theorems.hex_51.hex_36.Thm_Q791_Ctx_exec_movr0_q806x
import Theorems.hex_07.hex_10.Thm_Q798_OpenvX_from_setup_q806x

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

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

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

/-! ## The environment (`EnvOk`) along a frame -/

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

theorem tagLen_pos {env : HeapEnv} {q : BitVec 64} {c : Ctx} {s : State}
    (h : CInv env q c s) (hz : c.zeroed = false) : 1 ≤ c.tagLen :=
  (h.2.2.2 hz).2.2.2.2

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

theorem exec_cbz_z' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem spAligned_of' {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of_q806x _ h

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

theorem lowEq_mono {S T : Secrets} (h : Secrets.Sub S T) {s₁ s₂ : State} (hl : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hvl, hvh, hf, hm⟩ := h
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, rest⟩ := hl
  exact ⟨fun i hi => lreg i (fun h' => hi (hr i h')), fun i hi => lvlo i (fun h' => hi (hvl i h')),
    fun i hi => lvhi i (fun h' => hi (hvh i h')), fun hi => lfl (fun h' => hi (hf h')), lperm, lvm,
    fun a ha => lmem a (fun h' => ha (hm a h')), rest⟩

end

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

/-! ## After inner calls -/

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

theorem scr_ne {i : BitVec 5} (hi : i.toNat < 8 ∨ 19 ≤ i.toNat) {d : BitVec 5}
    (h1 : 8 ≤ d.toNat) (h2 : d.toNat < 19) : i ≠ d := by
  rintro rfl; omega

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

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.OpenvdBase
/-!
# q798 `EVP_AEAD_CTX_openv_detached` (M16 `CtxOk.openvDetached`): plan, entry facts, invariants

## Plan

`EVP_AEAD_CTX_openv_detached` (0x10058dc-0x1005a83), frame `B = sp - 64` (`[B+16]` x29,
`[B+24]` x30, `[B+32]` x21, `[B+48]` x20, `[B+56]` x19; `x29 = B+16`; the stack argument
`num_aadvec` at `B+64`; `[B, B+16)` the method's stack arguments), callee-saved copies
`x19 = num_iovec`, `x20 = iovec`, `x21 = 24 num_iovec`. The structure mirrors `Q798.Sealv`:
1. prologue (`OpenvdPro`), then loop 1 (0x1005910, iovec length sum; overflow to 0x1005970,
   `TOO_LARGE`), loop 2 (0x1005938, AD length sum; overflow to 0x1005970), the tag length check
   (`in_tag_len ≥ 321` to 0x1005954, `BAD_DECRYPT`), the in-place loop (0x10059f0; under `ApiPre`
   the error 0x1005a18 is never taken); all error exits have `p.ok = false` (`openvdOk`).
2. the method call 0x1005a34-0x1005a4c through `GlueOpenOk` (`aead->openv_detached` at +0x30 of
   the static `EVP_AEAD`, `.rodata`, never null) with `callP p B`; its verdict is `p.ok`
   (`glueOpenOk` from `openvdOk` and `ctxOfBytes_of_cinv`); `cset w0, ne`; on failure the cleanup.
3. errors: 0x1005988 `ERR_put_error`, then the cleanup 0x100598c: `memset` of each nonempty output
   (`MemOk.memset`), `w0 = 0`, the epilogue 0x10059c0.

This file: addresses, the secret bounds, `Hyp`, `G` (before any call), `Hc` (after one),
`FinQ`, and the verdict facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid acc_final objKept_trans readLe_read64
  read64_of_readLe)

/-! ## Addresses -/

/-! ## Secret bounds -/

/-! ## Entry facts -/

/-! ## The verdict -/

theorem bufBytes_length (m : Memory) (x : Buf) : (bufBytes m x).length = x.2 := by
  simp [bufBytes, readBytes]

theorem ios_lengths (m : Memory) (l : List Iovec) :
    (l.map fun v => bufBytes m v.inBuf).map List.length = l.map fun v => v.2.2 := by
  simp [List.map_map, Function.comp_def, bufBytes_length, Iovec.inBuf]

theorem ads_lengths (m : Memory) (l : List Buf) :
    (l.map (bufBytes m)).map List.length = l.map Prod.snd := by
  simp [List.map_map, Function.comp_def, bufBytes_length]

/-! ## The invariant before any call -/

/-! ## The invariant after an inner call -/

end Q798.Openvd
end

section
-- module Solutions.Q806X.Q798.OpenvdSum1
/-!
# q798 `EVP_AEAD_CTX_openv_detached`: the iovec length sum (0x1005900-0x1005920)

```
1005900 cbz x2, 1005924           ; num_iovec == 0
1005904 add x8, x20, #0x10        ; &iovec[0].len
1005908 mov x9, #-1               ; SIZE_MAX
100590c mov x10, x21              ; 24 num_iovec
1005910 ldr x11, [x8], #0x18
1005914 subs x9, x9, x11
1005918 b.lo 1005970              ; the lengths overflow: TOO_LARGE
100591c subs x10, x10, #0x18
1005920 b.ne 1005910
```
`s1_entry`: from `G` states at 0x1005900 either to 0x1005970 or to 0x1005924 with
`sizesValid` of the iovec lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx
open Q798.Sealv (readLe_read64 read64_of_readLe exec_bcond_t' exec_bcond_f' cond_ccB scr_ne
  exec_subsr' exec_movn' sum_take_succ' los ones_toNat toNat_ofNat_lt sub_toNat)

theorem sv_false {l : List Nat} {d : Nat} (hc : sizeMax < (l.take (d + 1)).sum) :
    sizesValid l = false := by
  have e := congrArg List.sum (List.take_append_drop (d + 1) l)
  rw [List.sum_append] at e
  unfold sizesValid
  exact decide_eq_false (by omega)

end Q798.Openvd
end

section
-- module Solutions.Q806X.Q798.OpenvXBase
/-!
# q798 `EVP_AEAD_CTX_openv` (M16 `CtxOk.openv`): plan, addresses, entry facts

## Plan

`EVP_AEAD_CTX_openv` (0x1005a84-0x1005d53): `stp x29, x30, [sp, #-0x60]!`, x19-x28 saved above,
then `sub sp, sp, #0x210`; with `B` the `sp` after the prologue (`B = entry sp - 0x270`), the
frame record is at `F = B + 0x210` (`[F]` x29, `[F+8]` x30, `[F+0x10..0x58]` x28..x19), `x29 = F`.
Locals: `[B, B+16)` the method's stack arguments, `[B+0x18, B+0x29)` the optional result of
`GetAndRemoveSuffix`, `[B+0x30, B+0x40)` the tag buffer, `[B+0x70, B+0x201)` the
`MaybeInplaceArray<iovec, 16>` (heap pointer, size, 16 inline iovecs at `B+0x80`, inline count
byte at `B+0x200`).

1. loops: the iovec length sum (0x1005ac8), the AD sum (0x1005aec), overflow to 0x1005b60
   (`TOO_LARGE`, `p.ok = false`); the alias loop 0x1005b1c (error never taken under `ApiPre`);
2. `aead->openv` (+0x20 of the static `EVP_AEAD`) is NULL for both AEADs; `ctx->tag_len`, which is
   `p.tagLen`: `0` goes to `CTRL_NOT_IMPLEMENTED` (this is where the field needs
   `1 ≤ c.tagLen`, which `CInv` does not record), `≥ 65` aborts (never: `tagLen ≤ 16`);
3. `CopyFrom` copies the iovecs into the stack array (`n ≤ 16`) or an `OPENSSL_malloc`ed array
   (`n > 16`); `GetAndRemoveSuffix` cuts the tag (in place or assembled by `memmove` into the tag
   buffer), the shortened lengths are `clampLens` (`OpenvXModel`); short input goes to
   `BAD_DECRYPT`;
4. the method `aead->openv_detached` (`GlueOpenOk`), the output total into `*out_total_bytes`,
   `OPENSSL_free` of the array, on failure the `memset` cleanup and `*out_total_bytes = 0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-! ## Addresses -/

theorem returnSites_openv : returnSites ctxOpenvAddr = [0x10033d4#64, 0x1005858#64] := by
  decide +kernel

/-! ## Entry facts -/

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.spn (H : Hyp HInv EInv env p s B) (b : Bool) :
    (s b).sp.toNat = B.toNat + 0x270 := by
  rw [H.sp b]; exact toNat_add_of_q806x _ 0x270 (by have := H.h48; omega)

theorem Hyp.hra (H : Hyp HInv EInv env p s B) (b : Bool) (x : BitVec 64)
    (h1 : 0x1005a84 ≤ x.toNat) (h2 : x.toNat < 0x1006200) : x ≠ (s b).regs.read 30 := by
  intro e
  have hm := H.ra b
  rw [returnSites_openv, ← e] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp at h1 h2

theorem Hyp.x30 (H : Hyp HInv EInv env p s B) : ¬ p.sec.regs 30 :=
  (apiPre_parts (H.A false)).2.2.2

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXAcc
/-!
# q798 `EVP_AEAD_CTX_openv`: `ApiPost` accumulated across inner calls, with an extra live block

`AccX … w Lx s₀ s`: `Sealv.Acc` with the extra blocks `Lx` (none, or the `OPENSSL_malloc`ed
iovec array) live and their credits spent. Composition: `accX_init`, `accX_quiet` (own steps and
leaf calls, which may also write the blocks `Lx`), `accX_put` (one `ERR_put_error` with
`L ++ Lx`), `accX_meth` (the method, on `L ++ Lx`), `accX_heap` (an allocator call that keeps the
representation's indices: `OPENSSL_free(NULL)`), `accX_malloc`, `accX_free`, `accX_acc` (back to
`Sealv.Acc` when `Lx = []`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid objKept_trans)

theorem gwx_of_gw {p : ApiArgs} {sh : Shape} {s₀ : State} {Lx : Live} {s s' : State}
    (h : Quiet (GW p sh s₀) s s') : Quiet (GWX p sh s₀ Lx) s s' := by
  obtain ⟨m, pk, o, t⟩ := h
  exact ⟨fun a ha => m a (fun h => ha (Or.inl h)), pk, o, t⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State} {w : Live × List (BitVec 32)} {Lx : Live}

theorem accX_acc {s : State} (h : AccX HInv EInv env p sh w [] s₀ s) :
    Acc HInv EInv env p sh w s₀ s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, fun e he => h3 e (by simpa using he), ?_, h5, h6, h7⟩
  simpa [xPhys, xCount, xBytes] using h4

theorem accX_init (hpre : ApiPre HInv EInv env p sh s₀) :
    AccX HInv EInv env p sh ([], p.Q) [] s₀ s₀ := by
  refine ⟨⟨fun a _ => ⟨rfl, rfl, rfl⟩, fun a _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun _ => rfl, fun e he => by simp at he, ?_, ?_, fun a _ => rfl,
    ⟨rfl, fun a _ => ⟨rfl, rfl⟩, fun a _ => rfl⟩⟩
  · simpa [xPhys, xCount, xBytes, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using hpre.1
  · simpa using hpre.2.1

/-- Facts of the extra and first-use blocks. -/
theorem accX_blk (hH : HeapOk prog HInv) {s : State} (h : AccX HInv EInv env p sh w Lx s₀ s)
    {a : BitVec 64} (ha : InLive (Lx ++ w.1) a) :
    ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a := by
  obtain ⟨e, he, hin⟩ := ha
  obtain ⟨_, _, _, _, hall⟩ := h.2.2.1 e he
  exact ⟨(hall a hin).2.1, (hall a hin).2.2.1, (hall a hin).2.2.2⟩

/-- `Lx` and the first-use blocks are disjoint. -/
theorem accX_disj (hH : HeapOk prog HInv) {s : State} (h : AccX HInv EInv env p sh w Lx s₀ s)
    {a : BitVec 64} (h1 : InLive Lx a) (h2 : InLive w.1 a) : False := by
  have hl := (hH.live _ _ _ _ _ _ _ h.2.2.2.1).1
  rw [List.append_assoc, List.pairwise_append] at hl
  obtain ⟨-, hl2, -⟩ := hl
  rw [List.pairwise_append] at hl2
  obtain ⟨e, he, hin⟩ := h1
  obtain ⟨f, hf, hinf⟩ := h2
  exact hl2.2.2 e he f hf a hin hinf

/-- Own steps and leaf calls, writing `GW` and the extra blocks. -/
theorem accX_quiet (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) {s₁ s₂ : State}
    (h : AccX HInv EInv env p sh w Lx s₀ s₁) (hq : Quiet (GWX p sh s₀ Lx) s₁ s₂) :
    AccX HInv EInv env p sh w Lx s₀ s₂ := by
  have hblk := fun a ha => accX_blk hH h (a := a) ha
  have hdisj := fun a h1 h2 => accX_disj hH h (a := a) h1 h2
  obtain ⟨⟨hmf, hpk, o1, o2, o3, o4, o5, o6, o7⟩, hON, hfresh, hHI, hEI, hok, hek⟩ := h
  obtain ⟨qmf, qpk, qos, qtp⟩ := hq
  have hOL : ∀ a, InLive p.O a → InLive p.L a := by
    rintro a ⟨e, he, hin⟩; exact ⟨e, hpre.2.2.1 e he, hin⟩
  have hLx : ∀ a, InLive Lx a → InLive (Lx ++ w.1) a := fun a h =>
    inLive_append.2 (Or.inl h)
  have hW1 : ∀ a, InLive w.1 a → InLive (Lx ++ w.1) a := fun a h =>
    inLive_append.2 (Or.inr h)
  have hng : ∀ a, ¬ HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a → ¬ GWX p sh s₀ Lx a := by
    rintro a ha (hg | hl)
    · exact ha (heapCallFp_of_gw hg)
    · exact ha (Or.inl (hblk a (hLx a hl)))
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, by rw [qos]; exact o1, by rw [qos]; exact o2,
    by rw [qos]; exact o3, by rw [qos]; exact o4, by rw [qos]; exact o5, by rw [qos]; exact o6,
    by rw [qos]; exact o7⟩, hON, fun e he => ?_, ?_, ?_, fun a ha => ?_, ?_⟩
  · have hg := hng a ha
    exact ⟨by rw [(qmf a hg).1, (hmf a ha).1], by rw [(qmf a hg).2.1, (hmf a ha).2.1],
      by rw [(qmf a hg).2.2, (hmf a ha).2.2]⟩
  · exact ⟨by rw [(qpk a trivial).1, (hpk a ha).1], by rw [(qpk a trivial).2, (hpk a ha).2]⟩
  · obtain ⟨h0, hn, hal, hb, hall⟩ := hfresh e he
    refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
    obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
    exact ⟨isRw_of_kept (qpk a trivial).1 (qpk a trivial).2 hrw, hnl, hno, hni⟩
  · refine hH.frame _ _ _ _ _ _ _ _ hHI ⟨fun a => qpk a trivial, fun a hL ho _ => ?_,
      by rw [qos], by rw [qos], by show s₂.os.physMemAvail = s₁.os.physMemAvail; rw [qos], qtp⟩
    refine (qmf a ?_).2.2
    rintro (hg | hl)
    · rcases (gw_facts hH hpre hg).1 with h | h
      · exact ho h
      · exact hL (inLive_append.2 (Or.inl (inLive_append.2 (Or.inl h))))
    · exact hL (inLive_append.2 (Or.inl (inLive_append.2 (Or.inr hl))))
  · refine hErr.frame _ _ _ _ _ hEI ⟨fun a ha => ?_, qtp⟩
    have hg : ¬ GWX p sh s₀ Lx a := by
      rintro (hg | hl)
      · obtain ⟨hoL, hnO, hni⟩ := gw_facts hH hpre hg
        rcases ha with hs | hl
        · exact hni (errStatic_image hs)
        · rcases inLive_append.1 hl with h | h
          · exact hnO h
          · obtain ⟨hnL, hno, -⟩ := hblk a (hW1 a h)
            exact hoL.elim hno hnL
      · obtain ⟨hnL, -, hni⟩ := hblk a (hLx a hl)
        rcases ha with hs | hl'
        · exact hni (errStatic_image hs)
        · rcases inLive_append.1 hl' with h | h
          · exact hnL (hOL a h)
          · exact hdisj a hl h
    exact ⟨(qpk a trivial).1, (qpk a trivial).2, (qmf a hg).2.2⟩
  · have hg : ¬ GWX p sh s₀ Lx a := by
      rintro (hg | hl)
      · exact not_gw_ctx hH hpre hobj ha hg
      · obtain ⟨_, e, he, _, hine⟩ := hobj
        exact (hblk a (hLx a hl)).1 ⟨e, he, hine a ha⟩
    rw [(qmf a hg).2.2]; exact hok a ha
  · refine envKept_trans hek ⟨qtp, fun a _ => qpk a trivial, fun a ha => (qmf a ?_).2.2⟩
    rintro (hg | hl)
    · exact (gw_facts hH hpre hg).2.2 (frozen_image ha)
    · exact (hblk a (hLx a hl)).2.2 (frozen_image ha)

/-- The footprint of a call on `L ++ K` (`K` blocks outside `L`, others and the image) lies in
`AccX`'s. -/
theorem fp_sub {L K : Live} {lo : BitVec 64} {s₁ : State} {ex : BitVec 64 → Prop}
    (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hex : ∀ a, ex a → HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a)
    (hL : L = p.L) (hlo : lo = p.stackLo) {a : BitVec 64}
    (h : HeapCallFp env (L ++ K) lo s₁ ex a) :
    HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a := by
  subst hL hlo
  rcases h with ⟨h1, h2, h3⟩ | h | h | h | h
  · exact Or.inl ⟨fun h => h1 (inLive_append.2 (Or.inl h)), h2, h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact hex a h

/-- Composing a `HeapCallPost`-like segment into `HeapMid`. -/
theorem heapMid_step {s₁ s₂ : State} {K : Live} {ex fr : BitVec 64 → Prop}
    (h : HeapMid env p.L p.stackLo (accFp p sh) (fun _ => False) s₀ s₁)
    (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hex : ∀ a, ex a → HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a)
    (hfr : ∀ a, InLive p.L a → ¬ fr a)
    (hmfP : MemFrame (HeapCallFp env (p.L ++ K) p.stackLo s₁ ex) s₁ s₂)
    (hpkP : PermKept (fun a => env.others a ∨ (InLive (p.L ++ K) a ∧ ¬ fr a)) s₁ s₂)
    (hos : s₂.os.brkStart = s₁.os.brkStart ∧ s₂.os.fs = s₁.os.fs ∧ s₂.os.trace = s₁.os.trace ∧
      s₂.os.sigActions = s₁.os.sigActions ∧ s₂.os.sigAltStack = s₁.os.sigAltStack ∧
      s₂.os.sigMask = s₁.os.sigMask ∧ s₂.os.sigPending = s₁.os.sigPending) :
    HeapMid env p.L p.stackLo (accFp p sh) (fun _ => False) s₀ s₂ := by
  obtain ⟨hmf, hpk, o1, o2, o3, o4, o5, o6, o7⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hos
  refine ⟨fun a ha => ?_, fun a ha => ?_, by rw [b1, o1], by rw [b2, o2], by rw [b3, o3],
    by rw [b4, o4], by rw [b5, o5], by rw [b6, o6], by rw [b7, o7]⟩
  · have h2 := hmfP a (fun h => ha (fp_sub hsp hex rfl rfl h))
    exact ⟨by rw [h2.1, (hmf a ha).1], by rw [h2.2.1, (hmf a ha).2.1],
      by rw [h2.2.2, (hmf a ha).2.2]⟩
  · have h2 := hpkP a (by
      rcases ha with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨inLive_append.2 (Or.inl h), hfr a h⟩)
    exact ⟨by rw [h2.1, (hpk a ha).1], by rw [h2.2, (hpk a ha).2]⟩

/-- `ObjKept` across a call whose footprint is `HeapCallFp env (p.L ++ K) …` with the extra
bytes `ex` off the object. -/
theorem objKept_call (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {s₁ s₂ : State} {K : Live} {ex : BitVec 64 → Prop}
    (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hex : ∀ a, CtxObj p.q a → ¬ ex a)
    (hmfP : MemFrame (HeapCallFp env (p.L ++ K) p.stackLo s₁ ex) s₁ s₂) :
    ObjKept p.q s₁ s₂ := by
  intro a ha
  have hng := not_gw_ctx hH hpre hobj ha
  obtain ⟨_, e, he, _, hine⟩ := hobj
  have hlive := hH.live _ _ _ _ _ _ _ hpre.1
  have hae := (hlive.2 e he).2 a (hine a ha)
  refine (hmfP a ?_).2.2
  rintro (⟨h, -⟩ | h | h | h | h)
  · exact h (inLive_append.2 (Or.inl ⟨e, he, hine a ha⟩))
  · exact hae.2.2 (heapStatic_image h)
  · exact hng (Or.inl ⟨h.1, by have := h.2; omega⟩)
  · exact hae.2.2 (errno_image h)
  · exact hex a ha h

/-- `FreshBlock` kept by a segment keeping the permissions of `L ++ K` blocks. -/
theorem fresh_kept {L K : Live} {s₁ s₂ : State} {fr : BitVec 64 → Prop} {e : BitVec 64 × Nat}
    (he : FreshBlock env.others p.L s₁.mem e.1 e.2)
    (hin : ∀ a, InRange e.1 e.2 a → InLive (L ++ K) a ∧ ¬ fr a)
    (hpkP : PermKept (fun a => env.others a ∨ (InLive (L ++ K) a ∧ ¬ fr a)) s₁ s₂) :
    FreshBlock env.others p.L s₂.mem e.1 e.2 := by
  obtain ⟨h0, hn, hal, hb, hall⟩ := he
  refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
  obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
  have hk := hpkP a (Or.inr (hin a ha))
  exact ⟨isRw_of_kept hk.1 hk.2 hrw, hnl, hno, hni⟩

theorem apiNFirst_mul (N : Live) (c : Nat) :
    (if N = [] then 0 else 1) * c = apiNFirst N * c + 0 := by
  unfold apiNFirst; split <;> simp

/-- One `ERR_put_error` with the extra blocks live, before any first use of the queue. -/
theorem accX_put (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ : State} {sec' : Secrets} {lib reason : Nat} {Q' : List (BitVec 32)} {N : Live}
    (h : AccX HInv EInv env p sh ([], p.Q) Lx s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hput : ErrCallPost HInv EInv env (putX p Lx sec' lib reason) Q' N s₁ s₂)
    (henv : EnvKept s₁ s₂) :
    AccX HInv EInv env p sh (N, Q') Lx s₀ s₂ := by
  obtain ⟨hmid, -, hfresh, -, -, hok, hek⟩ := h
  obtain ⟨hhp, hON, hfreshN, hHI2, hEI2⟩ := hput
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  have hex : ∀ a, (ErrStatic a ∨ InLive p.O a) →
      HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a := by
    rintro a (h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  refine ⟨heapMid_step (K := Lx) hmid hsp hex (fun _ _ h => h) hmfP hpkP
      ⟨hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩, hON, fun e he => ?_, ?_, hEI2, ?_,
    envKept_trans hek henv⟩
  · rcases List.mem_append.1 he with he | he
    · refine fresh_kept (L := p.L) (K := Lx) (hfresh e (by simp [he])) (fun a ha => ?_) hpkP
      exact ⟨inLive_append.2 (Or.inr ⟨e, he, ha⟩), id⟩
    · obtain ⟨h0, hn, hal, hb, hall⟩ := hfreshN e he
      refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
      obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
      exact ⟨hrw, fun h => hnl (inLive_append.2 (Or.inl h)), hno, hni⟩
  · show HInv env (p.L ++ Lx ++ N) p.R _ _ _ s₂
    have e1 := apiNFirst_mul N errFirstPhys
    have e2 := apiNFirst_mul N errFirstCount
    have e3 := apiNFirst_mul N errFirstBytes
    simp only [putX] at hHI2
    rw [e1, e2, e3] at hHI2
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, Nat.sub_sub] using hHI2
  · exact objKept_trans hok (objKept_call hH hpre hobj (K := Lx) hsp
      (fun a ha h => by
        rcases h with h | h
        · exact (hH.live _ _ _ _ _ _ _ hpre.1 |>.2 _ hobj.2.choose_spec.1).2 a
            (hobj.2.choose_spec.2.2 a ha) |>.2.2 (errStatic_image h)
        · obtain ⟨_, e, he, heO, hine⟩ := hobj
          obtain ⟨f, hf, hinf⟩ := h
          have hlive := hH.live _ _ _ _ _ _ _ hpre.1
          have hne : e ≠ f := fun h => heO (h ▸ hf)
          rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h | h
          · exact h a (hine a ha) hinf
          · exact h a hinf (hine a ha)) hmfP)

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXJ
/-!
# q798 `EVP_AEAD_CTX_openv`: the frame, the secret bound, the invariant `J`

`Slots`: the 12 saved registers at `F = B + 0x210`. `CS`: the running secret bound (as in
`Openvd`). `J … w Lx T`: states inside the body at `sp = B` with `AccX` from the entry (extra
blocks `Lx`, queue output `w`), the slots, `LowEq (CS …)`, the callee-saved `d8-d15` kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono)

theorem slots_congr {s : State} {B : BitVec 64} {m m' : Memory}
    (h : Slots s B m) (hb : B.toNat + 0x270 ≤ 2 ^ 64)
    (hm : ∀ a, InRange (B + 0x210#64) 0x60 a → m'.read8 a = m.read8 a) : Slots s B m' := by
  have r : ∀ o : Nat, 0x210 ≤ o → o + 8 ≤ 0x270 →
      m'.read64 (B + BitVec.ofNat 64 o) = m.read64 (B + BitVec.ofNat 64 o) := by
    intro o h1 ho
    refine read64_congr (P := InRange (B + 0x210#64) 0x60) hm _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InRange
    rw [toNat_add_of_q806x _ _ (by omega), toNat_add_of_q806x _ _ (by simp; omega)]
    simp; omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(r 0x210 (by omega) (by omega)).trans h0, (r 0x218 (by omega) (by omega)).trans h1,
    (r 0x220 (by omega) (by omega)).trans h2, (r 0x228 (by omega) (by omega)).trans h3,
    (r 0x230 (by omega) (by omega)).trans h4, (r 0x238 (by omega) (by omega)).trans h5,
    (r 0x240 (by omega) (by omega)).trans h6, (r 0x248 (by omega) (by omega)).trans h7,
    (r 0x250 (by omega) (by omega)).trans h8, (r 0x258 (by omega) (by omega)).trans h9,
    (r 0x260 (by omega) (by omega)).trans h10, (r 0x268 (by omega) (by omega)).trans h11⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.stkOk (H : Hyp HInv EInv env p s B) (b : Bool) :
    StackOk p.stackLo openvNeedL (s b) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h

theorem Hyp.stkO (H : Hyp HInv EInv env p s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + 0x270#64) a) : env.others a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := H.A b
  exact h a (by rw [H.sp b]; exact ha)

theorem Hyp.stkRw (H : Hyp HInv EInv env p s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + 0x270#64) a) : IsRw (s b).mem a ∧ ¬ InImage a :=
  (H.stkOk b).2.2 a (by rw [H.sp b]; exact ha)

/-- A byte of the frame. -/
theorem Hyp.frame (H : Hyp HInv EInv env p s B) {a : BitVec 64} (ha : InRange B 0x270 a) :
    stackBelow p.stackLo (B + 0x270#64) a := by
  have := H.lo; have := H.h48
  unfold InRange at ha; unfold stackBelow
  rw [toNat_add_of_q806x _ 0x270 (by omega)]; omega

theorem Hyp.frameB (H : Hyp HInv EInv env p s B) (o : Nat) (ho : o < 0x270) :
    InRange B 0x270 (B + BitVec.ofNat 64 o) := by
  have := H.h48
  unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega

theorem Hyp.inF (H : Hyp HInv EInv env p s B) (o n : Nat) (h : o + n ≤ 0x270) :
    InSet (InRange B 0x270) (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact H.frameB (o + i) (by omega)

/-- Off the image: the frame. -/
theorem Hyp.frameImg (H : Hyp HInv EInv env p s B) (a : BitVec 64) (ha : InRange B 0x270 a) :
    ¬ InImage a := (H.stkRw false a (H.frame ha)).2

/-- The frame stays read-write while `AccX` holds. -/
theorem J.rwF (H : Hyp HInv EInv env p s B) {w : Live × List (BitVec 32)} {Lx : Live}
    {T : Bool → State} (hT : J HInv EInv env p s B w Lx T) (b : Bool) (o n : Nat)
    (h : o + n ≤ 0x270) : RwN (T b).mem (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf := H.frame (H.frameB (o + i) (by omega))
  have hk := (hT.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
  exact isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1

/-- The argument registers. -/
theorem Hyp.args (H : Hyp HInv EInv env p s B) (b : Bool) :
    (s b).regs.read 0#5 = p.q ∧ (s b).regs.read 1#5 = p.iovAt ∧
    (s b).regs.read 2#5 = len64 p.iov.length ∧ (s b).regs.read 3#5 = p.cell ∧
    (s b).regs.read 4#5 = p.nonce.1 ∧ (s b).regs.read 5#5 = len64 p.nonce.2 ∧
    (s b).regs.read 6#5 = p.advAt ∧ (s b).regs.read 7#5 = len64 p.adv.length := by
  obtain ⟨_, ⟨ha, _⟩, _, _⟩ := apiPre_parts (H.A b)
  refine ⟨ha 0 (by simp [openvShapeL, openvShape]) (by omega) (by simp [openvShapeL, openvShape]),
    ha 1 (by simp [openvShapeL, openvShape]) (by omega) (by simp [openvShapeL, openvShape]),
    ha 2 (by simp [openvShapeL, openvShape]) (by omega) (by simp [openvShapeL, openvShape]),
    ha 3 (by simp [openvShapeL, openvShape]) (by omega) (by simp [openvShapeL, openvShape]),
    ha 4 (by simp [openvShapeL, openvShape]) (by omega) (by simp [openvShapeL, openvShape]),
    ha 5 (by simp [openvShapeL, openvShape]) (by omega) (by simp [openvShapeL, openvShape]),
    ha 6 (by simp [openvShapeL, openvShape]) (by omega) (by simp [openvShapeL, openvShape]),
    ha 7 (by simp [openvShapeL, openvShape]) (by omega) (by simp [openvShapeL, openvShape])⟩

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXEpi
/-!
# q798 `EVP_AEAD_CTX_openv`: the epilogue (0x1005bb4-0x1005bd4)

```
1005bb4 mov w0, w22
1005bb8 add sp, sp, #0x210
1005bbc ldp x20, x19, [sp, #0x50]
1005bc0 ldp x22, x21, [sp, #0x40]
1005bc4 ldp x24, x23, [sp, #0x30]
1005bc8 ldp x26, x25, [sp, #0x20]
1005bcc ldp x28, x27, [sp, #0x10]
1005bd0 ldp x29, x30, [sp], #0x60
1005bd4 ret
```
`epi`: from `J` states (no extra block) at 0x1005bb4 with the status in `w22`, the runs reach
`FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid acc_final objKept_trans chk_sp ea_sp lowEq_mono)

theorem exec_movw32 (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with
          regs := s.regs.write d (((s.regs.read m).truncate 32).zeroExtend 64),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm]

theorem add_off (B : BitVec 64) (a b : Nat) :
    B + BitVec.ofNat 64 a + BitVec.ofNat 64 b = B + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

set_option maxHeartbeats 8000000 in
/-- The epilogue. -/
theorem epi {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : J HInv EInv env p s B w [] T)
    (hpc : ∀ b, (T b).pc = 0x1005bb4#64)
    (h22 : ∀ b, ((T b).regs.read 22#5).setWidth 32 = boolInt p.ok) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hal := H.al
  have h48 := H.h48
  have rw8 := fun b o (h : o + 8 ≤ 0x270) => J.rwF H hT b o 8 h
  have hF : ∀ (o : Nat), (B + 0x210#64) + BitVec.ofNat 64 o = B + BitVec.ofNat 64 (0x210 + o) :=
    fun o => add_off B 0x210 o
  have alF : (B + 0x210#64).toNat % 16 = 0 := by
    rw [toNat_add_of_q806x _ _ (by have : (0x210#64 : BitVec 64).toNat = 0x210 := rfl; omega)]
    have : (0x210#64 : BitVec 64).toNat = 0x210 := rfl
    omega
  -- mov w0, w22
  refine stepA_q806x 0x1005bb4#64 0x4bb4 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (((t.regs.read 22#5).truncate 32).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movw32 _ _ _ rfl rfl) ?_
  -- add sp, sp, #0x210
  refine stepA_q806x 0x1005bb8#64 0x4bb8 (.addSubImm .W64 .ADD .sp .sp 0x210#12 false)
    (fun _ t => { t with sp := t.sp + (0x210#12 : BitVec 12).zeroExtend 64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_addsp _ _) ?_ (hspf := fun b _ => by
      show ((T b).sp + (0x210#12 : BitVec 12).zeroExtend 64).toNat ≤ _
      rw [hT.sp b, H.spn b, show (0x210#12 : BitVec 12).zeroExtend 64 = 0x210#64 from rfl,
        toNat_add_of_q806x _ _ (by simp; omega)]; simp)
  have sp1 : ∀ b, (T b).sp + (0x210#12 : BitVec 12).zeroExtend 64 = B + 0x210#64 := fun b => by
    rw [hT.sp b]; rfl
  -- ldp x20, x19, [sp, #0x50]
  refine stepLdp 0x1005bbc#64 0x4bbc 20#5 19#5 (.Offset .sp 0x50#64) (B + 0x260#64)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x50#64) (fun b => by rw [ea_sp (sp1 b) 0x50#64, hF])
    (fun b => rw8 b 0x260 (by omega)) (fun b => by rw [add_off B 0x260 8]; exact rw8 b 0x268 (by omega))
    (fun b => (hT.slot b).2.2.2.2.2.2.2.2.2.2.1)
    (fun b => by rw [add_off B 0x260 8]; exact (hT.slot b).2.2.2.2.2.2.2.2.2.2.2) ?_
  -- ldp x22, x21, [sp, #0x40]
  refine stepLdp 0x1005bc0#64 0x4bc0 22#5 21#5 (.Offset .sp 0x40#64) (B + 0x250#64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x40#64) (fun b => by rw [ea_sp (sp1 b) 0x40#64, hF])
    (fun b => rw8 b 0x250 (by omega)) (fun b => by rw [add_off B 0x250 8]; exact rw8 b 0x258 (by omega))
    (fun b => (hT.slot b).2.2.2.2.2.2.2.2.1)
    (fun b => by rw [add_off B 0x250 8]; exact (hT.slot b).2.2.2.2.2.2.2.2.2.1) ?_
  -- ldp x24, x23, [sp, #0x30]
  refine stepLdp 0x1005bc4#64 0x4bc4 24#5 23#5 (.Offset .sp 0x30#64) (B + 0x240#64)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x30#64) (fun b => by rw [ea_sp (sp1 b) 0x30#64, hF])
    (fun b => rw8 b 0x240 (by omega)) (fun b => by rw [add_off B 0x240 8]; exact rw8 b 0x248 (by omega))
    (fun b => (hT.slot b).2.2.2.2.2.2.1)
    (fun b => by rw [add_off B 0x240 8]; exact (hT.slot b).2.2.2.2.2.2.2.1) ?_
  -- ldp x26, x25, [sp, #0x20]
  refine stepLdp 0x1005bc8#64 0x4bc8 26#5 25#5 (.Offset .sp 0x20#64) (B + 0x230#64)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x20#64) (fun b => by rw [ea_sp (sp1 b) 0x20#64, hF])
    (fun b => rw8 b 0x230 (by omega)) (fun b => by rw [add_off B 0x230 8]; exact rw8 b 0x238 (by omega))
    (fun b => (hT.slot b).2.2.2.2.1)
    (fun b => by rw [add_off B 0x230 8]; exact (hT.slot b).2.2.2.2.2.1) ?_
  -- ldp x28, x27, [sp, #0x10]
  refine stepLdp 0x1005bcc#64 0x4bcc 28#5 27#5 (.Offset .sp 0x10#64) (B + 0x220#64)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x10#64) (fun b => by rw [ea_sp (sp1 b) 0x10#64, hF])
    (fun b => rw8 b 0x220 (by omega)) (fun b => by rw [add_off B 0x220 8]; exact rw8 b 0x228 (by omega))
    (fun b => (hT.slot b).2.2.1)
    (fun b => by rw [add_off B 0x220 8]; exact (hT.slot b).2.2.2.1) ?_
  -- ldp x29, x30, [sp], #0x60
  refine stepLdpPost 0x1005bd0#64 0x4bd0 29#5 30#5 0x60#64 (B + 0x210#64)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => sp1 b)
    (fun b => by rw [sp1 b]; exact spAligned_of' alF)
    (fun b => rw8 b 0x210 (by omega)) (fun b => by rw [add_off B 0x210 8]; exact rw8 b 0x218 (by omega))
    (fun b => (hT.slot b).1)
    (fun b => by rw [add_off B 0x210 8]; exact (hT.slot b).2.1) ?_
    (fun b => by rw [add_off B 0x210 0x60, H.spn b, toNat_add_of_q806x _ _ (by simp; omega)]; simp)
  -- ret
  refine stepA_q806x 0x1005bd4#64 0x4bd4 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sM : ∀ b, (S' b).mem = (T b).mem := fun b => by subst hS'; rfl
  have sS : ∀ b, (S' b).sp = (s b).sp := fun b => by
    subst hS'; show B + 0x210#64 + 0x60#64 = _; rw [H.sp b, add_off B 0x210 0x60]
  have sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = true ∧ (S' b).os = (T b).os ∧
      (S' b).tpidrEl0 = (T b).tpidrEl0 ∧ (S' b).vregs = (T b).vregs ∧
      (S' b).fpsr = (T b).fpsr ∧ (S' b).exclFails = (T b).exclFails ∧
      (S' b).pstate = (T b).pstate := fun b => by
    subst hS'; exact ⟨(hT.good b).2.1, (hT.good b).2.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sP : ∀ b, (S' b).pc = (s b).regs.read 30#5 := fun b => by
    subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have sR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (S' b).regs.read i = (s b).regs.read i := by
    intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by
      have : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
          i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨
          i.toNat = 29 ∨ i.toNat = 30 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [← h]
    subst hS'
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have s0 : ∀ b, (S' b).regs.read 0#5 = (((T b).regs.read 22#5).truncate 32).zeroExtend 64 :=
    fun b => by subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have hret : ∀ b, AbiReturn (s b) (S' b) := by
    intro b
    refine ⟨(sF b).1, sP b, sS b, fun i h1 h2 => sR b i h1 (by omega), fun i h1 h2 => ?_⟩
    rw [(sF b).2.2.2.2.1]; exact hT.vlo b i h1 h2
  have hacc := fun b => acc_final (Q798.OpenvX.accX_acc (accX_quiet hH hErr (H.A b) H.obj
    (hT.acc b) ⟨fun a _ => by rw [sM b]; exact ⟨rfl, rfl, rfl⟩,
      fun a _ => by rw [sM b]; exact ⟨rfl, rfl⟩, (sF b).2.2.1, (sF b).2.2.2.1⟩)) (hret b)
  have hlT := hT.low
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  have hw : ∀ b, (((T b).regs.read 22#5).truncate 32).zeroExtend 64 =
      ((boolInt p.ok).zeroExtend 64 : BitVec 64) := fun b => by
    rw [← h22 b]
  refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩) ⟨fun b => imageLoaded_of_mem
    (hT.il b) (sM b), w, ?_, fun b => ⟨?_, by rw [(sF b).2.1, H.dit b], (hacc b).1,
      fun c h => cinv_of_read8 h (hacc b).2.1, (hacc b).2.1, ?_⟩⟩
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
      by_cases h0' : i = 0#5
      · subst h0'; rw [s0, s0, hw, hw]
      by_cases hc : 19 ≤ i.toNat ∧ i.toNat ≤ 30
      · rw [sR false i hc.1 hc.2, sR true i hc.1 hc.2]; exact lreg i hs
      rcases (by omega : i.toNat ≤ 18 ∨ i.toNat = 31) with h | h
      · exact absurd (Or.inr ⟨h, h0'⟩) hi
      · have e : i = 31#5 := by bv_omega
        subst e
        rw [show (S' false).regs.read 31#5 = (T false).regs.read 31#5 by
              subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte],
            show (S' true).regs.read 31#5 = (T true).regs.read 31#5 by
              subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]]
        exact treg 31#5 (by rintro (h' | h'); exact hs h'; simp at h')
    · rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1]; exact tvlo i hi
    · rw [sM, sM]; exact tperm a
    · rw [sM, sM]; exact tvm a
    · rw [sM, sM]
      refine tmem a ?_
      intro h
      apply ha
      show p.sec.mem a ∨ ((∃ x ∈ (openvShape p).outs, InBuf x a) ∨
        stackBelow p.stackLo (s false).sp a ∨ CtxObj p.q a ∨ False)
      rw [H.sp false]; exact h
  · exact (hacc b).2.2
  · unfold retInt
    rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, s0 b, ← h22 b]
    apply BitVec.eq_of_toNat_eq; simp

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXMem
/-!
# q798 `EVP_AEAD_CTX_openv`: buffer facts, `J` across own steps, `memset` calls

What `ApiPre` gives about the buffers of `openvShape`, what survives inner calls (`AccX`);
`J.step` (own steps writing bytes `A` in the write set, equal in both runs or secret-bounded);
`reach_set`: a `memset` of an output buffer (`MemOk.memset`) from `J` states.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-! ## `ApiPre` of `openvShape` -/

theorem Hyp.lt48 (H : Hyp HInv EInv env p s B) {x : Buf} (hx : x ∈ (openvShape p).all) :
    x.1.toNat + x.2 ≤ 2 ^ 48 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h x hx

theorem Hyp.bufs (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (openvShape p).all) {a : BitVec 64} (ha : InBuf x a) :
    CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo (s b).sp a ∧
      ¬ StackArgBytes (s b) ((openvShape p).args.length - 8) a ∧ ¬ CtxObj p.q a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.rdIn (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (openvShape p).ins ++ (openvShape p).arrays) {a : BitVec 64} (ha : InBuf x a) :
    IsReadable (s b).mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.rwOut (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (openvShape p).outs ++ (openvShape p).cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (s b).mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.dis (H : Hyp HInv EInv env p s B) {o x : Buf}
    (ho : o ∈ (openvShape p).outs ++ (openvShape p).ins)
    (hx : x ∈ (openvShape p).cells.map cellBuf ++ (openvShape p).arrays) : BufDisjoint o x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h o ho x hx

theorem Hyp.disCA (H : Hyp HInv EInv env p s B) {c : BitVec 64}
    (hc : c ∈ (openvShape p).cells) {x : Buf} (hx : x ∈ (openvShape p).arrays) :
    BufDisjoint (cellBuf c) x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h c hc x hx

theorem mem_all_of_outs {x : Buf} (hx : x ∈ (openvShape p).outs) : x ∈ (openvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hx))

theorem mem_all_of_ins {x : Buf} (hx : x ∈ (openvShape p).ins) : x ∈ (openvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))

theorem mem_all_of_arrays {x : Buf} (hx : x ∈ (openvShape p).arrays) :
    x ∈ (openvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inr hx

theorem mem_all_cell : cellBuf p.cell ∈ (openvShape p).all := by
  unfold Shape.all; simp [openvShape]

theorem mem_outs_iov {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).outBuf ∈ (openvShape p).outs := by
  simp only [openvShape, List.mem_map]
  exact ⟨_, List.getElem_mem hj, rfl⟩

theorem mem_ins_iov {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).inBuf ∈ (openvShape p).ins := by
  simp only [openvShape, List.mem_append, List.mem_map]
  exact Or.inr ⟨_, List.getElem_mem hj, rfl⟩

theorem mem_arr_iov : (p.iovAt, 24 * p.iov.length) ∈ (openvShape p).arrays := by
  simp [openvShape, vecArrays]

theorem mem_arr_adv : (p.advAt, 16 * p.adv.length) ∈ (openvShape p).arrays := by
  simp [openvShape, vecArrays]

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
    {x : Buf} (hx : x ∈ (openvShape p).arrays) {a : BitVec 64} (ha : InBuf x a) :
    ¬ HeapCallFp env p.L p.stackLo (s b) (accFp p (openvShapeL p)) a := by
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
    · have hc : y = cellBuf p.cell := by simpa [openvShapeL, openvShape] using hy
      subst hc
      exact H.disCA (c := p.cell) (by simp [openvShape]) hx a hiny ha

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXMem2
/-!
# q798 `EVP_AEAD_CTX_openv`: `J` across own steps and `memset` calls
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

theorem J.permC (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {a : BitVec 64} (h : CallerMem env p.L p.O a) :
    (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
  (hT.acc b).1.2.1 a (by
    rcases (callerMem_facts hH H h).2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, id⟩)

theorem J.rwOut (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {x : Buf}
    (hx : x ∈ (openvShape p).outs ++ (openvShape p).cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (T b).mem a := by
  have hall : x ∈ (openvShape p).all := by
    rcases List.mem_append.1 hx with h | h
    · exact mem_all_of_outs h
    · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h)
  have hk := hT.permC hH H b (H.bufs b hall ha).1
  exact isRw_of_kept hk.1 hk.2 (H.rwOut b hx ha)

theorem J.arr (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {x : Buf} (hx : x ∈ (openvShape p).arrays)
    {a : BitVec 64} (ha : InBuf x a) :
    (T b).mem.read8 a = (s b).mem.read8 a ∧ IsReadable (T b).mem a := by
  have hk := (hT.acc b).1.1 a (H.notFpArr hH b hx ha)
  exact ⟨hk.2.2, isReadable_congr ⟨hk.1, hk.2.1⟩
    (H.rdIn b (List.mem_append_right _ hx) ha)⟩

theorem J.envOk (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) : EnvOk (T b) :=
  envOk_kept (H.env b) (hT.acc b).2.2.2.2.2.2

theorem J.x30 (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) : (T false).regs.read 30#5 = (T true).regs.read 30#5 :=
  hT.low.1 30#5 (fun h => h.elim H.x30 (by decide))

theorem cs_pub {top : BitVec 64} {i : BitVec 5} (h : ¬ (CS p top).regs i) :
    i = 30#5 ∨ i = 31#5 := by
  have : ¬ i.toNat ≤ 29 := fun h' => h (Or.inr h')
  have := i.isLt
  rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
  · left; bv_omega
  · right; bv_omega

/-- `J` across own steps writing the bytes `A` (in the write set, off the slots and the image;
equal in both runs unless secret-bounded). -/
theorem J.step (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : J HInv EInv env p s B w Lx T)
    {A : BitVec 64 → Prop} (hg : Good T') (hw : ∀ b, Wrote A (T b).mem (T' b).mem)
    (hA : ∀ b a, A a → GWX p (openvShapeL p) (s b) Lx a)
    (hAf : ∀ a, A a → ¬ InRange (B + 0x210#64) 0x60 a) (hAi : ∀ a, A a → ¬ InImage a)
    (hAl : ∀ a, A a → ¬ (CS p (B + 0x270#64)).mem a →
      (T' false).mem.read8 a = (T' true).mem.read8 a)
    (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : J HInv EInv env p s B w Lx T' := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨hg, fun b => imageLoaded_wrote (h.il b) (hw b) hAi, fun b => (hsp b).trans (h.sp b),
    fun b => accX_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a ha => ⟨(hw b).perm a, (hw b).vm a, (hw b).rd a (fun h' => ha (hA b a h'))⟩,
        fun a _ => ⟨(hw b).perm a, (hw b).vm a⟩, hos b, htp b⟩,
    fun b => slots_congr (h.slot b) (by have := H.h48; omega)
      (fun a ha => (hw b).rd a (fun h' => hAf a h' ha)),
    ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi,
      fun a => by rw [(hw false).perm, (hw true).perm]; exact lperm a,
      fun a => by rw [(hw false).vm, (hw true).vm]; exact lvm a, fun a ha => ?_,
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [(hg false).2.2, (hg true).2.2], by rw [he, he]; exact lexcl,
      by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2⟩
  · rcases cs_pub hi with rfl | rfl
    · exact h30
    · rw [h31, h31]; exact lreg _ hi
  · by_cases hA' : A a
    · exact hAl a hA' ha
    · rw [(hw false).rd a hA', (hw true).rd a hA']; exact lmem a ha

/-- `J` across own steps writing registers only. -/
theorem J.regs (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : J HInv EInv env p s B w Lx T)
    (hg : Good T') (hm : ∀ b, (T' b).mem = (T b).mem) (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : J HInv EInv env p s B w Lx T' :=
  h.step hH hErr H (A := fun _ => False) hg
    (fun b => ⟨fun x => by rw [hm b], fun x => by rw [hm b], fun x _ => by rw [hm b]⟩)
    (fun _ _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    hsp hos htp hv hf he h30 h31 hpc

end

set_option maxHeartbeats 2000000 in
/-- A `memset(dst, 0, n)` of an output buffer from `J` states. -/
theorem reach_set {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hU : J HInv EInv env p s B w Lx U) (hpc : ∀ b, (U b).pc = memsetAddr) {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites memsetAddr)
    (hne : memsetAddr ≠ ret) {dst : BitVec 64} {n : Nat} (hdst : (dst, n) ∈ (openvShape p).outs)
    (hx0 : ∀ b, (U b).regs.read 0#5 = dst) (hx1 : ∀ b, (U b).regs.read 1#5 = 0#64)
    (hx2 : ∀ b, (U b).regs.read 2#5 = len64 n)
    (hcont : ∀ T : Bool → State, J HInv EInv env p s B w Lx T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hall := mem_all_of_outs hdst
  have hlt : dst.toNat + n ≤ 2 ^ 48 := H.lt48 hall
  have hsb : ∀ a, stackBelow p.stackLo B a → stackBelow p.stackLo (B + 0x270#64) a := by
    intro a ha; unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hsbs : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (s b).sp a := by
    intro b a ha; rw [H.sp b]; exact hsb a ha
  have hframeNS : ∀ a, InRange (B + 0x210#64) 0x60 a → ¬ stackBelow p.stackLo B a := by
    intro a ha h; unfold InRange at ha; unfold stackBelow at h
    rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega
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
    have hfr : ∀ b a, InRange (B + 0x210#64) 0x60 a → (T b).mem.read8 a = (U b).mem.read8 a := by
      intro b a ha
      refine ((pp b).2.1 a ?_).2.2
      rintro (⟨x, hx, hin⟩ | hs)
      · simp [setShape, setArgs] at hx; subst hx
        refine (H.bufs b hall hin).2.1 (by
          rw [H.sp b]; unfold InRange at ha; unfold stackBelow
          rw [toNat_add_of_q806x _ _ (by omega)] at ha
          rw [toNat_add_of_q806x _ _ (by omega)]; omega)
      · rw [hU.sp b] at hs; exact hframeNS a ha hs
    have hc : J HInv EInv env p s B w Lx T := by
      refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (pp b).1.1, (hpT b).2.1.trans (hU.good b).2.2⟩,
        hilT, fun b => (pp b).1.2.2.1.trans (hU.sp b), fun b => ?_,
        fun b => slots_congr (hU.slot b) (by omega) (hfr b), lowEq_mono ?_ hlT,
        fun b i h1 h2 => ((pp b).1.2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2)⟩
      · refine accX_quiet hH hErr (H.A b) H.obj (hU.acc b) (gwx_of_gw (quiet_of_plainPost (pp b) ?_))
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

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXOssl
/-!
# q798 `EVP_AEAD_CTX_openv`: `OsslCallPre` for the array's `OPENSSL_malloc`/`OPENSSL_free`

`hargs`: an allocator call's parameter from `AccX`'s representation indices; `osslPre`: its
precondition at a state below the frame with `AccX` from the entry.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

/-- The stack below a state under the frame stays read-write. -/
theorem accX_stk (H : Hyp HInv EInv env p s B) (b : Bool) {U : State}
    (hacc : AccX HInv EInv env p (openvShapeL p) w Lx (s b) U) (hsp : U.sp.toNat ≤ B.toNat)
    {need : Nat} (hneed : p.stackLo.toNat + need ≤ U.sp.toNat) : StackOk p.stackLo need U := by
  have h48 := H.h48
  refine ⟨hneed, by omega, fun a ha => ?_⟩
  have hf : stackBelow p.stackLo (B + 0x270#64) a := by
    unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hk := hacc.1.2.1 _ (Or.inl (H.stkO b _ hf))
  exact ⟨isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1, (H.stkRw b _ hf).2⟩

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXTail
/-!
# q798 `EVP_AEAD_CTX_openv`: the failure cleanup (0x1005b80-0x1005bb0)

```
1005b80 cbz x20, 1005bb0          ; num_iovec == 0
1005b84 add x20, x21, #0x10       ; &iovec[0].len
1005b88 b 1005b98
1005b8c subs x24, x24, #0x18      ; latch
1005b90 add x20, x20, #0x18
1005b94 b.eq 1005bb0
1005b98 ldr x2, [x20]             ; iovec[j].len
1005b9c cbz x2, 1005b8c
1005ba0 ldur x0, [x20, #-0x10]    ; iovec[j].out
1005ba4 mov w1, wzr
1005ba8 bl memset
1005bac b 1005b8c
1005bb0 str xzr, [x19]            ; *out_total_bytes = 0
```
then the epilogue with `w22 = 0`. `tail`: from `J` states (no extra block) at 0x1005b80.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono read8_write64_cong lo_ne eq_flag exec_bcond_t'
  exec_bcond_f')

theorem exec_cbz_z'' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem exec_cbz_nz'' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

/-- The iovec array after inner calls: readable, as at entry. -/
theorem J.iov (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {j o : Nat} (hj : j < p.iov.length)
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

theorem Hyp.iovIn (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.iov.length) :
    (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 8)) = (p.iov[j]'hj).2.1 := by
  rw [read64_of_readLe (H.iov b j hj).2.1]; simp

end

set_option maxHeartbeats 4000000 in
/-- 0x1005bb0: `*out_total_bytes = 0`, then the epilogue. -/
theorem fin0 {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : J HInv EInv env p s B w [] T)
    (hpc : ∀ b, (T b).pc = 0x1005bb0#64) (hok : p.ok = false)
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) (h22 : ∀ b, (T b).regs.read 22#5 = 0#64) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hcl := H.lt48 (mem_all_cell (p := p))
  have hcin : ∀ a, InRange p.cell 8 a → InBuf (cellBuf p.cell) a := fun a h => h
  have hcrw : ∀ b, RwN (T b).mem p.cell 8 := fun b i hi =>
    hT.rwOut hH H b (x := cellBuf p.cell) (by simp [openvShape]) (by
      unfold InBuf InRange cellBuf; dsimp only
      rw [toNat_add_of_q806x _ _ (by simp [cellBuf] at hcl; omega)]; omega)
  refine stepStr_q806x 0x1005bb0#64 0x4bb0 .X64 .xzr (.Offset (.gpr 19#5) 0#64) p.cell
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), h19 b, BitVec.add_zero]) hcrw (fun b => rfl) ?_
  have hA : ∀ b a, InRange p.cell 8 a → ¬ stackBelow p.stackLo (s b).sp a ∧ ¬ InImage a ∧
      (∃ x ∈ (openvShapeL p).outs ++ (openvShapeL p).cells.map cellBuf, InBuf x a) := by
    intro b a ha
    have hb := H.bufs b (mem_all_cell (p := p)) (hcin a ha)
    exact ⟨hb.2.1, (callerMem_facts hH H hb.1).1, ⟨cellBuf p.cell, by simp [openvShapeL, openvShape], ha⟩⟩
  refine epi hH hErr H (hT.step hH hErr H (A := InRange p.cell 8)
    (fun b => ⟨code_wrote_q806x (hT.good b).1 ((Wrote.refl_q806x _ _).then64_q806x _ (fun i hi => by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by simp [cellBuf] at hcl; omega)]; omega) (hcrw b))
        (fun a h => (hA b a h).2.1), (hT.good b).2.1, (hT.good b).2.2⟩)
    (fun b => (Wrote.refl_q806x _ _).then64_q806x _ (fun i hi => by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by simp [cellBuf] at hcl; omega)]; omega) (hcrw b))
    (fun b a h => Or.inl (Or.inr (hA b a h).2.2))
    (fun a h hf => (hA false a h).1 (by
      rw [H.sp false]; unfold InRange at hf; unfold stackBelow
      have := H.lo; have := H.h48
      rw [toNat_add_of_q806x _ _ (by omega)] at hf ⊢; omega))
    (fun a h => (hA false a h).2.1)
    (fun a h _ => by
      simp only [Mem.writeSized]
      exact read8_write64_cong _ _ _ _ _ (fun hn => absurd h (by
        unfold InRange; intro ⟨h1, h2⟩
        have hx := hn (a.toNat - p.cell.toNat) (by omega)
        apply hx
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_of_q806x _ _ (by simp [cellBuf] at hcl; omega)]; omega)))
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (hT.x30 H) (fun b => rfl) rfl) (fun b => rfl) (fun b => by
      show ((T b).regs.read 22#5).setWidth 32 = _; rw [h22 b, hok]; rfl)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXTail2
/-!
# q798 `EVP_AEAD_CTX_openv`: the failure cleanup loop (0x1005b80-0x1005bac)

`tail`: from `J` states (no extra block) at 0x1005b80 with `x19 = out_total_bytes`,
`x20 = num_iovec`, `x21 = iovec`, `x22 = 0`, `x24 = 24 num_iovec`, the runs reach `FinQ`
(`p.ok = false`), by induction on the iovecs left.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono read8_write64_cong lo_ne eq_flag exec_bcond_t'
  exec_bcond_f')

theorem site_set_tail : (0x1005bac#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The latch at 0x1005b8c. -/
theorem latch {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) (hok : p.ok = false) {m j : Nat}
    (hjm : j + (m + 1) = p.iov.length) {T : Bool → State} (hT : J HInv EInv env p s B w [] T)
    (hpc : ∀ b, (T b).pc = 0x1005b8c#64)
    (h20 : ∀ b, (T b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16))
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * (m + 1)))
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) (h22 : ∀ b, (T b).regs.read 22#5 = 0#64)
    (hnext : ∀ T' : Bool → State, J HInv EInv env p s B w [] T' →
      (∀ b, (T' b).pc = 0x1005b98#64) →
      (∀ b, (T' b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) →
      (∀ b, (T' b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) →
      (∀ b, (T' b).regs.read 19#5 = p.cell) → (∀ b, (T' b).regs.read 22#5 = 0#64) → 0 < m →
      Reach k s T' (FinQ HInv EInv env p s)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  -- subs x24, x24, #0x18
  refine stepA_q806x 0x1005b8c#64 0x4b8c (.addSubImm .W64 .SUBS (.gpr 24#5) (.gpr 24#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 24#5 (t.regs.read 24#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 24#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x20, x20, #0x18
  refine stepA_q806x 0x1005b90#64 0x4b90 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 20#5 (t.regs.read 20#5 + (0x018#12).zeroExtend 64),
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
  have v20 : ∀ b, (T b).regs.read 20#5 + (0x018#12).zeroExtend 64 =
      p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16) := fun b => by
    rw [h20 b, BitVec.add_assoc, show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, show 24 * j + 16 + 24 = 24 * (j + 1) + 16 by omega]
  have hS : ∀ (T' : Bool → State), (∀ b, T' b = { T b with
      regs := ((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).write 20#5
        (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).read 20#5 +
          (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 ((T b).regs.read 24#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := (T' b).pc }) → (T' false).pc = (T' true).pc → J HInv EInv env p s B w [] T' := by
    intro T' e hpc'
    refine hT.regs hH hErr H (fun b => by rw [e b]; exact hT.good b) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b])
      (by rw [e false, e true]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
          exact hT.x30 H)
      (fun b => by rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      hpc'
  have k19 : ∀ b, (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).write
      20#5 (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).read 20#5 +
          (0x018#12).zeroExtend 64)).read 19#5 = p.cell := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h19 b
  have k22 : ∀ b, (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).write
      20#5 (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).read 20#5 +
          (0x018#12).zeroExtend 64)).read 22#5 = 0#64 := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h22 b
  by_cases hm : m = 0
  · refine stepA_q806x 0x1005b94#64 0x4b94 (.bCond .EQ 0x1c#64)
      (fun _ t => { t with pc := t.pc + 0x1c#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 0x1c#64 = 0x1005bb0#64 := fun b => by rw [hpc b]; rfl
    exact fin0 hH hErr H (hS _ (fun b => rfl) (by simp only [ep])) (fun b => ep b) hok k19 k22
  · refine stepA_q806x 0x1005b94#64 0x4b94 (.bCond .EQ 0x1c#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 4#64 = 0x1005b98#64 := fun b => by rw [hpc b]; rfl
    exact hnext _ (hS _ (fun b => rfl) (by simp only [ep])) (fun b => ep b)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v20 b)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v24 b)
      k19 k22 (by omega)

set_option maxHeartbeats 4000000 in
/-- The body at 0x1005b98 for the iovec `j`. -/
theorem body {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) (hok : p.ok = false) {m j : Nat}
    (hjm : j + (m + 1) = p.iov.length) {T : Bool → State} (hT : J HInv EInv env p s B w [] T)
    (hpc : ∀ b, (T b).pc = 0x1005b98#64)
    (h20 : ∀ b, (T b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16))
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * (m + 1)))
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) (h22 : ∀ b, (T b).regs.read 22#5 = 0#64)
    (hnext : ∀ T' : Bool → State, J HInv EInv env p s B w [] T' →
      (∀ b, (T' b).pc = 0x1005b98#64) →
      (∀ b, (T' b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) →
      (∀ b, (T' b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) →
      (∀ b, (T' b).regs.read 19#5 = p.cell) → (∀ b, (T' b).regs.read 22#5 = 0#64) → 0 < m →
      Reach k s T' (FinQ HInv EInv env p s)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hj : j < p.iov.length := by omega
  have hob := H.lt48 (mem_all_of_outs (mem_outs_iov hj))
  change (p.iov[j]'hj).1.toNat + (p.iov[j]'hj).2.2 ≤ 2 ^ 48 at hob
  -- ldr x2, [x20]
  refine stepLdrR 0x1005b98#64 0x4b98 .W64 .X64 2#5 (.Offset (.gpr 20#5) 0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2)
    (by rfl) rfl (by omega) (by omega) rfl hT.good hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg (by rfl), h20 b, BitVec.add_zero])
    (fun b => (hT.iov hH H b hj (o := 16) (by omega)).1) (fun b => ?_) ?_
  · simp only [ldVal, Mem.readSized]
    rw [(hT.iov hH H b hj (o := 16) (by omega)).2, H.iovLen b hj]
  have r20 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 20#5 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 16) := fun b => by rw [rd_ne _ _ _ _ (by decide), h20 b]
  have r24 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 24#5 =
      BitVec.ofNat 64 (24 * (m + 1)) := fun b => by rw [rd_ne _ _ _ _ (by decide), h24 b]
  have r19 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 19#5 =
      p.cell := fun b => by rw [rd_ne _ _ _ _ (by decide), h19 b]
  have r22 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 22#5 =
      0#64 := fun b => by rw [rd_ne _ _ _ _ (by decide), h22 b]
  have J1 : J HInv EInv env p s B w [] (fun b => { T b with
      regs := (T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2),
      pc := 0x1005b98#64 + 4#64 }) :=
    hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hT.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) rfl
  by_cases hz : (p.iov[j]'hj).2.2 = 0
  · refine stepA_q806x 0x1005b9c#64 0x4b9c (.cbz .W64 false (.gpr 2#5) 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_cbz_z'' _ _ _ rfl (by rw [rd_same, hz])) ?_
    refine latch hH hErr H hok hjm (J1.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (J1.x30 H) (fun b => rfl) rfl)
      (fun b => by show (0x1005b98#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64) = 0x1005b8c#64; decide)
      r20 r24 r19 r22 hnext
  have hnz : BitVec.ofNat 64 (p.iov[j]'hj).2.2 ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x1005b9c#64 0x4b9c (.cbz .W64 false (.gpr 2#5) 0xfffffffffffffff0#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz'' _ _ _ rfl (by rw [rd_same]; exact hnz)) ?_
  -- ldur x0, [x20, #-0x10]
  have e16 : p.iovAt + BitVec.ofNat 64 (24 * j + 16) + 0xfffffffffffffff0#64 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 0) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 0 by decide]
    simp
  refine stepLdrR 0x1005ba0#64 0x4ba0 .W64 .X64 0#5
    (.UnscaledOffset (.gpr 20#5) 0xfffffffffffffff0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 0)) (fun _ => (p.iov[j]'hj).1)
    (by rfl) rfl (by omega) (by omega) rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => rfl) (fun b => ?_)
    (fun b => (hT.iov hH H b hj (o := 0) (by omega)).1) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show (((T b).regs.write 2#5 _).read 20#5 + _, none) = _
    rw [r20 b, e16]
  · simp only [ldVal, Mem.readSized]
    rw [(hT.iov hH H b hj (o := 0) (by omega)).2, H.iovOut b hj]
  -- mov w1, wzr
  refine stepA_q806x 0x1005ba4#64 0x4ba4 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- bl memset
  refine stepA_q806x 0x1005ba8#64 0x4ba8 (.bl 0x7c58#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x7c58#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_set hH hErr hM H (J1.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    rfl)
    (fun b => rfl) (ret := 0x1005bac#64)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    site_set_tail (by decide) (dst := (p.iov[j]'hj).1) (n := (p.iov[j]'hj).2.2) (mem_outs_iov hj)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rfl)
    (fun T' hT' hpc' hk => ?_)
  -- b 0x1005b8c
  refine stepA_q806x 0x1005bac#64 0x4bac (.b 0xffffffffffffffe0#64)
    (fun _ t => { t with pc := t.pc + 0xffffffffffffffe0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT'.good hpc'
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  have ep : ∀ b, (T' b).pc + 0xffffffffffffffe0#64 = 0x1005b8c#64 := fun b => by rw [hpc' b]; rfl
  have kk : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 30#5 →
      (T' b).regs.read i = (T b).regs.read i := by
    intro b i h1 h2 h30
    rw [hk b i h1 h2]
    simp only [rd_write_q806x, h30, if_false, lo_ne h1 (d := 0#5) (by decide),
      lo_ne h1 (d := 1#5) (by decide), lo_ne h1 (d := 2#5) (by decide)]
  refine latch hH hErr H hok hjm (hT'.regs hH hErr H (fun b => hT'.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (hT'.x30 H) (fun b => rfl) (by simp only [ep])) ep
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) hnext
  · show (T' b).regs.read 20#5 = _
    rw [kk b 20#5 (by decide) (by decide) (by decide)]; exact h20 b
  · show (T' b).regs.read 24#5 = _
    rw [kk b 24#5 (by decide) (by decide) (by decide)]; exact h24 b
  · show (T' b).regs.read 19#5 = _
    rw [kk b 19#5 (by decide) (by decide) (by decide)]; exact h19 b
  · show (T' b).regs.read 22#5 = _
    rw [kk b 22#5 (by decide) (by decide) (by decide)]; exact h22 b

/-- The loop, by induction on the number `m` of iovecs left. -/
theorem tail_loop {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) (hok : p.ok = false) :
    ∀ (m j : Nat) (T : Bool → State), j + m = p.iov.length → 0 < m →
      J HInv EInv env p s B w [] T → (∀ b, (T b).pc = 0x1005b98#64) →
      (∀ b, (T b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16)) →
      (∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) →
      (∀ b, (T b).regs.read 19#5 = p.cell) → (∀ b, (T b).regs.read 22#5 = 0#64) →
      Reach k s T (FinQ HInv EInv env p s) := by
  intro m
  induction m with
  | zero => intro j T _ h; omega
  | succ m ih =>
    intro j T hjm _ hT hpc h20 h24 h19 h22
    exact body hH hErr hM H hok hjm hT hpc h20 h24 h19 h22
      (fun T' hT' hpc' h20' h24' h19' h22' hm =>
        ih (j + 1) T' (by omega) hm hT' hpc' h20' h24' h19' h22')

set_option maxHeartbeats 4000000 in
/-- 0x1005b80: the failure cleanup, from `J` states. -/
theorem tail {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) (hok : p.ok = false)
    {T : Bool → State} (hT : J HInv EInv env p s B w [] T) (hpc : ∀ b, (T b).pc = 0x1005b80#64)
    (h20 : ∀ b, (T b).regs.read 20#5 = len64 p.iov.length)
    (h21 : ∀ b, (T b).regs.read 21#5 = p.iovAt)
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length))
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) (h22 : ∀ b, (T b).regs.read 22#5 = 0#64) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  by_cases hz : p.iov.length = 0
  · refine stepA_q806x 0x1005b80#64 0x4b80 (.cbz .W64 false (.gpr 20#5) 0x30#64)
      (fun _ t => { t with pc := t.pc + 0x30#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cbz_z'' _ _ _ rfl (by
        rw [h20 b, hz]; rfl)) ?_
    have ep : ∀ b, (T b).pc + 0x30#64 = 0x1005bb0#64 := fun b => by rw [hpc b]; rfl
    exact fin0 hH hErr H (hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (hT.x30 H) (fun b => rfl) (by simp only [ep])) ep hok h19 h22
  have hnz : len64 p.iov.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [len64, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x1005b80#64 0x4b80 (.cbz .W64 false (.gpr 20#5) 0x30#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cbz_nz'' _ _ _ rfl (by
      rw [h20 b]; exact hnz)) ?_
  -- add x20, x21, #0x10
  refine stepA_q806x 0x1005b84#64 0x4b84 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 21#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 20#5 (t.regs.read 21#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- b 0x1005b98
  refine stepA_q806x 0x1005b88#64 0x4b88 (.b 0x10#64)
    (fun _ t => { t with pc := t.pc + 0x10#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 0x10#64 = 0x1005b98#64 := fun b => by rw [hpc b]; rfl
  refine tail_loop hH hErr hM H hok p.iov.length 0 _ (by omega) (by omega)
    (hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hT.x30 H)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      (by simp only [ep])) ep (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [h21 b]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact h24 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact h19 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact h22 b

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXFree
/-!
# q798 `EVP_AEAD_CTX_openv`: `OPENSSL_free` of the array and the two endings (0x1005d3c-0x1005d4c)

```
1005d3c ldr x0, [sp, #0x70]       ; the heap array (0 when inline)
1005d40 strb wzr, [sp, #0x200]
1005d44 bl OPENSSL_free
1005d48 tbz w23, #0, 1005b80       ; failure: the cleanup
1005d4c b 1005bb4                  ; success: the epilogue
```
`J.afterHeap`: `J` after an allocator call from `J` states. `free_end`: from `J` at 0x1005d3c with
the array state (`ArrSt`) and the status `v` in `w22`, `w23`, the runs reach `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

/-- `J` after an allocator call (footprint on `L'`, extra bytes `ex` off the frame) from `J`
states at `sp = B`. -/
theorem J.afterHeap (H : Hyp HInv EInv env p s B) {U T : Bool → State}
    (hU : J HInv EInv env p s B w Lx U) {w' : Live × List (BitVec 32)} {Lx' L' : Live}
    {ex : BitVec 64 → Prop} {S' : Secrets}
    (habi : ∀ b, AbiReturn (U b) (T b)) (hil : ∀ b, ImageLoaded (T b))
    (hdit : ∀ b, (T b).dit = (U b).dit)
    (hmf : ∀ b, MemFrame (HeapCallFp env L' p.stackLo (U b) ex) (U b) (T b))
    (hex : ∀ a, InRange (B + 0x210#64) 0x60 a → ¬ ex a)
    (hacc : ∀ b, AccX HInv EInv env p (openvShapeL p) w' Lx' (s b) (T b))
    (hlow : LowEq S' (T false) (T true)) (hS : Secrets.Sub S' (CS p (B + 0x270#64))) :
    J HInv EInv env p s B w' Lx' T := by
  have h48 := H.h48
  have hlo := H.lo
  have hfr : ∀ b a, InRange (B + 0x210#64) 0x60 a → (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ha
    have hin : InRange B 0x270 a := by
      unfold InRange at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega
    have hst := H.frame hin
    have ho := H.stkO b a hst
    have hni := env.others_offImage a ho
    refine ((hmf b a) ?_).2.2
    rintro (⟨-, h, -⟩ | h | h | h | h)
    · exact h ho
    · exact hni (heapStatic_image h)
    · rw [hU.sp b] at h; unfold stackBelow at h; unfold InRange at hin; omega
    · exact hni (errno_image h)
    · exact hex a ha h
  refine ⟨fun b => ⟨code_of_loaded_q806x (hil b), (habi b).1, (hdit b).trans (hU.good b).2.2⟩, hil,
    fun b => (habi b).2.2.1.trans (hU.sp b), hacc,
    fun b => slots_congr (hU.slot b) (by omega) (hfr b), lowEq_mono hS hlow,
    fun b i h1 h2 => ((habi b).2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2)⟩

/-- Stack below `B` is in `CS`. -/
theorem cs_stk (H : Hyp HInv EInv env p s B) {a : BitVec 64} {SP : BitVec 64}
    (hSP : SP.toNat ≤ B.toNat) (h : stackBelow p.stackLo SP a) : (CS p (B + 0x270#64)).mem a := by
  have := H.h48
  refine Or.inr (Or.inr (Or.inl ?_))
  unfold stackBelow at h ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXFree2
/-!
# q798 `EVP_AEAD_CTX_openv`: `OPENSSL_free` from `J` states

`heapLow`: the allocator call's `LowEq` from `J`'s, with `x0` equal. `reach_freeN`:
`OPENSSL_free(NULL)` (no extra block); `reach_freeB`: `OPENSSL_free(u)` of the heap array's block
(`blkU p u`, prefix `24 n`). Both continue from `J` states at the return address with `x19`-`x29`
kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

theorem nostop {U : Bool → State} {e ret : BitVec 64} (b : Bool) (hpc : (U b).pc = e)
    (hx30 : (U b).regs.read 30 = ret) (hne : e ≠ ret) (hrun : (U b).status = .Running) :
    ¬ CallStop (U b) (U b) := by
  rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
  · rw [hpc, hx30] at h; exact hne h
  · rw [hrun] at h; cases h
  · rw [hrun] at h; cases h

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXPro
/-!
# q798 `EVP_AEAD_CTX_openv`: the prologue (0x1005a84-0x1005ab4)

```
1005a84 stp x29, x30, [sp, #-0x60]!
1005a88 stp x28, x27, [sp, #0x10]
1005a8c mov x29, sp
1005a90 stp x26, x25, [sp, #0x20]
1005a94 stp x24, x23, [sp, #0x30]
1005a98 stp x22, x21, [sp, #0x40]
1005a9c stp x20, x19, [sp, #0x50]
1005aa0 sub sp, sp, #0x210
1005aa4 add x8, x2, x2, lsl #1
1005aa8 mov x20, x2
1005aac mov x19, x3
1005ab0 mov x21, x1
1005ab4 lsl x24, x8, #3           ; 24 num_iovec
```
`RA`: the argument registers and their copies. `J.mk0`: `J` from states that only wrote frame
bytes. `prologue`: from the entry to `J` with `RA` at 0x1005ab8.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

theorem RA.congr {p : ApiArgs} {X X' : Bool → State} (h : RA p X)
    (hr : ∀ b (i : BitVec 5), i.toNat < 8 ∨ 19 ≤ i.toNat → (X' b).regs.read i = (X b).regs.read i) :
    RA p X' :=
  ⟨fun b => (hr b _ (by decide)).trans (h.r0 b), fun b => (hr b _ (by decide)).trans (h.r1 b),
    fun b => (hr b _ (by decide)).trans (h.r2 b), fun b => (hr b _ (by decide)).trans (h.r3 b),
    fun b => (hr b _ (by decide)).trans (h.r4 b), fun b => (hr b _ (by decide)).trans (h.r5 b),
    fun b => (hr b _ (by decide)).trans (h.r6 b), fun b => (hr b _ (by decide)).trans (h.r7 b),
    fun b => (hr b _ (by decide)).trans (h.r19 b), fun b => (hr b _ (by decide)).trans (h.r20 b),
    fun b => (hr b _ (by decide)).trans (h.r21 b), fun b => (hr b _ (by decide)).trans (h.r24 b)⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- `J` from states that only wrote frame bytes since the entry. -/
theorem J.mk0 (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hg : Good X)
    (hw : ∀ b, Wrote (InRange B 0x270) (s b).mem (X b).mem) (hsp : ∀ b, (X b).sp = B)
    (hslot : ∀ b, Slots (s b) B (X b).mem)
    (hos : ∀ b, (X b).os = (s b).os) (htp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0)
    (hv : ∀ b, (X b).vregs = (s b).vregs) (hf : ∀ b, (X b).fpsr = (s b).fpsr)
    (he : ∀ b, (X b).exclFails = (s b).exclFails)
    (h30 : ∀ b, (X b).regs.read 30#5 = (s b).regs.read 30#5)
    (h31 : ∀ b, (X b).regs.read 31#5 = (s b).regs.read 31#5)
    (hpc : (X false).pc = (X true).pc) : J HInv EInv env p s B ([], p.Q) [] X := by
  have h48 := H.h48
  have hF : ∀ a, InRange B 0x270 a → stackBelow p.stackLo (B + 0x270#64) a := fun a ha => H.frame ha
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  refine ⟨hg, fun b => imageLoaded_wrote (H.il b) (hw b) (fun a ha => H.frameImg a ha), hsp,
    fun b => accX_quiet hH hErr (H.A b) H.obj (accX_init (H.A b))
      ⟨fun a ha => ⟨(hw b).perm a, (hw b).vm a, (hw b).rd a (fun h' => ha (Or.inl (Or.inl (by
        rw [H.sp b]; exact hF a h'))))⟩,
        fun a _ => ⟨(hw b).perm a, (hw b).vm a⟩, hos b, htp b⟩, hslot,
    ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun hi => absurd trivial hi,
      fun a => by rw [(hw false).perm, (hw true).perm]; exact lperm a,
      fun a => by rw [(hw false).vm, (hw true).vm]; exact lvm a, fun a ha => ?_,
      by rw [hsp, hsp], hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [(hg false).2.2, (hg true).2.2], by rw [he, he]; exact lexcl,
      by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos]; exact los⟩,
    fun b i _ _ => by rw [hv b]⟩
  · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
    rcases cs_pub hi with rfl | rfl
    · rw [h30, h30]; exact lreg _ hs
    · rw [h31, h31]; exact lreg _ hs
  · rw [hv, hv]; exact lvlo i (fun h => hi (Or.inl h))
  · by_cases hA : InRange B 0x270 a
    · exact absurd (Or.inr (Or.inr (Or.inl (hF a hA)))) ha
    · rw [(hw false).rd a hA, (hw true).rd a hA]; exact lmem a (fun h => ha (Or.inl h))

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 16000000 in
/-- The prologue: from the entry to `J` with `RA` at 0x1005ab8. -/
theorem prologue (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) (hpc : ∀ b, (s b).pc = 0x1005a84#64)
    (hcont : ∀ X, J HInv EInv env p s B ([], p.Q) [] X → RA p X →
      (∀ b, (X b).pc = 0x1005ab8#64) → (∀ b, Wrote (InRange B 0x270) (s b).mem (X b).mem) →
      Reach k s X Q) :
    Reach k s s Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hg : Good s := fun b => ⟨code_of_loaded_q806x (H.il b), H.run b, H.dit b⟩
  have hA : ∀ x, InRange B 0x270 x → ¬ InImage x := H.frameImg
  have g1 : ∀ b (W : Memory), Wrote (InRange B 0x270) (s b).mem W → Code W :=
    fun b W w => code_wrote_q806x (hg b).1 w hA
  have al : (B + BitVec.ofNat 64 0x210 &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ (by
    rw [toNat_add_of_q806x _ _ (by omega)]; have := H.al; omega)
  have ins := H.inF
  have rw0 : ∀ b o, o + 8 ≤ 0x270 → RwN (s b).mem (B + BitVec.ofNat 64 o) 8 := fun b o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hf := H.frame (H.frameB (o + i) (by omega))
    exact (H.stkRw b _ hf).1
  have eF : B + 0x270#64 + 0xffffffffffffffa0#64 = B + BitVec.ofNat 64 0x210 := by
    rw [BitVec.add_assoc]; rfl
  -- stp x29, x30, [sp, #-0x60]!
  refine stepStpPre_q806x 0x1005a84#64 0x4a84 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (B + 0x270#64) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) hg hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => H.sp b)
    (fun b => spAligned_of' (by rw [H.sp b, toNat_add_of_q806x _ _ (by omega)]; have := H.al; omega))
    (fun b => by rw [eF]; exact rw0 b 0x210 (by omega))
    (fun b => by rw [eF, nf8]; exact rw0 b 0x218 (by omega))
    (fun b => rfl) (fun b => rfl) ?_
    (by rw [eF, toNat_add_of_q806x _ _ (by simp; omega), toNat_add_of_q806x _ _ (by omega)]; simp)
  rw [eF, nf8]
  have w1 := fun b => ((Wrote.refl_q806x (InRange B 0x270) (s b).mem).then64_q806x ((s b).regs.read 29#5)
    (ins 0x210 8 (by omega)) (rw0 b 0x210 (by omega))).then64_q806x ((s b).regs.read 30#5)
    (ins 0x218 8 (by omega)) (rw0 b 0x218 (by omega))
  have e16 : ∀ o : Nat, o < 0x60 → B + BitVec.ofNat 64 0x210 + BitVec.ofNat 64 o =
      B + BitVec.ofNat 64 (0x210 + o) := fun o _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  -- stp x28, x27, [sp, #0x10]
  refine stepStp_q806x 0x1005a88#64 0x4a88 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 0x10#64)
    (B + BitVec.ofNat 64 0x220) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a84#64 + 4#64 : BitVec 64) = 0x1005a88#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al)
    (fun b => (ea_sp rfl _).trans (by rw [e16 0x10 (by omega)]))
    (fun b => (w1 b).rwN_q806x (rw0 b 0x220 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN_q806x (rw0 b 0x228 (by omega)))
    (fun b => rfl) (fun b => rfl) ?_
  rw [nf8]
  have w2 := fun b => ((w1 b).then64_q806x ((s b).regs.read 28#5) (ins 0x220 8 (by omega))
    (rw0 b 0x220 (by omega))).then64_q806x ((s b).regs.read 27#5) (ins 0x228 8 (by omega))
    (rw0 b 0x228 (by omega))
  -- mov x29, sp
  refine stepA_q806x 0x1005a8c#64 0x4a8c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with
      regs := t.regs.write 29#5 (t.sp + (0x000#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a88#64 + 4#64 : BitVec 64) = 0x1005a8c#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- stp x26, x25, [sp, #0x20]
  refine stepStp_q806x 0x1005a90#64 0x4a90 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 0x20#64)
    (B + BitVec.ofNat 64 0x230) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a88#64 + 4#64 + 4#64 : BitVec 64) = 0x1005a90#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al)
    (fun b => (ea_sp rfl _).trans (by rw [e16 0x20 (by omega)]))
    (fun b => (w2 b).rwN_q806x (rw0 b 0x230 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN_q806x (rw0 b 0x238 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  rw [nf8]
  have w3 := fun b => ((w2 b).then64_q806x ((s b).regs.read 26#5) (ins 0x230 8 (by omega))
    (rw0 b 0x230 (by omega))).then64_q806x ((s b).regs.read 25#5) (ins 0x238 8 (by omega))
    (rw0 b 0x238 (by omega))
  -- stp x24, x23, [sp, #0x30]
  refine stepStp_q806x 0x1005a94#64 0x4a94 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x30#64)
    (B + BitVec.ofNat 64 0x240) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a90#64 + 4#64 : BitVec 64) = 0x1005a94#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al)
    (fun b => (ea_sp rfl _).trans (by rw [e16 0x30 (by omega)]))
    (fun b => (w3 b).rwN_q806x (rw0 b 0x240 (by omega)))
    (fun b => by rw [nf8]; exact (w3 b).rwN_q806x (rw0 b 0x248 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  rw [nf8]
  have w4 := fun b => ((w3 b).then64_q806x ((s b).regs.read 24#5) (ins 0x240 8 (by omega))
    (rw0 b 0x240 (by omega))).then64_q806x ((s b).regs.read 23#5) (ins 0x248 8 (by omega))
    (rw0 b 0x248 (by omega))
  -- stp x22, x21, [sp, #0x40]
  refine stepStp_q806x 0x1005a98#64 0x4a98 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x40#64)
    (B + BitVec.ofNat 64 0x250) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a90#64 + 4#64 + 4#64 : BitVec 64) = 0x1005a98#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al)
    (fun b => (ea_sp rfl _).trans (by rw [e16 0x40 (by omega)]))
    (fun b => (w4 b).rwN_q806x (rw0 b 0x250 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN_q806x (rw0 b 0x258 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  rw [nf8]
  have w5 := fun b => ((w4 b).then64_q806x ((s b).regs.read 22#5) (ins 0x250 8 (by omega))
    (rw0 b 0x250 (by omega))).then64_q806x ((s b).regs.read 21#5) (ins 0x258 8 (by omega))
    (rw0 b 0x258 (by omega))
  -- stp x20, x19, [sp, #0x50]
  refine stepStp_q806x 0x1005a9c#64 0x4a9c (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x50#64)
    (B + BitVec.ofNat 64 0x260) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a98#64 + 4#64 : BitVec 64) = 0x1005a9c#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => al)
    (fun b => (ea_sp rfl _).trans (by rw [e16 0x50 (by omega)]))
    (fun b => (w5 b).rwN_q806x (rw0 b 0x260 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN_q806x (rw0 b 0x268 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  rw [nf8]
  have w6 := fun b => ((w5 b).then64_q806x ((s b).regs.read 20#5) (ins 0x260 8 (by omega))
    (rw0 b 0x260 (by omega))).then64_q806x ((s b).regs.read 19#5) (ins 0x268 8 (by omega))
    (rw0 b 0x268 (by omega))
  -- sub sp, sp, #0x210
  refine stepA_q806x 0x1005aa0#64 0x4aa0 (.addSubImm .W64 .SUB .sp .sp 0x210#12 false)
    (fun _ t => { t with sp := B, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a9c#64 + 4#64 : BitVec 64) = 0x1005aa0#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by show B.toNat ≤ (s b).sp.toNat; rw [H.spn b]; omega)
  · rw [exec_subsp, show (0x210#12).zeroExtend 64 = BitVec.ofNat 64 0x210 from rfl,
      BitVec.add_sub_cancel]
  -- add x8, x2, x2, lsl #1
  refine stepA_q806x 0x1005aa4#64 0x4aa4 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
    (fun _ t => { t with regs := t.regs.write 8#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a9c#64 + 4#64 + 4#64 : BitVec 64) = 0x1005aa4#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
  -- mov x20, x2
  refine stepA_q806x 0x1005aa8#64 0x4aa8 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a9c#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005aa8#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x19, x3
  refine stepA_q806x 0x1005aac#64 0x4aac (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005a9c#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005aac#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x21, x1
  refine stepA_q806x 0x1005ab0#64 0x4ab0 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by
      show (0x1005a9c#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005ab0#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- lsl x24, x8, #3
  refine stepA_q806x 0x1005ab4#64 0x4ab4 (.bitfield .W64 .UBFM (.gpr 24#5) (.gpr 8#5) 61 60)
    (fun _ t => { t with regs := t.regs.write 24#5 (t.regs.read 8#5 <<< 3), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by
      show (0x1005a9c#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005ab4#64
      decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
  refine hcont _ (J.mk0 hH hErr H (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) w6
    (fun b => rfl) (fun b => ?_) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]) rfl)
    ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
    (fun b => by
      show (0x1005a9c#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) =
        0x1005ab8#64
      decide) w6
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [r64w64, read64_write64_same]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact (H.args b).2.2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact (H.args b).2.2.2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact (H.args b).2.2.2.2.2.2.2
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (H.args b).2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [(H.args b).2.2.1, len64]; exact times24 _ (by omega)

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXSum1
/-!
# q798 `EVP_AEAD_CTX_openv`: the iovec length sum (0x1005ab8-0x1005ad8)

```
1005ab8 cbz x2, 1005adc           ; num_iovec == 0
1005abc add x8, x21, #0x10        ; &iovec[0].len
1005ac0 mov x9, #-1               ; SIZE_MAX
1005ac4 mov x10, x24              ; 24 num_iovec
1005ac8 ldr x11, [x8], #0x18
1005acc subs x9, x9, x11
1005ad0 b.lo 1005b60              ; the lengths overflow: TOO_LARGE
1005ad4 subs x10, x10, #0x18
1005ad8 b.ne 1005ac8
```
(ported from `OpenvdSum1`). `GX`: `J` before any call with `RA`. `s1_entry`: from `GX` at
0x1005ab8 either to 0x1005b60 or to 0x1005adc with `sizesValid` of the iovec lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe exec_bcond_t' exec_bcond_f' cond_ccB scr_ne
  exec_subsr' exec_movn' sum_take_succ' los ones_toNat toNat_ofNat_lt sub_toNat)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- `GX` across own steps writing scratch registers (`x8`-`x18`), the flags and `pc` only. -/
theorem GX.scr (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {X X' : Bool → State} (h : GX HInv EInv env p s B X)
    (hg : Good X')
    (hm : ∀ b, (X' b).mem = (X b).mem) (hsp : ∀ b, (X' b).sp = (X b).sp)
    (hos : ∀ b, (X' b).os = (X b).os) (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0)
    (hv : ∀ b, (X' b).vregs = (X b).vregs) (hf : ∀ b, (X' b).fpsr = (X b).fpsr)
    (he : ∀ b, (X' b).exclFails = (X b).exclFails)
    (hr : ∀ b (i : BitVec 5), i.toNat < 8 ∨ 19 ≤ i.toNat →
      (X' b).regs.read i = (X b).regs.read i)
    (hpc : (X' false).pc = (X' true).pc) : GX HInv EInv env p s B X' :=
  ⟨h.j.regs hH hErr H hg hm hsp hos htp hv hf he
    (by rw [hr false _ (by decide), hr true _ (by decide)]; exact h.j.x30 H)
    (fun b => hr b _ (by decide)) hpc, h.ra.congr hr, fun b => by rw [hm b]; exact h.fw b⟩

theorem Hyp.iovLenLt (H : Hyp HInv EInv env p s B) {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).2.2 < 2 ^ 64 := by
  rw [← (H.iov false j hj).2.2, ← readLe_read64]; exact BitVec.isLt _

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

set_option maxHeartbeats 8000000 in
/-- One iteration of the first loop (0x1005ac8). -/
theorem s1_body (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {d m : Nat} (hdm : d + (m + 1) = p.iov.length)
    {X : Bool → State} (hX : L1 HInv EInv env p s B X d m) (hpc : ∀ b, (X b).pc = 0x1005ac8#64)
    (herr : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b60#64) →
      sizesValid (p.iov.map fun v => v.2.2) = false → Reach k s Y Q)
    (hexit : m = 0 → ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005adc#64) →
      ((p.iov.map fun v => v.2.2).take (d + 1)).sum ≤ 2 ^ 64 - 1 → Reach k s Y Q)
    (hnext : ∀ m', m = m' + 1 → ∀ Y, L1 HInv EInv env p s B Y (d + 1) m' →
      (∀ b, (Y b).pc = 0x1005ac8#64) → Reach k s Y Q) :
    Reach k s X Q := by
  have hd : d < p.iov.length := by omega
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have i16 := fun b => J.iov hH H hX.g.j b hd (o := 16) (by omega)
  have hlen := H.iovLenLt hd
  have hdl : d < (p.iov.map fun v => v.2.2).length := by simp; omega
  have hS := sum_take_succ' (p.iov.map fun v => v.2.2) d hdl
  simp only [List.getElem_map] at hS
  -- ldr x11, [x8], #0x18
  refine step 0x1005ac8#64 0x4ac8 (.ldr .W64 .X64 false (.gpr 11#5) (.PostIndex (.gpr 8#5) 0x18#64))
    [.memRead (p.iovAt + BitVec.ofNat 64 (24 * d + 16)) 8]
    (fun _ t => { t with
      regs := (t.regs.write 8#5 (p.iovAt + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (p.iov[d]'hd).2.2),
      pc := 0x1005ac8#64 + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by simp) hX.g.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrpost _ _ _ _ rfl rfl (by rw [hX.r8 b]; exact (i16 b).1), hX.r8 b, (i16 b).2,
      H.iovLen b hd, hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hX.g.j.good b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hX.r8 b]) (i16 b).1
  -- subs x9, x9, x11
  refine stepA_q806x 0x1005acc#64 0x4acc (.addSubShift .W64 .SUBS (.gpr 9#5) (.gpr 9#5) (.gpr 11#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 9#5 - t.regs.read 11#5),
      pstate := (AddWithCarry64 (t.regs.read 9#5) (~~~(t.regs.read 11#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005ac8#64 + 4#64 : BitVec 64) = 0x1005acc#64; decide)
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
  · refine stepA_q806x 0x1005ad0#64 0x4ad0 (.bCond .CC 0x90#64)
      (fun _ t => { t with pc := t.pc + 0x90#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by show (0x1005ac8#64 + 4#64 + 4#64 : BitVec 64) = 0x1005ad0#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hcc b]; exact decide_eq_true c)) ?_
    exact herr _ (hX.g.scr hH hErr H (fun b => hX.g.j.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ 0).2) rfl) (fun b => by
        show (0x1005ac8#64 + 4#64 + 4#64 + 0x90#64 : BitVec 64) = 0x1005b60#64; decide)
      (Q798.Openvd.sv_false (by rw [hS]; unfold sizeMax; omega))
  refine stepA_q806x 0x1005ad0#64 0x4ad0 (.bCond .CC 0x90#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005ac8#64 + 4#64 + 4#64 : BitVec 64) = 0x1005ad0#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_f' _ _ _ (by rw [hcc b]; exact decide_eq_false c)) ?_
  -- subs x10, x10, #0x18
  refine stepA_q806x 0x1005ad4#64 0x4ad4 (.addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 10#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 10#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005ac8#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005ad4#64; decide)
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
    refine stepA_q806x 0x1005ad8#64 0x4ad8 (.bCond .NE 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by
        show (0x1005ac8#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005ad8#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; rfl)) ?_
    refine hexit rfl _ (hX.g.scr hH hErr H (fun b => hX.g.j.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ _).1) rfl) (fun b => by
        show (0x1005ac8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005adc#64
        decide) ?_
    have := v9 false
    omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine stepA_q806x 0x1005ad8#64 0x4ad8 (.bCond .NE 0xfffffffffffffff0#64)
    (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by
      show (0x1005ac8#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005ad8#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp)) ?_
  refine hnext m' rfl _ ⟨hX.g.scr hH hErr H (fun b => hX.g.j.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ _).1) rfl, fun b => ?_, fun b => ?_, fun b => ?_⟩ (fun b => by
        show (0x1005ac8#64 + 4#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64) =
          0x1005ac8#64
        decide)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v8
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v9 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hX.r10 b, show 24 * (m' + 1 + 1) = 24 * (m' + 1) + 24 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

/-- The first loop, by induction on the iovecs left. -/
theorem s1_loop (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B)
    (herr : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b60#64) →
      sizesValid (p.iov.map fun v => v.2.2) = false → Reach k s Y Q)
    (hdone : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005adc#64) →
      sizesValid (p.iov.map fun v => v.2.2) = true → Reach k s Y Q) :
    ∀ m d (X : Bool → State), d + (m + 1) = p.iov.length → L1 HInv EInv env p s B X d m →
      (∀ b, (X b).pc = 0x1005ac8#64) → Reach k s X Q := by
  intro m
  induction m with
  | zero =>
    intro d X hdm hX hpc
    refine s1_body hH hErr H hdm hX hpc herr (fun _ Y hY hpc' hsum => hdone Y hY hpc' ?_)
      (fun m' h => absurd h (by omega))
    have e : d + 1 = (p.iov.map fun v => v.2.2).length := by simp; omega
    rw [e, List.take_length] at hsum
    exact decide_eq_true hsum
  | succ m ih =>
    intro d X hdm hX hpc
    exact s1_body hH hErr H hdm hX hpc herr (fun h => absurd h (by omega))
      (fun m' h Y hY hpc' => by
        have e : m' = m := by omega
        subst e
        exact ih (d + 1) Y (by omega) hY hpc')

set_option maxHeartbeats 4000000 in
/-- 0x1005ab8: the iovec length sum. -/
theorem s1_entry (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : GX HInv EInv env p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005ab8#64) (h2 : ∀ b, (X b).regs.read 2#5 = len64 p.iov.length)
    (herr : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b60#64) →
      sizesValid (p.iov.map fun v => v.2.2) = false → Reach k s Y Q)
    (hdone : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005adc#64) →
      sizesValid (p.iov.map fun v => v.2.2) = true → Reach k s Y Q) :
    Reach k s X Q := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  by_cases hn : p.iov.length = 0
  · refine stepA_q806x 0x1005ab8#64 0x4ab8 (.cbz .W64 false (.gpr 2#5) 0x24#64)
      (fun _ t => { t with pc := t.pc + 0x24#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.j.good hpc
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_cbz_z' _ _ _ rfl (by rw [h2 b, hn]; rfl)) ?_
    refine hdone _ (hG.scr hH hErr H (fun b => hG.j.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b i _ => rfl) (by simp only [hpc]))
      (fun b => by show (X b).pc + 0x24#64 = _; rw [hpc b]; rfl) ?_
    have e : p.iov = [] := List.eq_nil_of_length_eq_zero hn
    rw [e]; decide
  have hne : len64 p.iov.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hn this
  refine stepA_q806x 0x1005ab8#64 0x4ab8 (.cbz .W64 false (.gpr 2#5) 0x24#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz _ _ _ rfl (by rw [h2 b]; exact hne)) ?_
  -- add x8, x23, #0x10
  refine stepA_q806x 0x1005abc#64 0x4abc (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 21#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 21#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x9, #-1
  refine stepA_q806x 0x1005ac0#64 0x4ac0 (.moveWide .W64 .MOVN (.gpr 9#5) 0x0000#16 0)
    (fun _ t => { t with regs := t.regs.write 9#5 (~~~((0x0000#16).zeroExtend 64)),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movn' _ _ _ rfl) ?_
  -- mov x10, x24
  refine stepA_q806x 0x1005ac4#64 0x4ac4 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 24#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 10#5 (t.regs.read 24#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  obtain ⟨m, hm⟩ : ∃ m, p.iov.length = m + 1 := ⟨p.iov.length - 1, by omega⟩
  refine s1_loop hH hErr H herr hdone m 0 _ (by omega) ⟨hG.scr hH hErr H (fun b => hG.j.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i hi => ?_) (by simp only [hpc]), fun b => ?_, fun b => ?_, fun b => ?_⟩
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
  · obtain ⟨n8, n9, n10, -, -, -⟩ := los hi
    simp only [rd_write_q806x, n8, n9, n10, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.ra.r21 b]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [ones_toNat]; simp
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.ra.r24 b, hm]

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXSum2
/-!
# q798 `EVP_AEAD_CTX_openv`: the AD length sum (0x1005adc-0x1005afc)

```
1005adc cbz x7, 1005b00
1005ae0 lsl x8, x7, #4
1005ae4 add x9, x6, #0x8          ; &aadvec[0].len
1005ae8 mov x10, #-1
1005aec ldr x11, [x9], #0x10
1005af0 subs x10, x10, x11
1005af4 b.lo 1005b60              ; TOO_LARGE
1005af8 subs x8, x8, #0x10
1005afc b.ne 1005aec
```
(ported from `OpenvdSum2`, registers shifted down by one). `s2_entry`: from `GX` at 0x1005adc to
0x1005b60, or to 0x1005b00 with `sizesValid` of the AD lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe exec_bcond_t' exec_bcond_f' cond_ccB scr_ne
  exec_subsr' exec_movn' sum_take_succ' los ones_toNat toNat_ofNat_lt sub_toNat exec_lsl4 times16
  ne_flag16 chk_reg ea_reg)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

theorem Hyp.advLenLt (H : Hyp HInv EInv env p s B) {j : Nat} (hj : j < p.adv.length) :
    (p.adv[j]'hj).2 < 2 ^ 64 := by
  rw [← (H.adv false j hj).2, ← readLe_read64]; exact BitVec.isLt _

theorem Hyp.advLen (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.adv.length) :
    (s b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + 8)) = BitVec.ofNat 64 (p.adv[j]'hj).2 :=
  read64_of_readLe (H.adv b j hj).2

/-- The AD array after inner calls: readable, as at entry. -/
theorem J.adv (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {j o : Nat} (hj : j < p.adv.length)
    (ho : o + 8 ≤ 16) :
    (T b).mem.canRead (p.advAt + BitVec.ofNat 64 (16 * j + o)) 8 = true ∧
    (T b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + o)) =
      (s b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + o)) := by
  have hl : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_adv)
  have hin : ∀ i, i < 8 → InBuf (p.advAt, 16 * p.adv.length)
      (p.advAt + BitVec.ofNat 64 (16 * j + o) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InBuf InRange; dsimp only
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  exact ⟨canRead_r (fun i hi => (hT.arr hH H b mem_arr_adv (hin i hi)).2),
    read64_congr (P := InBuf (p.advAt, 16 * p.adv.length))
      (fun a ha => (hT.arr hH H b mem_arr_adv ha).1) _ hin⟩

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

set_option maxHeartbeats 8000000 in
/-- One iteration of the second loop (0x1005aec). -/
theorem s2_body (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {d m : Nat} (hdm : d + (m + 1) = p.adv.length)
    {X : Bool → State} (hX : L2 HInv EInv env p s B X d m) (hpc : ∀ b, (X b).pc = 0x1005aec#64)
    (herr : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b60#64) →
      sizesValid (p.adv.map Prod.snd) = false → Reach k s Y Q)
    (hexit : m = 0 → ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b00#64) →
      (∀ b, (Y b).regs.read 7#5 = len64 p.adv.length) →
      ((p.adv.map Prod.snd).take (d + 1)).sum ≤ 2 ^ 64 - 1 → Reach k s Y Q)
    (hnext : ∀ m', m = m' + 1 → ∀ Y, L2 HInv EInv env p s B Y (d + 1) m' →
      (∀ b, (Y b).pc = 0x1005aec#64) → Reach k s Y Q) :
    Reach k s X Q := by
  have hd : d < p.adv.length := by omega
  have hl : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_adv)
  have i8 := fun b => J.adv hH H hX.g.j b hd (o := 8) (by omega)
  have hlen := H.advLenLt hd
  have hdl : d < (p.adv.map Prod.snd).length := by simp; omega
  have hS := sum_take_succ' (p.adv.map Prod.snd) d hdl
  simp only [List.getElem_map] at hS
  -- ldr x13, [x11], #0x10
  refine step 0x1005aec#64 0x4aec (.ldr .W64 .X64 false (.gpr 11#5) (.PostIndex (.gpr 9#5) 0x10#64))
    [.memRead (p.advAt + BitVec.ofNat 64 (16 * d + 8)) 8]
    (fun _ t => { t with
      regs := (t.regs.write 9#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 11#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2),
      pc := 0x1005aec#64 + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by simp) hX.g.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrpost _ _ _ _ rfl rfl (by rw [hX.r11 b]; exact (i8 b).1), hX.r11 b, (i8 b).2,
      H.advLen b hd, hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hX.g.j.good b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hX.r11 b]) (i8 b).1
  -- subs x12, x12, x13
  refine stepA_q806x 0x1005af0#64 0x4af0 (.addSubShift .W64 .SUBS (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 10#5 - t.regs.read 11#5),
      pstate := (AddWithCarry64 (t.regs.read 10#5) (~~~(t.regs.read 11#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005aec#64 + 4#64 : BitVec 64) = 0x1005af0#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsr' _ _ _ _ rfl rfl rfl) ?_
  have hcc : ∀ b, ConditionHolds .CC (AddWithCarry64
      ((((X b).regs.write 9#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 11#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).read 10#5)
      (~~~((((X b).regs.write 9#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 11#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).read 11#5)) true).snd =
      decide (2 ^ 64 - 1 < ((p.adv.map Prod.snd).take d).sum + (p.adv[d]'hd).2) := by
    intro b
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [cond_ccB, toNat_ofNat_lt hlen]
    have := hX.r12 b
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have sc : ∀ b (i : BitVec 5), i.toNat < 8 ∨ 19 ≤ i.toNat → ∀ (v w u z : BitVec 64),
      (((((X b).regs.write 9#5 v).write 11#5 w).write 10#5 u).write 8#5 z).read i =
        (X b).regs.read i ∧
      ((((X b).regs.write 9#5 v).write 11#5 w).write 10#5 u).read i = (X b).regs.read i := by
    intro b i hi v w u z
    obtain ⟨n8, n9, n10, n11, -, -⟩ := los hi
    simp only [rd_write_q806x, n8, n9, n10, n11, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  by_cases c : 2 ^ 64 - 1 < ((p.adv.map Prod.snd).take d).sum + (p.adv[d]'hd).2
  · refine stepA_q806x 0x1005af4#64 0x4af4 (.bCond .CC 0x6c#64)
      (fun _ t => { t with pc := t.pc + 0x6c#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by show (0x1005aec#64 + 4#64 + 4#64 : BitVec 64) = 0x1005af4#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hcc b]; exact decide_eq_true c)) ?_
    exact herr _ (hX.g.scr hH hErr H (fun b => hX.g.j.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ 0).2) rfl) (fun b => by
        show (0x1005aec#64 + 4#64 + 4#64 + 0x6c#64 : BitVec 64) = 0x1005b60#64; decide)
      (Q798.Openvd.sv_false (by rw [hS]; unfold sizeMax; omega))
  refine stepA_q806x 0x1005af4#64 0x4af4 (.bCond .CC 0x6c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005aec#64 + 4#64 + 4#64 : BitVec 64) = 0x1005af4#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_f' _ _ _ (by rw [hcc b]; exact decide_eq_false c)) ?_
  -- subs x10, x10, #0x10
  refine stepA_q806x 0x1005af8#64 0x4af8 (.addSubImm .W64 .SUBS (.gpr 8#5) (.gpr 8#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 8#5 - (0x010#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~((0x010#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005aec#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005af8#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .NE (AddWithCarry64
      ((((((X b).regs.write 9#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 11#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).write 10#5
        ((((X b).regs.write 9#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 11#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).read 10#5 -
        (((X b).regs.write 9#5 (p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64)).write 11#5
        (BitVec.ofNat 64 (p.adv[d]'hd).2)).read 11#5))).read 8#5)
      (~~~((0x010#12).zeroExtend 64)) true).snd = decide (m ≠ 0) := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hX.r10 b]; exact ne_flag16 m (by omega)
  have v11 : p.advAt + BitVec.ofNat 64 (16 * d + 8) + 0x10#64 =
      p.advAt + BitVec.ofNat 64 (16 * (d + 1) + 8) := by
    rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 * d + 8 + 16 = 16 * (d + 1) + 8 by omega]
  have v12 : ∀ b, ((X b).regs.read 10#5 - BitVec.ofNat 64 (p.adv[d]'hd).2).toNat +
      ((p.adv.map Prod.snd).take (d + 1)).sum = 2 ^ 64 - 1 := fun b => by
    have := hX.r12 b
    rw [sub_toNat (by rw [toNat_ofNat_lt hlen]; omega), toNat_ofNat_lt hlen, hS]
    omega
  by_cases hm : m = 0
  · subst hm
    refine stepA_q806x 0x1005afc#64 0x4afc (.bCond .NE 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by
        show (0x1005aec#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005afc#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; rfl)) ?_
    refine hexit rfl _ (hX.g.scr hH hErr H (fun b => hX.g.j.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ _).1) rfl) (fun b => by
        show (0x1005aec#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b00#64
        decide) (fun b => ?_) ?_
    · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r9 b
    · have := v12 false
      omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine stepA_q806x 0x1005afc#64 0x4afc (.bCond .NE 0xfffffffffffffff0#64)
    (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by
      show (0x1005aec#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005afc#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp)) ?_
  refine hnext m' rfl _ ⟨hX.g.scr hH hErr H (fun b => hX.g.j.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ _ _).1) rfl, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_⟩ (fun b => by
        show (0x1005aec#64 + 4#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64) =
          0x1005aec#64
        decide)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r9 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v11
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v12 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hX.r10 b, show 16 * (m' + 1 + 1) = 16 * (m' + 1) + 16 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

/-- The second loop, by induction on the AD entries left. -/
theorem s2_loop (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B)
    (herr : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b60#64) →
      sizesValid (p.adv.map Prod.snd) = false → Reach k s Y Q)
    (hdone : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b00#64) →
      (∀ b, (Y b).regs.read 7#5 = len64 p.adv.length) →
      sizesValid (p.adv.map Prod.snd) = true → Reach k s Y Q) :
    ∀ m d (X : Bool → State), d + (m + 1) = p.adv.length → L2 HInv EInv env p s B X d m →
      (∀ b, (X b).pc = 0x1005aec#64) → Reach k s X Q := by
  intro m
  induction m with
  | zero =>
    intro d X hdm hX hpc
    refine s2_body hH hErr H hdm hX hpc herr (fun _ Y hY hpc' h9 hsum => hdone Y hY hpc' h9 ?_)
      (fun m' h => absurd h (by omega))
    have e : d + 1 = (p.adv.map Prod.snd).length := by simp; omega
    rw [e, List.take_length] at hsum
    exact decide_eq_true hsum
  | succ m ih =>
    intro d X hdm hX hpc
    exact s2_body hH hErr H hdm hX hpc herr (fun h => absurd h (by omega))
      (fun m' h Y hY hpc' => by
        have e : m' = m := by omega
        subst e
        exact ih (d + 1) Y (by omega) hY hpc')

set_option maxHeartbeats 4000000 in
/-- 0x1005adc: the AD length sum. -/
theorem s2_entry (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : GX HInv EInv env p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005adc#64)
    (herr : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b60#64) →
      sizesValid (p.adv.map Prod.snd) = false → Reach k s Y Q)
    (hdone : ∀ Y, GX HInv EInv env p s B Y → (∀ b, (Y b).pc = 0x1005b00#64) →
      (∀ b, (Y b).regs.read 7#5 = len64 p.adv.length) →
      sizesValid (p.adv.map Prod.snd) = true → Reach k s Y Q) :
    Reach k s X Q := by
  have hl : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_adv)
  have h48 := H.h48
  by_cases hn : p.adv.length = 0
  · refine stepA_q806x 0x1005adc#64 0x4adc (.cbz .W64 false (.gpr 7#5) 0x24#64)
      (fun _ t => { t with pc := t.pc + 0x24#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
      hpc (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_cbz_z' _ _ _ rfl (by rw [hG.ra.r7 b, hn]; rfl)) ?_
    refine hdone _ (hG.scr hH hErr H (fun b => hG.j.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => rfl) (by simp only [hpc]))
      (fun b => by show (X b).pc + 0x24#64 = _; rw [hpc b]; rfl) (fun b => hG.ra.r7 b) ?_
    have e : p.adv = [] := List.eq_nil_of_length_eq_zero hn
    rw [e]; decide
  have hne : len64 p.adv.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hn this
  refine stepA_q806x 0x1005adc#64 0x4adc (.cbz .W64 false (.gpr 7#5) 0x24#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz _ _ _ rfl (by rw [hG.ra.r7 b]; exact hne)) ?_
  -- lsl x8, x7, #4
  refine stepA_q806x 0x1005ae0#64 0x4ae0 (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 7#5) 60 59)
    (fun _ t => { t with regs := t.regs.write 8#5 (t.regs.read 7#5 <<< 4), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_lsl4 _ _ _ rfl rfl) ?_
  -- add x9, x6, #0x8
  refine stepA_q806x 0x1005ae4#64 0x4ae4 (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 6#5) 0x008#12 false)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 6#5 + (0x008#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x10, #-1
  refine stepA_q806x 0x1005ae8#64 0x4ae8 (.moveWide .W64 .MOVN (.gpr 10#5) 0x0000#16 0)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (~~~((0x0000#16).zeroExtend 64)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movn' _ _ _ rfl) ?_
  obtain ⟨m, hm⟩ : ∃ m, p.adv.length = m + 1 := ⟨p.adv.length - 1, by omega⟩
  refine s2_loop hH hErr H herr hdone m 0 _ (by omega) ⟨hG.scr hH hErr H (fun b => hG.j.good b)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl) (fun b i hi => ?_) (by simp only [hpc]), fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_⟩
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
  · obtain ⟨n8, n9, n10, -, -, -⟩ := los hi
    simp only [rd_write_q806x, n8, n9, n10, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hG.ra.r7 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.ra.r6 b]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [ones_toNat]; simp
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.ra.r7 b, len64, times16 _ (by omega), hm]

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXAlias
/-!
# q798 `EVP_AEAD_CTX_openv`: the in-place check over the iovecs (0x1005b00-0x1005b40)

```
1005b00 cbz x20, 1005bd8          ; num_iovec == 0
1005b04 add x8, x21, #0x10        ; &iovec[0].len
1005b08 mov x9, x20
1005b0c b 1005b1c
1005b10 subs x9, x9, #1           ; latch
1005b14 add x8, x8, #0x18
1005b18 b.eq 1005bd8
1005b1c ldp x11, x10, [x8, #-0x10]    ; out, in
1005b20 cmp x10, x11
1005b24 b.eq 1005b10              ; in place
1005b28 ldr x12, [x8]             ; len
1005b2c add x13, x12, x10
1005b30 cmp x13, x11
1005b34 b.ls 1005b10              ; in + len <= out
1005b38 add x11, x12, x11
1005b3c cmp x11, x10
1005b40 b.ls 1005b10              ; out + len <= in
1005b44 ...                       ; never: ApiPre's aliasing clause
```
(ported from `OpenvdAlias`, registers shifted down by one). `al_entry`: from `GX` at 0x1005b00 to
`GX` at 0x1005bd8.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64
  read64_of_readLe chk_sp ea_sp ea_reg chk_reg lowEq_mono read8_write64_cong inImage_of_writable envOk_kept lo_ne eq_flag exec_bcond_t' exec_bcond_f' cond_eqB cond_lsB
  toNat_lenAdd scr_ne)

theorem mid_ne {i : BitVec 5} (h : i.toNat < 10 ∨ 19 ≤ i.toNat) {d : BitVec 5}
    (h1 : 10 ≤ d.toNat) (h2 : d.toNat < 19) : i ≠ d := by
  rintro rfl; omega

theorem mids {i : BitVec 5} (hi : i.toNat < 10 ∨ 19 ≤ i.toNat) :
    i ≠ 10#5 ∧ i ≠ 11#5 ∧ i ≠ 12#5 ∧ i ≠ 13#5 :=
  ⟨mid_ne hi (by decide) (by decide), mid_ne hi (by decide) (by decide),
    mid_ne hi (by decide) (by decide), mid_ne hi (by decide) (by decide)⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- ApiPre's aliasing clause for an iovec: in place, or the two spans apart. -/
theorem Hyp.iovAlias (H : Hyp HInv EInv env p s B) {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).2.1 = (p.iov[j]'hj).1 ∨
    (p.iov[j]'hj).2.1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).1.toNat ∨
    (p.iov[j]'hj).1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).2.1.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  have hj1 : j < (openvShapeL p).outs.length := by simp [openvShapeL, openvShape]; omega
  have hk1 : (p.adv.length + j) + 1 < (openvShapeL p).ins.length := by simp [openvShapeL, openvShape]; omega
  have e1 : (openvShapeL p).outs[j]'hj1 = (p.iov[j]'hj).outBuf := by
    simp [openvShapeL, openvShape]
  have e2 : (openvShapeL p).ins[(p.adv.length + j) + 1]'hk1 = (p.iov[j]'hj).inBuf := by
    simp [openvShapeL, openvShape, List.getElem_append_right]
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

theorem L3.scr (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {X X' : Bool → State} {j m : Nat}
    (h : L3 HInv EInv env p s B X j m) (hg : Good X')
    (hm : ∀ b, (X' b).mem = (X b).mem) (hsp : ∀ b, (X' b).sp = (X b).sp)
    (hos : ∀ b, (X' b).os = (X b).os) (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0)
    (hv : ∀ b, (X' b).vregs = (X b).vregs) (hf : ∀ b, (X' b).fpsr = (X b).fpsr)
    (he : ∀ b, (X' b).exclFails = (X b).exclFails)
    (hr : ∀ b (i : BitVec 5), i.toNat < 10 ∨ 19 ≤ i.toNat →
      (X' b).regs.read i = (X b).regs.read i)
    (hpc : (X' false).pc = (X' true).pc) : L3 HInv EInv env p s B X' j m :=
  ⟨h.g.scr hH hErr H hg hm hsp hos htp hv hf he (fun b i hi => hr b i (by omega)) hpc,
    fun b => (hr b _ (Or.inl (by decide))).trans (h.r8 b),
    fun b => (hr b _ (Or.inl (by decide))).trans (h.r10 b),
    fun b => (hr b _ (Or.inl (by decide))).trans (h.r11 b)⟩

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

set_option maxHeartbeats 4000000 in
/-- 0x10059f0: load `out`, `in`; in place goes to the latch. -/
theorem al_head (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {j m : Nat} (hjm : j + (m + 1) = p.iov.length)
    {X : Bool → State} (hX : L3 HInv EInv env p s B X j m) (hpc : ∀ b, (X b).pc = 0x1005b1c#64)
    (hL : ∀ X', L3 HInv EInv env p s B X' j m → (∀ b, (X' b).pc = 0x1005b10#64) → Reach k s X' Q)
    (hK : (p.iov[j]'(by omega)).2.1 ≠ (p.iov[j]'(by omega)).1 → ∀ X', L3 HInv EInv env p s B X' j m →
      (∀ b, (X' b).pc = 0x1005b28#64) →
      (∀ b, (X' b).regs.read 10#5 = (p.iov[j]'(by omega)).2.1) →
      (∀ b, (X' b).regs.read 11#5 = (p.iov[j]'(by omega)).1) → Reach k s X' Q) :
    Reach k s X Q := by
  have hj : j < p.iov.length := by omega
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have ea0 : ∀ b, (X b).regs.read 8#5 + 0xfffffffffffffff0#64 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 0) := fun b => by
    rw [hX.r10 b, BitVec.add_assoc, show 24 * j + 16 = (24 * j + 0) + 16 from rfl,
      BitVec.ofNat_add, BitVec.add_assoc,
      show (BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 : BitVec 64) = 0#64 by decide,
      BitVec.add_zero]
  have ea8 : p.iovAt + BitVec.ofNat 64 (24 * j + 0) + 8#64 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have i0 := fun b => J.iov hH H hX.g.j b hj (o := 0) (by omega)
  have i8 := fun b => J.iov hH H hX.g.j b hj (o := 8) (by omega)
  -- ldp x13, x12, [x10, #-0x10]
  refine stepLdpR 0x1005b1c#64 0x4b1c 11#5 10#5 (.Offset (.gpr 8#5) 0xfffffffffffffff0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 0)) (fun _ => (p.iov[j]'hj).1)
    (fun _ => (p.iov[j]'hj).2.1) (by rfl) rfl (by omega) (by omega) rfl rfl hX.g.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), ea0 b]) (fun b => (i0 b).1)
    (fun b => by rw [ea8]; exact (i8 b).1)
    (fun b => by rw [(i0 b).2, H.iovOut b hj])
    (fun b => by rw [ea8, (i8 b).2, H.iovIn b hj]) ?_
  -- cmp x12, x13
  refine stepA_q806x 0x1005b20#64 0x4b20 (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 11#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 10#5) (~~~(t.regs.read 11#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005b1c#64 + 4#64 : BitVec 64) = 0x1005b20#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .EQ (AddWithCarry64
      ((((X b).regs.write 11#5 (p.iov[j]'hj).1).write 10#5 (p.iov[j]'hj).2.1).read 10#5)
      (~~~((((X b).regs.write 11#5 (p.iov[j]'hj).1).write 10#5 (p.iov[j]'hj).2.1).read 11#5))
      true).snd = decide ((p.iov[j]'hj).2.1 = (p.iov[j]'hj).1) := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact cond_eqB _ _
  have hsc : ∀ (X' : Bool → State), (∀ b, X' b = { X b with
      regs := ((X b).regs.write 11#5 (p.iov[j]'hj).1).write 10#5 (p.iov[j]'hj).2.1,
      pstate := (AddWithCarry64
        ((((X b).regs.write 11#5 (p.iov[j]'hj).1).write 10#5 (p.iov[j]'hj).2.1).read 10#5)
        (~~~((((X b).regs.write 11#5 (p.iov[j]'hj).1).write 10#5 (p.iov[j]'hj).2.1).read 11#5))
        true).snd,
      pc := (X' b).pc }) → (X' false).pc = (X' true).pc → L3 HInv EInv env p s B X' j m := by
    intro X' e hpc'
    refine hX.scr hH hErr H (fun b => by rw [e b]; exact hX.g.j.good b) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b i hi => ?_) hpc'
    rw [e b]
    exact (rd_ne _ _ _ _ (mid_ne hi (by decide) (by decide))).trans
      (rd_ne _ _ _ _ (mid_ne hi (by decide) (by decide)))
  by_cases heq : (p.iov[j]'hj).2.1 = (p.iov[j]'hj).1
  · refine stepA_q806x 0x1005b24#64 0x4b24 (.bCond .EQ 0xffffffffffffffec#64)
      (fun _ t => { t with pc := t.pc + 0xffffffffffffffec#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by show (0x1005b1c#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b24#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp [heq])) ?_
    exact hL _ (hsc _ (fun b => rfl) rfl) (fun b => by
      show (0x1005b1c#64 + 4#64 + 4#64 + 0xffffffffffffffec#64 : BitVec 64) = 0x1005b10#64; decide)
  · refine stepA_q806x 0x1005b24#64 0x4b24 (.bCond .EQ 0xffffffffffffffec#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by show (0x1005b1c#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b24#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; simp [heq])) ?_
    exact hK heq _ (hsc _ (fun b => rfl) rfl) (fun b => by
      show (0x1005b1c#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b28#64; decide)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])


set_option maxHeartbeats 4000000 in
/-- 0x10059fc: not in place, so `in + len ≤ out` or `out + len ≤ in` (ApiPre): the latch. -/
theorem al_body (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {j m : Nat} (hjm : j + (m + 1) = p.iov.length)
    {X : Bool → State} (hX : L3 HInv EInv env p s B X j m) (hpc : ∀ b, (X b).pc = 0x1005b28#64)
    (hne : (p.iov[j]'(by omega)).2.1 ≠ (p.iov[j]'(by omega)).1)
    (h12 : ∀ b, (X b).regs.read 10#5 = (p.iov[j]'(by omega)).2.1)
    (h13 : ∀ b, (X b).regs.read 11#5 = (p.iov[j]'(by omega)).1)
    (hL : ∀ X', L3 HInv EInv env p s B X' j m → (∀ b, (X' b).pc = 0x1005b10#64) → Reach k s X' Q) :
    Reach k s X Q := by
  have hj : j < p.iov.length := by omega
  have i16 := fun b => J.iov hH H hX.g.j b hj (o := 16) (by omega)
  have lo := H.lt48 (mem_all_of_outs (mem_outs_iov hj))
  have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
  simp only [Iovec.outBuf, Iovec.inBuf] at lo li
  have hal := H.iovAlias hj
  -- ldr x14, [x10]
  refine stepLdrR 0x1005b28#64 0x4b28 .W64 .X64 12#5 (.Offset (.gpr 8#5) 0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2)
    (by rfl) rfl (by omega) (by omega) rfl hX.g.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), hX.r10 b, BitVec.add_zero]) (fun b => (i16 b).1)
    (fun b => by simp only [ldVal, Mem.readSized]; rw [(i16 b).2, H.iovLen b hj]) ?_
  -- add x15, x14, x12
  refine stepA_q806x 0x1005b2c#64 0x4b2c (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 12#5) (.gpr 10#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 13#5 (t.regs.read 12#5 + t.regs.read 10#5),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005b28#64 + 4#64 : BitVec 64) = 0x1005b2c#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- cmp x15, x13
  refine stepA_q806x 0x1005b30#64 0x4b30 (.addSubShift .W64 .SUBS .xzr (.gpr 13#5) (.gpr 11#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 13#5) (~~~(t.regs.read 11#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005b28#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b30#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  have sc : ∀ b (i : BitVec 5), i.toNat < 10 ∨ 19 ≤ i.toNat → ∀ (v w u : BitVec 64),
      ((((X b).regs.write 12#5 v).write 13#5 w).write 11#5 u).read i = (X b).regs.read i ∧
      (((X b).regs.write 12#5 v).write 13#5 w).read i = (X b).regs.read i := by
    intro b i hi v w u
    obtain ⟨n12, n13, n14, n15⟩ := mids hi
    simp only [rd_write_q806x, n13, n14, n15, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  by_cases c1 : (p.iov[j]'hj).2.1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).1.toNat
  · refine stepA_q806x 0x1005b34#64 0x4b34 (.bCond .LS 0xffffffffffffffdc#64)
      (fun _ t => { t with pc := t.pc + 0xffffffffffffffdc#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by show (0x1005b28#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b34#64; decide)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by
        simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
        rw [h12 b, h13 b, cond_lsB, toNat_lenAdd _ _ (by omega)]
        exact decide_eq_true c1)) ?_
    exact hL _ (hX.scr hH hErr H (fun b => hX.g.j.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i hi => (sc b i hi _ _ 0).2) rfl) (fun b => by
        show (0x1005b28#64 + 4#64 + 4#64 + 4#64 + 0xffffffffffffffdc#64 : BitVec 64) =
          0x1005b10#64; decide)
  have c2 : (p.iov[j]'hj).1.toNat + (p.iov[j]'hj).2.2 ≤ (p.iov[j]'hj).2.1.toNat := by
    rcases hal with h | h | h
    · exact absurd h hne
    · exact absurd h c1
    · exact h
  refine stepA_q806x 0x1005b34#64 0x4b34 (.bCond .LS 0xffffffffffffffdc#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005b28#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b34#64; decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_f' _ _ _ (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      rw [h12 b, h13 b, cond_lsB, toNat_lenAdd _ _ (by omega)]
      exact decide_eq_false c1)) ?_
  -- add x13, x14, x13
  refine stepA_q806x 0x1005b38#64 0x4b38 (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 11#5 (t.regs.read 12#5 + t.regs.read 11#5),
                         pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (0x1005b28#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b38#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- cmp x13, x12
  refine stepA_q806x 0x1005b3c#64 0x4b3c (.addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 10#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 11#5) (~~~(t.regs.read 10#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by
      show (0x1005b28#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b3c#64; decide)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005b40#64 0x4b40 (.bCond .LS 0xffffffffffffffd0#64)
    (fun _ t => { t with pc := t.pc + 0xffffffffffffffd0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by
      show (0x1005b28#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005b40#64
      decide)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_t' _ _ _ (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      rw [h12 b, h13 b, cond_lsB, toNat_lenAdd _ _ (by omega)]
      exact decide_eq_true c2)) ?_
  exact hL _ (hX.scr hH hErr H (fun b => hX.g.j.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i hi => (sc b i hi _ _ _).1) rfl) (fun b => by
      show (0x1005b28#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 0xffffffffffffffd0#64 :
        BitVec 64) = 0x1005b10#64
      decide)

set_option maxHeartbeats 4000000 in
/-- 0x10059e4: the latch; out to the method call after the last iovec. -/
theorem al_latch (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {j m : Nat} (hjm : j + (m + 1) = p.iov.length)
    {X : Bool → State} (hX : L3 HInv EInv env p s B X j m) (hpc : ∀ b, (X b).pc = 0x1005b10#64)
    (hexit : m = 0 → ∀ X', GX HInv EInv env p s B X' → (∀ b, (X' b).pc = 0x1005bd8#64) →
      (∀ b, (X' b).regs.read 7#5 = len64 p.adv.length) → Reach k s X' Q)
    (hnext : ∀ m', m = m' + 1 → ∀ X', L3 HInv EInv env p s B X' (j + 1) m' →
      (∀ b, (X' b).pc = 0x1005b1c#64) → Reach k s X' Q) :
    Reach k s X Q := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  -- subs x11, x11, #1
  refine stepA_q806x 0x1005b10#64 0x4b10 (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 0x001#12 false)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 9#5 - (0x001#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 9#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hX.g.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x10, x10, #0x18
  refine stepA_q806x 0x1005b14#64 0x4b14 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 8#5 + (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .EQ (AddWithCarry64 ((X b).regs.read 9#5)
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
  have v11 : ∀ b, (X b).regs.read 9#5 - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 m :=
    fun b => by
      rw [hX.r11 b, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
  have v10 : ∀ b, (X b).regs.read 8#5 + (0x018#12).zeroExtend 64 =
      p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16) := fun b => by
    rw [hX.r10 b, BitVec.add_assoc, show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, show 24 * j + 16 + 24 = 24 * (j + 1) + 16 by omega]
  have hG : ∀ X' : Bool → State, (∀ b, X' b = { X b with
      regs := ((X b).regs.write 9#5 ((X b).regs.read 9#5 - (0x001#12).zeroExtend 64)).write
        8#5 (((X b).regs.write 9#5 ((X b).regs.read 9#5 - (0x001#12).zeroExtend 64)).read
          8#5 + (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 ((X b).regs.read 9#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
      pc := (X' b).pc }) → (X' false).pc = (X' true).pc → GX HInv EInv env p s B X' ∧ (∀ b, (X' b).regs.read 7#5 = len64 p.adv.length) ∧
        (∀ b, (X' b).regs.read 8#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) ∧
        (∀ b, (X' b).regs.read 9#5 = BitVec.ofNat 64 m) := by
    intro X' e hpc'
    refine ⟨hX.g.scr hH hErr H (fun b => by rw [e b]; exact hX.g.j.good b) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b i hi => ?_) hpc', fun b => ?_, fun b => ?_,
      fun b => ?_⟩
    · rw [e b]
      have n10 := scr_ne hi (d := 8#5) (by decide) (by decide)
      have n11 := scr_ne hi (d := 9#5) (by decide) (by decide)
      simp only [rd_write_q806x, n10, n11, ↓reduceIte]
    · rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hX.r8 b
    · rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v10 b
    · rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v11 b
  by_cases hm : m = 0
  · refine stepA_q806x 0x1005b18#64 0x4b18 (.bCond .EQ 0xc0#64)
      (fun _ t => { t with pc := t.pc + 0xc0#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (X b).pc + 4#64 + 4#64 + 0xc0#64 = 0x1005bd8#64 := fun b => by
      rw [hpc b]; rfl
    exact hexit hm _ (hG _ (fun b => rfl) (by simp only [hpc])).1 ep (hG _ (fun b => rfl) (by simp only [hpc])).2.1
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine stepA_q806x 0x1005b18#64 0x4b18 (.bCond .EQ 0xc0#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hX.g.j.good b)
      (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (X b).pc + 4#64 + 4#64 + 4#64 = 0x1005b1c#64 := fun b => by
      rw [hpc b]; rfl
    refine hnext m' rfl _ ?_ ep
    exact ⟨(hG _ (fun b => rfl) (by simp only [hpc])).1, (hG _ (fun b => rfl) (by simp only [hpc])).2.1, (hG _ (fun b => rfl) (by simp only [hpc])).2.2.1,
      (hG _ (fun b => rfl) (by simp only [hpc])).2.2.2⟩

/-- The in-place loop, by induction on the iovecs left. -/
theorem al_loop (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B)
    (hexit : ∀ X', GX HInv EInv env p s B X' → (∀ b, (X' b).pc = 0x1005bd8#64) →
      (∀ b, (X' b).regs.read 7#5 = len64 p.adv.length) → Reach k s X' Q) :
    ∀ m j (X : Bool → State), j + (m + 1) = p.iov.length → L3 HInv EInv env p s B X j m →
      (∀ b, (X b).pc = 0x1005b1c#64) → Reach k s X Q := by
  intro m
  induction m with
  | zero =>
    intro j X hjm hX hpc
    have hL : ∀ X', L3 HInv EInv env p s B X' j 0 → (∀ b, (X' b).pc = 0x1005b10#64) → Reach k s X' Q :=
      fun X' hX' hpc' => al_latch hH hErr H hjm hX' hpc' (fun _ => hexit)
        (fun m' h => absurd h (by omega))
    exact al_head hH hErr H hjm hX hpc hL
      (fun hne X' hX' hpc' h12 h13 => al_body hH hErr H hjm hX' hpc' hne h12 h13 hL)
  | succ m ih =>
    intro j X hjm hX hpc
    have hL : ∀ X', L3 HInv EInv env p s B X' j (m + 1) → (∀ b, (X' b).pc = 0x1005b10#64) →
        Reach k s X' Q :=
      fun X' hX' hpc' => al_latch hH hErr H hjm hX' hpc' (fun h => absurd h (by omega))
        (fun m' h X'' hX'' hpc'' => by
          have e : m' = m := by omega
          subst e
          exact ih (j + 1) X'' (by omega) hX'' hpc'')
    exact al_head hH hErr H hjm hX hpc hL
      (fun hne X' hX' hpc' h12 h13 => al_body hH hErr H hjm hX' hpc' hne h12 h13 hL)

set_option maxHeartbeats 4000000 in
/-- 0x10059d4: the in-place check over the iovecs, then the method call. -/
theorem al_entry (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : GX HInv EInv env p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005b00#64)
    (hexit : ∀ X', GX HInv EInv env p s B X' → (∀ b, (X' b).pc = 0x1005bd8#64) →
      (∀ b, (X' b).regs.read 7#5 = len64 p.adv.length) → Reach k s X' Q) :
    Reach k s X Q := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have h8 := hG.ra.r7
  by_cases hn : p.iov.length = 0
  · refine stepA_q806x 0x1005b00#64 0x4b00 (.cbz .W64 false (.gpr 20#5) 0xd8#64)
      (fun _ t => { t with pc := t.pc + 0xd8#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.j.good hpc
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_cbz_z' _ _ _ rfl (by rw [hG.ra.r20 b, hn]; rfl)) ?_
    exact hexit _ (hG.scr hH hErr H (fun b => hG.j.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b i _ => rfl) (by simp only [hpc]))
      (fun b => by show (X b).pc + 0xd8#64 = _; rw [hpc b]; rfl) h8
  have hne : len64 p.iov.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hn this
  refine stepA_q806x 0x1005b00#64 0x4b00 (.cbz .W64 false (.gpr 20#5) 0xd8#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz _ _ _ rfl (by rw [hG.ra.r20 b]; exact hne)) ?_
  -- add x10, x23, #0x10
  refine stepA_q806x 0x1005b04#64 0x4b04 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 21#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 21#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x11, x22
  refine stepA_q806x 0x1005b08#64 0x4b08 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 20#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- b 1005574
  refine stepA_q806x 0x1005b0c#64 0x4b0c (.b 0x10#64) (fun _ t => { t with pc := t.pc + 0x10#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  obtain ⟨m, hm⟩ : ∃ m, p.iov.length = m + 1 := ⟨p.iov.length - 1, by omega⟩
  refine al_loop hH hErr H hexit m 0 _ (by omega) ⟨hG.scr hH hErr H (fun b => hG.j.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i hi => ?_) (by simp only [hpc]), fun b => ?_, fun b => ?_, fun b => ?_⟩
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 0x10#64 = _; rw [hpc b]; rfl)
  · have n10 := scr_ne hi (d := 8#5) (by decide) (by decide)
    have n11 := scr_ne hi (d := 9#5) (by decide) (by decide)
    simp only [rd_write_q806x, n10, n11, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h8 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.ra.r21 b]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.ra.r20 b, hm]; rfl

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXPut
/-!
# q798 `EVP_AEAD_CTX_openv`: `ERR_put_error` from `J` states

`putSec`: the secrets at the call (`CS` without `x0`-`x4`, `x30`). `errPreX`: `ErrCallPre` for
`putX` (the extra blocks `Lx` live, their credits spent). `reach_putJ`: the call, continuing from
`J` states at the return address with `x19`-`x29` and the extra blocks' bytes kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

theorem putSec_sub {top : BitVec 64} {M : BitVec 64 → Prop}
    (hM : ∀ a, M a → (CS p top).mem a) :
    Secrets.Sub (Secrets.afterCall (putSec p top) (fun i => i = 0#5) M) (CS p top) := by
  refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
  · rcases h with ⟨h1, h | h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rcases h with h | h
    · exact h
    · exact Or.inr h
  · rcases h with h | h
    · exact h
    · exact hM a h

/-- `CS`'s memory is caller memory. -/
theorem cs_caller (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (h : (CS p (B + 0x270#64)).mem a) : CallerMem env p.L p.O a := by
  have hsecm : ∀ a, p.sec.mem a → CallerMem env p.L p.O a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
    exact h
  rcases h with h | ⟨x, hx, hin⟩ | h | h | h
  · exact hsecm a h
  · exact (H.bufs false (mem_all_of_outs hx) hin).1
  · exact Or.inr (H.stkO false a h)
  · obtain ⟨_, e, he, heO, hine⟩ := H.obj
    have hpre := H.A false
    have hlive := hH.live _ _ _ _ _ _ _ hpre.1
    refine Or.inl ⟨⟨e, he, hine a h⟩, ?_⟩
    rintro ⟨f, hf, hinf⟩
    have hne : e ≠ f := fun h => heO (h ▸ hf)
    rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h' | h'
    · exact h' a (hine a h) hinf
    · exact h' a hinf (hine a h)
  · exact h.elim

/-- `ERR_put_error`'s precondition for `putX` at a state below the frame. -/
theorem errPreX (H : Hyp HInv EInv env p s B) (hH : HeapOk prog HInv) (b : Bool) {U : State}
    (hacc : AccX HInv EInv env p (openvShapeL p) ([], p.Q) Lx (s b) U)
    (hsp : U.sp.toNat ≤ B.toNat) (hneed : p.stackLo.toNat + errStackNeed ≤ U.sp.toNat)
    (hcred : p.O = [] → errFirstPhys + xPhys Lx ≤ p.b ∧ errFirstCount + xCount Lx ≤ p.n ∧
      errFirstBytes + xBytes Lx ≤ p.t) (lib reason : Nat) :
    ErrCallPre HInv EInv env (putX p Lx (putSec p (B + 0x270#64)) lib reason) U := by
  have h48 := H.h48
  have hpre := H.A b
  refine ⟨?_, ?_, fun e he => List.mem_append_left _ (hpre.2.2.1 e he), fun hO => ?_,
    hpre.2.2.2.2.2.2.1, fun a ha => ?_, ?_, accX_stk H b hacc hsp hneed, fun a ha => ?_⟩
  · have := hacc.2.2.2.1
    simpa [putX, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
  · have := hacc.2.2.2.2.1
    simpa [putX] using this
  · obtain ⟨h1, h2, h3⟩ := hcred hO
    exact ⟨by show errFirstPhys ≤ p.b - xPhys Lx; omega,
      by show errFirstCount ≤ p.n - xCount Lx; omega,
      by show errFirstBytes ≤ p.t - xBytes Lx; omega⟩
  · rcases cs_caller hH H ha with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨inLive_append.2 (Or.inl h1), h2⟩
    · exact Or.inr h
  · rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact H.x30 h
  · change stackBelow p.stackLo U.sp a at ha
    exact H.stkO b a (by
      unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega)

end

set_option maxHeartbeats 4000000 in
/-- `ERR_put_error(30, 0, r, ...)` from `J` states. -/
theorem reach_putJ {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Lx : Live} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hU : J HInv EInv env p s B ([], p.Q) Lx U) (hpc : ∀ b, (U b).pc = errPutAddr)
    {ret : BitVec 64} (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites errPutAddr)
    (hne : errPutAddr ≠ ret)
    (hpub : ∀ i : BitVec 5, i.toNat < 5 → (U false).regs.read i = (U true).regs.read i)
    {r : Nat} (hr : r < 2 ^ 32)
    (h0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = BitVec.ofNat 32 30)
    (h2 : ∀ b, ((U b).regs.read 2#5).setWidth 32 = BitVec.ofNat 32 r)
    (hcred : p.O = [] → errFirstPhys + xPhys Lx ≤ p.b ∧ errFirstCount + xCount Lx ≤ p.n ∧
      errFirstBytes + xBytes Lx ≤ p.t)
    (hcont : ∀ (T : Bool → State) (N : Live),
      J HInv EInv env p s B (N, errPush p.Q (errPack 30 r)) Lx T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b a, InRange B 0x270 a ∨ InLive Lx a → (T b).mem.read8 a = (U b).mem.read8 a) →
      Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hspB : ∀ b, (U b).sp.toNat ≤ B.toNat := fun b => by rw [hU.sp b]; exact Nat.le_refl _
  refine reach_call (hErr.put env) (putX p Lx (putSec p (B + 0x270#64)) 30 r) hpc
    (fun b => (hU.good b).2.1) hU.il
    (fun b => nostop b (hpc b) (hx30 b) hne (hU.good b).2.1) (fun b => ?_) ?_
    (fun b => by rw [hU.sp b, H.spn b]; omega)
    (fun b w s' h => h.1.1.1) (fun T N hcs hilT hlT hpT => ?_)
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, errPreX H hH b (hU.acc b) (hspB b)
        (by rw [hU.sp b]; unfold errStackNeed; omega) hcred 30 r, h0 b, h2 b,
      (show (30 : Nat) < 2 ^ 32 by decide), hr,
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide),
      fun i hi h => by have := h.1; omega⟩
  · obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hU.low
    refine ⟨fun i hi => ?_, lvlo, fun i h => absurd trivial h, fun h => absurd trivial h, lperm,
      lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩
    by_cases h5 : 5 ≤ i.toNat
    · exact lreg i (fun h => hi ⟨h5, h.symm⟩)
    · exact hpub i (by omega)
  · have pp := fun b => (hpT b).2.2
    have hsp : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
      rw [H.spn b]; have := hspB b; omega
    have hnf : ∀ b a, (InRange B 0x270 a ∨ InLive Lx a) →
        ¬ HeapCallFp env (p.L ++ Lx) p.stackLo (U b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
      intro b a ha
      have hfacts : ¬ InLive p.L a ∧ ¬ InImage a ∧ (env.others a → InRange B 0x270 a)
          ∧ ¬ stackBelow p.stackLo (U b).sp a := by
        rcases ha with hin | ha
        · have ho := H.stkO b a (H.frame hin)
          have hlive := (hH.live _ _ _ _ _ _ _ (H.A b).1).2
          refine ⟨fun ⟨e, he, hine⟩ => ((hlive e he).2 a hine).2.1 ho, H.frameImg a hin,
            fun _ => hin, ?_⟩
          rw [hU.sp b]; unfold stackBelow; unfold InRange at hin; omega
        · have hb := accX_blk hH (hU.acc b) (a := a) (by
            obtain ⟨e, he, hin⟩ := ha; exact ⟨e, by simp [he], hin⟩)
          exact ⟨hb.1, hb.2.2, fun h => absurd h hb.2.1, fun h => hb.2.1 (H.stkO b a (by
            rw [hU.sp b] at h; unfold stackBelow at h ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega))⟩
      obtain ⟨hnl, hni, hno, hns⟩ := hfacts
      rintro (⟨hl, ho, -⟩ | h | h | h | h | h)
      · rcases ha with hin | ha
        · exact ho (H.stkO b a (H.frame hin))
        · exact hl (inLive_append.2 (Or.inr ha))
      · exact hni (heapStatic_image h)
      · exact hns h
      · exact hni (errno_image h)
      · exact hni (errStatic_image h)
      · obtain ⟨f, hf, hinf⟩ := h
        exact hnl ⟨f, (H.A b).2.2.1 f hf, hinf⟩
    refine hcont T N (J.afterHeap H hU (fun b => (pp b).1.1) hilT (fun b => (hpT b).2.1)
      (fun b => (pp b).1.2.1) (fun a ha h => hnf false a (Or.inl (by
        unfold InRange at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega))
        (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun b => accX_put hH (H.A b) H.obj (hU.acc b) (hsp b) (pp b) (hpT b).1)
      hlT (putSec_sub (fun a h => cs_stk H (hspB false) h)))
      (fun b => (pp b).1.1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (pp b).1.1.2.2.2.1 i h1 h2)
      (fun b a ha => ((pp b).1.2.1 a (hnf b a ha)).2.2)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXErr
/-!
# q798 `EVP_AEAD_CTX_openv`: the overflow error (0x1005b60-0x1005b7c)

```
1005b60 adr x3; add x3, x3, #0x280; mov w0, #0x1e; mov w1, wzr; mov w2, #0x75; mov w4, #0x1df
1005b78 bl ERR_put_error          ; ErrOk.put, lib 30, reason 117
1005b7c mov w22, wzr
```
then the cleanup (`tail`). `Hyp.cred`: the queue's first-use credits next to the array's block.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Openvd (ios_lengths ads_lengths)

theorem site_ovf : (0x1005b7c#64 : BitVec 64) ∈ returnSites errPutAddr := by decide +kernel

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.okIovX (H : Hyp HInv EInv env p s B)
    (hs : sizesValid (p.iov.map fun v => v.2.2) = false) : p.ok = false := by
  obtain ⟨c, -, h⟩ := H.ctx false
  rw [← h]; unfold openvOk; rw [ios_lengths, hs]; simp

theorem Hyp.okAdvX (H : Hyp HInv EInv env p s B)
    (hs : sizesValid (p.adv.map Prod.snd) = false) : p.ok = false := by
  obtain ⟨c, -, h⟩ := H.ctx false
  rw [← h]; unfold openvOk; rw [ads_lengths, hs]; simp

theorem xPhys_arr (u : BitVec 64) :
    xPhys (arrLx p u) = ((openvShapeL p).allocs.map mallocPhysCost).sum ∧
    xCount (arrLx p u) = ((openvShapeL p).allocs.map mapCountCost).sum ∧
    xBytes (arrLx p u) = ((openvShapeL p).allocs.map mapByteCost).sum := by
  unfold arrLx openvShapeL openvShape
  split_ifs <;> simp [xPhys, xCount, xBytes, blkU]

/-- The queue's first-use credits next to the array's block. -/
theorem Hyp.cred (H : Hyp HInv EInv env p s B) (u : BitVec 64) :
    p.O = [] → errFirstPhys + xPhys (arrLx p u) ≤ p.b ∧
      errFirstCount + xCount (arrLx p u) ≤ p.n ∧ errFirstBytes + xBytes (arrLx p u) ≤ p.t := by
  intro hO
  obtain ⟨_, _, _, hphys, hcount, hbytes, _⟩ := H.A false
  obtain ⟨e1, e2, e3⟩ := xPhys_arr (p := p) u
  simp only [apiPhys, apiCount, apiBytes, apiFirst, hO, if_true, Nat.one_mul] at hphys hcount hbytes
  rw [e1, e2, e3]
  exact ⟨hphys, hcount, hbytes⟩

theorem Hyp.cred0 (H : Hyp HInv EInv env p s B) :
    p.O = [] → errFirstPhys + xPhys [] ≤ p.b ∧
      errFirstCount + xCount [] ≤ p.n ∧ errFirstBytes + xBytes [] ≤ p.t := by
  intro hO
  obtain ⟨h1, h2, h3⟩ := H.cred 0#64 hO
  simp only [xPhys, xCount, xBytes, List.map_nil, List.sum_nil] at *
  omega

end

set_option maxHeartbeats 8000000 in
/-- 0x1005b60: `ERR_put_error(30, 0, 117, ...)` (a length sum overflows), then the cleanup. -/
theorem err_ovf {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {X : Bool → State}
    (hG : GX HInv EInv env p s B X) (hpc : ∀ b, (X b).pc = 0x1005b60#64) (hok : p.ok = false) :
    Reach k s X (FinQ HInv EInv env p s) := by
  refine stepA_q806x 0x1005b60#64 0x4b60 (.adr true (.gpr 3#5) 0xffffffffffffb000#64)
    (fun _ t => { t with regs := t.regs.write 3#5 0x1000000#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_adrp _ _ _ 0x1005b60#64 _ rfl (hpc b) (by decide)) ?_
  refine stepA_q806x 0x1005b64#64 0x4b64 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 3#5 + BitVec.zeroExtend 64 (0x280#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005b68#64 0x4b68 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005b6c#64 0x4b6c (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA_q806x 0x1005b70#64 0x4b70 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0075#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0075#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005b74#64 0x4b74 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x01df#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x01df#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005b78#64 0x4b78 (.bl 0xfffffffffffff3c0#64)
    (fun _ t => { t with
      regs := t.regs.write 30#5 (t.pc + 4#64),
      pc := t.pc + 0xfffffffffffff3c0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U hU => ?_
  have uP : ∀ b, (U b).pc = errPutAddr := fun b => by subst hU; dsimp only; rw [hpc b]; rfl
  have u30 : ∀ b, (U b).regs.read 30#5 = 0x1005b7c#64 := fun b => by
    subst hU; dsimp only; rw [rd_same, hpc b]; rfl
  have uK : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 30#5 →
      (U b).regs.read i = (X b).regs.read i := by
    intro b i h5 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    subst hU; dsimp only
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, h30, ↓reduceIte]
  have hJ : J HInv EInv env p s B ([], p.Q) [] U := by
    refine hG.j.regs hH hErr H (fun b => by subst hU; exact hG.j.good b) (fun b => by subst hU; rfl)
      (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
      (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
      (by rw [u30, u30]) (fun b => uK b _ (by decide) (by decide)) (by rw [uP, uP])
  refine reach_putJ hH hErr H hJ uP u30 site_ovf (by decide) (fun i hi => ?_) (r := 117)
    (by decide) (fun b => ?_) (fun b => ?_) H.cred0 (fun T N hT tP tK _ => ?_)
  · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4) with
        h | h | h | h | h
      · left; bv_omega
      · right; left; bv_omega
      · right; right; left; bv_omega
      · right; right; right; left; bv_omega
      · right; right; right; right; bv_omega
    subst hU
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have tR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (X b).regs.read i := fun b i h1 h2 =>
    (tK b i h1 h2).trans (uK b i (by omega) (by rintro rfl; simp at h2))
  refine stepA_q806x 0x1005b7c#64 0x4b7c (.logicalShift .W32 .ORR (.gpr 22#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good tP
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  have ep : ∀ b, (T b).pc + 4#64 = 0x1005b80#64 := fun b => by rw [tP b]; rfl
  refine tail hH hErr hM H hok (hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 22#5 by decide)]; exact hT.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) (by simp only [ep])) ep
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => rd_same _ _ _)
  · show ((T b).regs.write 22#5 0#64).read 20#5 = _
    rw [rd_ne _ _ _ _ (by decide), tR b _ (by decide) (by decide)]; exact hG.ra.r20 b
  · show ((T b).regs.write 22#5 0#64).read 21#5 = _
    rw [rd_ne _ _ _ _ (by decide), tR b _ (by decide) (by decide)]; exact hG.ra.r21 b
  · show ((T b).regs.write 22#5 0#64).read 24#5 = _
    rw [rd_ne _ _ _ _ (by decide), tR b _ (by decide) (by decide)]; exact hG.ra.r24 b
  · show ((T b).regs.write 22#5 0#64).read 19#5 = _
    rw [rd_ne _ _ _ _ (by decide), tR b _ (by decide) (by decide)]; exact hG.ra.r19 b

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXSetup
/-!
# q798 `EVP_AEAD_CTX_openv`: from the setup (0x1005bd8) to the end

`from_setup`: from `GX` at 0x1005bd8 (both size checks passed, `x7` the AD count) the runs
reach `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- The whole function, from the entry. -/
theorem openv_run' {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) (hpc : ∀ b, (s b).pc = ctxOpenvAddr) :
    Reach k s s (FinQ HInv EInv env p s) :=
  prologue hH hErr H hpc fun X hJ hra hpc1 hw =>
    s1_entry hH hErr H ⟨hJ, hra, hw⟩ hpc1 hra.r2
      (fun Y hY hpcY hs => err_ovf hH hErr hM H hY hpcY (H.okIovX hs))
      (fun Y hY hpcY hs1 => s2_entry hH hErr H hY hpcY
        (fun Z hZ hpcZ hs => err_ovf hH hErr hM H hZ hpcZ (H.okAdvX hs))
        (fun Z hZ hpcZ _ hs2 => al_entry hH hErr H hZ hpcZ
          (fun W hW hpcW h7 => from_setup_q806x hH hErr hO hM hOs H hW hpcW h7 hs1 hs2)))

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvX
/-!
# q798 `EVP_AEAD_CTX_openv` (M16 `CtxOk.openv`)

`ctx_openvL`: `Q798.OpenvSpec.OpenvLSpec`; `ctx_openv`: the statement of the stub
`Q791.Ctx.ctx_openv` (`Solutions/Q791/CtxBP.lean`), verbatim, by weakening `StackOk`.

Both rest on `openv_run` (the run from the entry, under `Hyp`, which includes `1 ≤ p.tagLen`).
`ctx_openvL` needs `1 ≤ c.tagLen` for the context `c` of the precondition: with `c.tagLen = 0`
the code returns 0 (`CTRL_NOT_IMPLEMENTED`) while `openvOk` can be true, so the field holds only
once `CInv`'s live clause records `1 ≤ c.tagLen` (which `new`/`init` establish: `effTagLen ≥ 1`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (sub_toNat)

/-- The whole function, from the entry. -/
theorem openv_run {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) (hpc : ∀ b, (s b).pc = ctxOpenvAddr) :
    Reach k s s (FinQ HInv EInv env p s) :=
  openv_run' hH hErr hO hM hOs H hpc

/-- `ApiPre` with `ctxStackNeed` gives it with the smaller need of `openvShapeL`. -/
theorem apiPre_L {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : State} (h : ApiPre HInv EInv env p (openvShape p) s) :
    ApiPre HInv EInv env p (openvShapeL p) s := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, ⟨s1, s2, s3⟩, c25⟩ := h
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, ⟨?_, s2, s3⟩, c25⟩
  have e : (openvShape p).need = 32768 := rfl
  show p.stackLo.toNat + 32672 ≤ s.sp.toNat
  omega

/-- The tag length of a live context is positive (`CInv` records it, q798). -/
theorem tagLen_pos {env : HeapEnv} {q : BitVec 64} {c : Ctx} {s : State}
    (h : Q791.Ctx.CInv env q c s) (hz : c.zeroed = false) : 1 ≤ c.tagLen :=
  Q791.Ctx.tagLen_pos h hz

/-- `CtxOk.openv`: the stub's statement. -/
theorem ctx_openv_q806x_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k)) (hOs : OsslOk (kernelProgram k) HInv) :
    ∀ env, CtCallOut (kernelProgram k) ctxOpenvAddr
    (fun p s => ApiPre HInv EInv env p (openvShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      IovecsAt s.mem p.iovAt p.iov ∧ IvecsAt s.mem p.advAt p.adv ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s ∧
        openvOk c (bufBytes s.mem p.nonce) (p.adv.map (bufBytes s.mem))
          (p.iov.map fun v => bufBytes s.mem v.inBuf) = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (openvShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (openvShape p) [] w s₀ s ∧ CtxKept Q791.Ctx.CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok)
:= by
  intro env
  refine Q789.ctCallOut_of_nruns k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ := pair_facts (Pre := fun s => EnvOk s ∧
    s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxOpenvAddr ∧
    (ApiPre HInv EInv env p (openvShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      IovecsAt s.mem p.iovAt p.iov ∧ IvecsAt s.mem p.advAt p.adv ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s ∧
        openvOk c (bufBytes s.mem p.nonce) (p.adv.map (bufBytes s.mem))
          (p.iov.map fun v => bufBytes s.mem v.inBuf) = p.ok)) h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply nruns_of_reach
  have hstk : StackOk p.stackLo ctxStackNeed s₁ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ :=
      (hpre false).2.2.2.2.1
    exact h
  have hs1 := hstk.1
  have hs2 := hstk.2.1
  unfold ctxStackNeed at hs1
  have hB : (s₁.sp - 0x270#64).toNat = s₁.sp.toNat - 0x270 := sub_toNat (by
    show 0x270 ≤ s₁.sp.toNat; omega)
  have hal : s₁.sp.toNat % 16 = 0 := (hpre false).2.2.1
  have htl : 1 ≤ p.tagLen := by
    obtain ⟨c, ⟨hc, -, hct, hcz⟩, -⟩ := (hpre false).2.2.2.2.2.2.2.2.2
    exact hct ▸ tagLen_pos hc (hcz.trans (hpre false).2.2.2.2.2.2.1)
  refine openv_run (B := s₁.sp - 0x270#64) hH hErr hO hM hOs ⟨fun b => apiPre_L (hpre b).2.2.2.2.1,
    (hpre false).2.2.2.2.2.1, (hpre false).2.2.2.2.2.2.1, fun b => (hpre b).2.2.2.2.2.2.2.1,
    fun b => (hpre b).2.2.2.2.2.2.2.2.1, fun b => (hpre b).2.2.2.2.2.2.2.2.2,
    fun b => (hpre b).1, fun b => (hpre b).2.1, hrun, hil, fun b => ?_, by rw [hB]; omega,
    by rw [hB]; omega, by rw [hB]; omega, fun b => (hpre b).2.2.2.1, hlow, htl⟩ hpc
  rw [BitVec.sub_add_cancel]
  cases b
  · rfl
  · exact hlow.2.2.2.2.2.2.2.1.symm


end Q798.OpenvX
end

theorem solution : type_of% @Q798.OpenvX.ctx_openv_q806x_oai := @Q798.OpenvX.ctx_openv_q806x_oai
