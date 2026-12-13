-- Prove2me | solution 1 for Q791.Ctx.ctx_tagLen_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:31.671192+00:00
-- url     : https://prove2.me/submissions/77a807f9-241e-4782-94ef-873799327268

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

/-- Success path: own steps and leaf calls only. -/
theorem apiPost_quiet (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) {s : State}
    (hq : Quiet (GW p sh s₀) s₀ s) (hret : AbiReturn s₀ s) :
    ApiPost HInv EInv env p sh [] ([], p.Q) s₀ s ∧ EnvKept s₀ s := by
  have hq' := hq
  obtain ⟨hmf, hpk, hos, htp⟩ := hq'
  have hHI := hpre.1
  have hEI := hpre.2.1
  refine ⟨⟨⟨hret, ?_, fun a _ => hpk a trivial, by rw [hos], by rw [hos], by rw [hos],
    by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩, fun _ => rfl, by simp, ?_, ?_⟩,
    envKept_quiet hH hpre hq⟩
  · intro a ha; exact hmf a (fun hg => ha (heapCallFp_of_gw hg))
  · have := hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre (fun a h => h) hq)
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
  · have := hErr.frame _ _ _ _ _ hEI (by
      simpa using errFrame_of_quiet (N := []) hH hpre (fun a h => by
        obtain ⟨e, he, _⟩ := h; simp at he) hq)
    simpa using this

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

/-- Error path: own steps and leaf calls, one `ERR_put_error` (its `ErrCallPost` and its
`CtCallOut`'s `EnvKept`), own steps to the return: `ApiPost`, `ObjKept` and `EnvKept` follow, with
no extra hypothesis. -/
theorem apiPost_put (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀)
    {s₁ s₂ s₃ : State} {sec' : Secrets} {lib reason : Nat} {Q' : List (BitVec 32)} {N : Live}
    (hq1 : Quiet (GW p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hput : ErrCallPost HInv EInv env (putArgs p sec' lib reason) Q' N s₁ s₂)
    (henv : EnvKept s₁ s₂)
    (hq2 : Quiet (GW p sh s₀) s₂ s₃) (hret : AbiReturn s₀ s₃) :
    ApiPost HInv EInv env p sh [] (N, Q') s₀ s₃ ∧ (ObjOk p → ObjKept p.q s₀ s₃) ∧
      EnvKept s₀ s₃ := by
  have hHI0 := hpre.1
  have hq1' := hq1
  have hq2' := hq2
  obtain ⟨hmf1, hpk1, hos1, htp1⟩ := hq1'
  obtain ⟨hmf2, hpk2, hos2, htp2⟩ := hq2'
  obtain ⟨hhp, hON, hfresh, hHI2, hEI2⟩ := hput
  obtain ⟨hretP, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  -- the put's footprint lies in the method's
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
    by rw [hos2, hsmP, hos1], by rw [hos2, hspP, hos1]⟩, hON, ?_, ?_, ?_⟩, ?_,
    envKept_trans (envKept_trans (envKept_quiet hH hpre hq1) henv) (envKept_quiet hH hpre hq2)⟩
  · intro a ha
    have hg : ¬ GW p sh s₀ a := fun hg => ha (heapCallFp_of_gw hg)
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
  · have hHF := heapFrame_of_quiet (L := p.L ++ N) hH hpre
      (fun a h => inLive_append.2 (Or.inl h)) hq2
    have := hH.frame _ _ _ _ _ _ _ _ hHI2 hHF
    by_cases hN : N = []
    · subst hN; simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
    · simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst, hN] using this
  · exact hErr.frame _ _ _ _ _ hEI2 (errFrame_of_quiet hH hpre hNfacts hq2)
  · intro hobj a ha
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
    rw [(hmf2 a hng).2.2, (hmfP a hnput).2.2, (hmf1 a hng).2.2]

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

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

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

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_add]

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

/-- `x0 = ctx` and it is public, for a call whose first argument is the context. -/
theorem x0_ctx (hA : ApiPre HInv EInv env p sh s) (hargs : sh.args.head? = some p.q)
    (hfree : sh.free = []) : s.regs.read 0#5 = p.q ∧ ¬ p.sec.regs 0#5 := by
  obtain ⟨_, ⟨ha, _⟩, hreg, _⟩ := apiPre_parts hA
  cases hsa : sh.args with
  | nil => rw [hsa] at hargs; cases hargs
  | cons x xs =>
    rw [hsa] at hargs ha hreg
    cases hargs
    refine ⟨ha 0 (by simp) (by omega) (by rw [hfree]; simp), hreg 0#5 ?_ (by rw [hfree]; simp)⟩
    simp only [List.length_cons]; show 0 < min 8 (xs.length + 1); omega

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

theorem returnSites_ctxTagLen : returnSites ctxTagLenAddr = [0x1002924#64] := by decide +kernel

theorem returnSites_put_tagLen : (0x1006024#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

/-- `aead->tag_len` of both static `EVP_AEAD`s is `NULL`. -/
theorem tagLen_slot (ae : Aead) : ∃ i, i + 8 ≤ 0x1000 ∧
    aeadAddr ae + 0x40#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧
    scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i =
      0#64 := by
  cases ae
  · exact ⟨0x360, by omega, by decide, by decide⟩
  · exact ⟨0x3a8, by omega, by decide, by decide⟩

theorem exec_movxzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_adds (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with
          regs := s.regs.write d (AddWithCarry64 (s.regs.read n) (s.regs.read m) false).1,
          pstate := (AddWithCarry64 (s.regs.read n) (s.regs.read m) false).2,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn, hm]

theorem addWC_c_add (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  show (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).msb = _
  rw [BitVec.msb_eq_decide]
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, decide_eq_decide]
  omega

theorem ldrb_val (m : Memory) (a : BitVec 64) (n : Nat) (h : (m.read8 a).toNat = n) :
    ldVal .W32 (m.readSized .B8 false a) = BitVec.ofNat 64 n := by
  subst h
  apply BitVec.eq_of_toNat_eq
  have := (m.read8 a).isLt
  simp [ldVal, Mem.readSized, BitVec.toNat_setWidth]


theorem wrote_mono {A A' : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (hA : ∀ a, A a → A' a) : Wrote A' m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun ha => hx (hA x ha))⟩

theorem cc_tag (t k : Nat) (ht : t ≤ 16) (hk : k < 2 ^ 64) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 k) false).2 =
      decide (t + k < 2 ^ 64) := by
  simp only [ConditionHolds, addWC_c_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk]
  by_cases h : t + k < 2 ^ 64
  · simp [h]; try omega
  · simp [h]; try omega

theorem sum_tag (t k : Nat) :
    (AddWithCarry64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 k) false).1 = BitVec.ofNat 64 (t + k) := by
  rw [addWC_add, BitVec.ofNat_add]

theorem r8w64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

/-- Reading the bytes of an 8-byte write gives the same values over any memory. -/
theorem r8w64_eq (m m' : Memory) (c v a : BitVec 64) (ha : InRange c 8 a) :
    (m.write64 c v).read8 a = (m'.write64 c v).read8 a := by
  have e : a = c + BitVec.ofNat 64 (a - c).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have hlt : (a - c).toNat < 8 := by
    unfold InRange at ha; rw [BitVec.toNat_sub]; omega
  rw [e, r8w64_in _ _ _ _ hlt, r8w64_in _ _ _ _ hlt]

set_option maxHeartbeats 8000000 in
theorem ctx_tagLen_q806x_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv) :
    ∀ env, CtCallOut (kernelProgram k) ctxTagLenAddr
    (fun p s => ApiPre HInv EInv env p (tagLenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      p.k1 < 2 ^ 64 ∧ p.k2 < 2 ^ 64 ∧ ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (tagLenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (tagLenShape p) [] w s₀ s ∧
      CtxKept Q791.Ctx.CInv env p s₀ s) := by
  intro env
  refine Q789.ctCallOut_of_nruns k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ := pair_facts (Pre := fun s => EnvOk s ∧
    s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxTagLenAddr ∧
    (ApiPre HInv EInv env p (tagLenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      p.k1 < 2 ^ 64 ∧ p.k2 < 2 ^ 64 ∧ ∃ c, CtxHolds Q791.Ctx.CInv env p c s))
    h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply nruns_of_reach
  have hg : Good (pair s₁ s₂) := fun b => ⟨code_of_loaded_q806x (hil b), hrun b, (hpre b).2.1⟩
  have hE : ∀ b, EnvOk (pair s₁ s₂ b) := fun b => (hpre b).1
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hA := fun b => (hpre b).2.2.2.2.1
  have hobj := (hpre false).2.2.2.2.2.1
  have hz : p.zeroed = false := (hpre false).2.2.2.2.2.2.1
  have hk2 : p.k2 < 2 ^ 64 := (hpre false).2.2.2.2.2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1002924#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxTagLen] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hx0 := fun b => x0_ctx (hA b) rfl rfl
  have hx1 : ∀ b, (pair s₁ s₂ b).regs.read 1#5 = p.cell := fun b => by
    simpa [tagLenShape] using (apiPre_parts (hA b)).2.1.1 1 (by simp [tagLenShape]) (by omega)
      (by simp [tagLenShape])
  have hx3 : ∀ b, (pair s₁ s₂ b).regs.read 3#5 = BitVec.ofNat 64 p.k2 := fun b => by
    simpa [tagLenShape, len64] using (apiPre_parts (hA b)).2.1.1 3 (by simp [tagLenShape])
      (by omega) (by simp [tagLenShape])
  have hc := fun b => (hpre b).2.2.2.2.2.2.2.2.2
  obtain ⟨c0, hc0⟩ := hc false
  have h0 := hc0.1.1
  have hb := hc0.1.2.1
  have htag : ∀ b, ((pair s₁ s₂ b).mem.read8 (p.q + 0x238#64)).toNat = p.tagLen ∧
      p.tagLen ≤ 16 := by
    intro b
    obtain ⟨c, hci, -, htl, hzc⟩ := hc b
    obtain ⟨-, -, -, hl⟩ := hci
    obtain ⟨-, -, e3, e4⟩ := hl (by rw [hzc, hz])
    rw [← htl]; exact ⟨e3, e4.1⟩
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  obtain ⟨-, e, he, heO, hine⟩ := hobj
  have hobj : ObjOk p := ⟨h0, e, he, heO, hine⟩
  have hobjF : ∀ b a, CtxObj p.q a → IsRw (pair s₁ s₂ b).mem a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun b a ha => ((hlive b).2 e he).2 a (hine a ha)
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hcell : ∀ b, (∀ a, InBuf (p.cell, 8) a → IsRw (pair s₁ s₂ b).mem a ∧
      ¬ stackBelow p.stackLo (pair s₁ s₂ b).sp a ∧ ¬ CtxObj p.q a) ∧
      p.cell.toNat + 8 ≤ 2 ^ 48 := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hbnd, _, hrw, hbuf, _⟩ := hA b
    have hm : (p.cell, 8) ∈ (tagLenShape p).all := by simp [tagLenShape, Shape.all, cellBuf]
    exact ⟨fun a ha => ⟨hrw (p.cell, 8) (by simp [tagLenShape, cellBuf]) a ha,
      (hbuf _ hm a ha).2.1, (hbuf _ hm a ha).2.2.2⟩, hbnd _ hm⟩
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  -- the stack: `B = sp - 32`
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 32#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 32 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hsp : ∀ b, (pair s₁ s₂ b).sp = B + 32#64 := by
    intro b
    have e0 : (pair s₁ s₂ false).sp = B + 32#64 := by subst hB; bv_omega
    cases b
    · exact e0
    · exact lsp.symm.trans e0
  have hspn : ∀ b, (pair s₁ s₂ b).sp.toNat = B.toNat + 32 := by
    intro b; rw [hsp b]; exact toNat_add_of_q806x _ _ (by omega)
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := fun b => by
    rw [hsp b, hsp false]
  have hlo : p.stackLo.toNat + 32736 ≤ B.toNat := by unfold ctxStackNeed at hsp0; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have alB : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ hal
  have alB16 : ((B + 0x10#64) &&& 0xf#64 == 0#64) = true :=
    aligned_of_q806x _ (by rw [toNat_add_of_q806x _ 16 (by omega)]; omega)
  let W : BitVec 64 → Prop := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a
  have hWimg : ∀ a, W a → ¬ InImage a := fun a h => env.others_offImage a (hstk false a h)
  have hstkB : ∀ o, o < 32 → stackBelow p.stackLo (pair s₁ s₂ false).sp (B + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hsep : B.toNat + 32 ≤ p.q.toNat ∨ p.q.toNat + 576 ≤ B.toNat := by
    rcases Nat.lt_or_ge (B.toNat + 31) p.q.toNat with h | h
    · exact Or.inl (by omega)
    rcases Nat.lt_or_ge B.toNat (p.q.toNat + 576) with h' | h'
    · exfalso
      rcases Nat.lt_or_ge B.toNat p.q.toNat with h'' | h''
      · have hq : stackBelow p.stackLo (pair s₁ s₂ false).sp p.q := by
          unfold stackBelow; omega
        exact (hobjF false p.q ⟨h0, by unfold InRange; unfold ctxSize; omega⟩).2.1
          (hstk false _ hq)
      · have hq : stackBelow p.stackLo (pair s₁ s₂ false).sp B := by
          unfold stackBelow; omega
        exact (hobjF false B ⟨h0, by unfold InRange; unfold ctxSize; omega⟩).2.1 (hstk false _ hq)
    · exact Or.inr h'
  have hc48 := (hcell false).2
  have hsepC : p.cell.toNat + 8 ≤ B.toNat ∨ B.toNat + 32 ≤ p.cell.toNat := by
    rcases Nat.lt_or_ge (p.cell.toNat + 7) B.toNat with h | h
    · exact Or.inl (by omega)
    rcases Nat.lt_or_ge p.cell.toNat (B.toNat + 32) with h' | h'
    · exfalso
      rcases Nat.lt_or_ge p.cell.toNat B.toNat with h'' | h''
      · have hin : InBuf (p.cell, 8) (p.cell + BitVec.ofNat 64 (B.toNat - p.cell.toNat)) := by
          show InRange p.cell 8 _; unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
        refine ((hcell false).1 _ hin).2.1 ?_
        unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
      · have hin : InBuf (p.cell, 8) p.cell := by
          show InRange p.cell 8 _; unfold InRange; omega
        refine ((hcell false).1 _ hin).2.1 ?_
        unfold stackBelow; omega
    · exact Or.inr h'
  have hrwS : ∀ b o n, o + n ≤ 32 → RwN (pair s₁ s₂ b).mem (B + BitVec.ofNat 64 o) n := by
    intro b o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkB (o + i) (by omega)
    rw [← hspeq b] at hs
    exact ((hstkOk b).2.2 _ hs).1
  have hInS : ∀ o, o + 8 ≤ 32 → InSet W (B + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hstkB (o + i) (by omega)
  have r0 : ∀ b, RwN (pair s₁ s₂ b).mem B 8 := fun b => by simpa using hrwS b 0 8 (by omega)
  have r8 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 8#64) 8 := fun b => hrwS b 8 8 (by omega)
  have r16 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 0x10#64) 8 := fun b => hrwS b 16 8 (by omega)
  have r24 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 0x18#64) 8 := fun b => hrwS b 24 8 (by omega)
  have i0 : InSet W B 8 := by simpa using hInS 0 (by omega)
  have i8 : InSet W (B + 8#64) 8 := hInS 8 (by omega)
  have i16 : InSet W (B + 0x10#64) 8 := hInS 16 (by omega)
  have i24 : InSet W (B + 0x18#64) 8 := hInS 24 (by omega)
  have wr1 : ∀ b, Wrote W (pair s₁ s₂ b).mem
      (((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)) := fun b =>
    ((Wrote.refl_q806x W _).then64_q806x _ i0 (r0 b)).then64_q806x _ i8 (r8 b)
  have wr2 : ∀ b, Wrote W (pair s₁ s₂ b).mem
      (((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64)
          ((pair s₁ s₂ b).regs.read 20#5)).write64 (B + 0x18#64)
            ((pair s₁ s₂ b).regs.read 19#5)) := fun b =>
    ((wr1 b).then64_q806x _ i16 (r16 b)).then64_q806x _ i24 (r24 b)
  have hcode := fun b => code_of_loaded_q806x (hil b)
  have hw0 : aeadWord p = aeadAddr p.ae := by unfold aeadWord; rw [hz]; rfl
  -- numeric facts
  have t8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have t16 : (B + 0x10#64).toNat = B.toNat + 16 := toNat_add_of_q806x _ 16 (by omega)
  have t24 : (B + 0x18#64).toNat = B.toNat + 24 := toNat_add_of_q806x _ 24 (by omega)
  have hq8 : p.q.toNat + 8 ≤ 2 ^ 48 := by unfold ctxSize at hb; omega
  have aq0 : Apart p.q 8 B 8 := apart_of_lt hq8 (by omega) (by omega)
  have aq8 : Apart p.q 8 (B + 8#64) 8 := apart_of_lt hq8 (by omega) (by omega)
  have a08 : Apart B 8 (B + 8#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a016 : Apart B 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a024 : Apart B 8 (B + 0x18#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a816 : Apart (B + 8#64) 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a824 : Apart (B + 8#64) 8 (B + 0x18#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a1624 : Apart (B + 0x10#64) 8 (B + 0x18#64) 8 :=
    apart_of_lt (by omega) (by omega) (by omega)
  have ac0 : Apart B 8 p.cell 8 := apart_of_lt (by omega) (by omega) (by omega)
  have ac8 : Apart (B + 8#64) 8 p.cell 8 := apart_of_lt (by omega) (by omega) (by omega)
  have ac16 : Apart (B + 0x10#64) 8 p.cell 8 := apart_of_lt (by omega) (by omega) (by omega)
  have ac24 : Apart (B + 0x18#64) 8 p.cell 8 := apart_of_lt (by omega) (by omega) (by omega)
  -- stp x29, x30, [sp, #-32]!
  have eB : B + 32#64 + 0xffffffffffffffe0#64 = B := by bv_omega
  refine stepStpPre_q806x 0x1005fd0#64 0x4fd0 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64
    (B + 32#64) (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) hg hpc
    (fun b => hra b _ (by decide)) (fun b => hsp b)
    (fun b => spAligned_of' (by show (pair s₁ s₂ b).sp.toNat % 16 = 0; exact (hpre b).2.2.1))
    ?_ ?_ ?_ ?_ ?_
    (by rw [eB, toNat_add_of_q806x _ _ (by omega)]; omega)
  · intro b; rw [eB]; exact r0 b
  · intro b; rw [eB]; exact r8 b
  · intro b; simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]
  · intro b; simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]
  rw [eB]
  -- ldr x8, [x0]
  refine stepLdr 0x1005fd4#64 0x4fd4 .W64 .X64 8#5 (.Offset (.gpr 0#5) 0#64) p.q
    (fun _ => aeadWord p) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => ⟨code_wrote_q806x (hcode b) (wr1 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (hx0 b).1, BitVec.add_zero]
  · exact (wr1 b).rwN_q806x (rwN_sub (obj_rw hH (hA b) hobj h0 hb) 0 8 (by unfold ctxSize; omega) |>
      fun h => by simpa using h)
  · obtain ⟨c, h⟩ := hc b
    show Mem.read64 _ _ = _
    rw [read64_write64_apart _ _ _ _ aq8, read64_write64_apart _ _ _ _ aq0]
    exact read64_ctx h
  -- stp x20, x19, [sp, #16]
  have e24 : B + 0x10#64 + 8#64 = B + 0x18#64 := by bv_omega
  refine stepStp_q806x 0x1005fd8#64 0x4fd8 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 20#5) (fun b => (pair s₁ s₂ b).regs.read 19#5)
    (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr1 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => alB) (fun b => rfl)
    (fun b => (wr1 b).rwN_q806x (r16 b)) (fun b => by rw [e24]; exact (wr1 b).rwN_q806x (r24 b))
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x])
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]) ?_
  rw [e24]
  -- mov x19, x1
  refine stepA_q806x 0x1005fdc#64 0x4fdc (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x29, sp
  refine stepA_q806x 0x1005fe0#64 0x4fe0 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ t => { t with
      regs := t.regs.write 29#5 (t.sp + BitVec.zeroExtend 64 (0#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- ldr x8, [x8, #0x40]
  obtain ⟨ir, hir, hear, hval⟩ := tagLen_slot p.ae
  refine stepLdrR 0x1005fe4#64 0x4fe4 .W64 .X64 8#5 (.Offset (.gpr 8#5) 0x40#64)
    (0x1000000#64 + BitVec.ofNat 64 ir) (fun _ => 0#64) (by rfl) rfl (by omega) (by omega)
    rfl (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((8#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hw0, hear]
  · exact rodata_canRead (imageLoaded_wrote (hil b) (wr2 b) hWimg) ir 8 hir
  · show Mem.read64 _ _ = _
    rw [rodata_read64 (imageLoaded_wrote (hil b) (wr2 b) hWimg) ir hir, hval]
  -- cbz x8 (taken)
  refine stepA_q806x 0x1005fe8#64 0x4fe8 (.cbz .W64 false (.gpr 8#5) 0x14#64)
    (fun _ t => { t with pc := t.pc + 0x14#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cbz_z' _ _ _ rfl (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])) ?_
  -- ldrb w0, [x0, #0x238]
  have hnW : ∀ a, CtxObj p.q a → ¬ W a := fun a ha hw => (hobjF false a ha).2.1 (hstk false a hw)
  have hq238 : CtxObj p.q (p.q + 0x238#64) := ctxObj_add h0 hb (by unfold ctxSize; omega)
  refine stepLdr 0x1005ffc#64 0x4ffc .W32 .B8 0#5 (.Offset (.gpr 0#5) 0x238#64) (p.q + 0x238#64)
    (fun _ => BitVec.ofNat 64 p.tagLen) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (hx0 b).1]
  · exact (wr2 b).rwN_q806x (rwN_sub (obj_rw hH (hA b) hobj h0 hb) 568 1 (by unfold ctxSize; omega))
  · exact ldrb_val _ _ _ (by rw [(wr2 b).rd _ (hnW _ hq238)]; exact (htag b).1)
  -- adds x8, x0, x3
  refine stepA_q806x 0x1006000#64 0x5000 (.addSubShift .W64 .ADDS (.gpr 8#5) (.gpr 0#5) (.gpr 3#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (AddWithCarry64 (t.regs.read 0#5) (t.regs.read 3#5) false).1,
      pstate := (AddWithCarry64 (t.regs.read 0#5) (t.regs.read 3#5) false).2,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_adds _ _ _ _ rfl rfl rfl) ?_
  -- name the state before the branch
  refine reach_named fun V hV => ?_
  have vM : ∀ b, (V b).mem = (((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64
      (B + 8#64) ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64)
        ((pair s₁ s₂ b).regs.read 20#5)).write64 (B + 0x18#64)
          ((pair s₁ s₂ b).regs.read 19#5)) := fun b => by subst hV; rfl
  have vS : ∀ b, (V b).sp = B := fun b => by subst hV; rfl
  have vP : ∀ b, (V b).pc = 0x1006004#64 := fun b => by subst hV; rfl
  have vF : ∀ b, (V b).status = .Running ∧ (V b).dit = true ∧ (V b).os = (pair s₁ s₂ b).os ∧
      (V b).tpidrEl0 = (pair s₁ s₂ b).tpidrEl0 ∧ (V b).vregs = (pair s₁ s₂ b).vregs ∧
      (V b).fpsr = (pair s₁ s₂ b).fpsr ∧ (V b).exclFails = (pair s₁ s₂ b).exclFails := fun b => by
    subst hV; exact ⟨hrun b, hdit b, rfl, rfl, rfl, rfl, rfl⟩
  have vPS : ∀ b, ConditionHolds .CC (V b).pstate = decide (p.tagLen + p.k2 < 2 ^ 64) := by
    intro b; subst hV
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hx3 b]
    exact cc_tag _ _ (htag b).2 hk2
  have v8 : ∀ b, (V b).regs.read 8#5 = BitVec.ofNat 64 (p.tagLen + p.k2) := by
    intro b; subst hV
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hx3 b]
    exact sum_tag _ _
  have v19 : ∀ b, (V b).regs.read 19#5 = p.cell := by
    intro b; subst hV
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hx1 b]
  have vK : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 8#5 → i ≠ 19#5 → i ≠ 29#5 →
      (V b).regs.read i = (pair s₁ s₂ b).regs.read i := by
    intro b i n0 n8 n19 n29
    subst hV
    simp only [rd_write_q806x, n0, n8, n19, n29, ↓reduceIte]
  have hgV : Good V := fun b => ⟨by rw [vM b]; exact code_wrote_q806x (hcode b) (wr2 b) hWimg,
    (vF b).1, (vF b).2.1⟩
  have hilV : ∀ b, ImageLoaded (V b) := fun b => imageLoaded_wrote (s := pair s₁ s₂ b) (hil b)
    (by rw [vM b]; exact wr2 b) hWimg
  clear hV
  let W3 : BitVec 64 → Prop := fun a => W a ∨ InRange p.cell 8 a
  have hW3img : ∀ a, W3 a → ¬ InImage a := by
    rintro a (h | h)
    · exact hWimg a h
    · exact (gw_facts hH (hA false) (a := a)
        (Or.inr ⟨(p.cell, 8), by simp [tagLenShape, cellBuf], h⟩)).2.2
  by_cases hcar : p.tagLen + p.k2 < 2 ^ 64
  · -- success: b.lo taken
    refine stepA_q806x 0x1006004#64 0x5004 (.bCond .CC 0x40#64)
      (fun _ t => { t with pc := t.pc + 0x40#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      hgV vP (fun b => hra b _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond, vPS b, if_pos (by simp [hcar])]
    have rcell : ∀ b, RwN (pair s₁ s₂ b).mem p.cell 8 := fun b i hi =>
      ((hcell b).1 _ (by show InRange p.cell 8 _; unfold InRange
                         rw [toNat_add_of_q806x _ _ (by omega)]; omega)).1
    have hInC : InSet W3 p.cell 8 := fun i hi => Or.inr (by
      show InRange p.cell 8 _; unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega)
    have wr3 : ∀ b, Wrote W3 (pair s₁ s₂ b).mem
        ((V b).mem.write64 p.cell (BitVec.ofNat 64 (p.tagLen + p.k2))) := fun b => by
      rw [vM b]; exact (wrote_mono (wr2 b) (fun a h => Or.inl h)).then64_q806x _ hInC (rcell b)
    have wrC : ∀ b, Wrote W3 (V b).mem
        ((V b).mem.write64 p.cell (BitVec.ofNat 64 (p.tagLen + p.k2))) := fun b =>
      (Wrote.refl_q806x W3 _).then64_q806x _ hInC (by rw [vM b]; exact (wr2 b).rwN_q806x (rcell b))
    -- mov w0, #1
    refine stepA_q806x 0x1006044#64 0x5044 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgV b) (fun b => by show (V b).pc + 0x40#64 = _; rw [vP b]; rfl)
      (fun b => hra b _ (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
    -- str x8, [x19]
    refine stepStr_q806x 0x1006048#64 0x5048 .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0#64) p.cell
      (fun _ => BitVec.ofNat 64 (p.tagLen + p.k2)) (by rfl) rfl (by omega) (by omega)
      (fun b => hgV b) (fun b => by show (V b).pc + 0x40#64 + 4#64 = _; rw [vP b]; rfl)
      (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
      (fun b => by show RwN (V b).mem _ _; rw [vM b]; exact (wr2 b).rwN_q806x (rcell b))
      (fun b => ?_) ?_
    · simp only [evalAddrMode, CpuState.readReg64]
      rw [show ((19#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, v19 b, BitVec.add_zero]
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte, v8 b]
    -- ldp x20, x19, [sp, #16]
    refine stepLdp 0x100604c#64 0x504c 20#5 19#5 (.Offset .sp 0x10#64) (B + 0x10#64)
      (fun b => (pair s₁ s₂ b).regs.read 20#5) (fun b => (pair s₁ s₂ b).regs.read 19#5)
      (by rfl) rfl (by omega) (by omega) rfl rfl
      (fun b => ⟨by show Code (Mem.write64 _ _ _); exact code_wrote_q806x (hgV b).1 (wrC b) hW3img,
        (vF b).1, (vF b).2.1⟩) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => by show ((V b).sp &&& 0xf#64 == 0#64) = true; rw [vS b]; exact alB)
      (fun b => by show ((V b).sp + 0x10#64, none) = _; rw [vS b])
      (fun b => (wrC b).rwN_q806x (by rw [vM b]; exact (wr2 b).rwN_q806x (r16 b)))
      (fun b => by rw [e24]; exact (wrC b).rwN_q806x (by rw [vM b]; exact (wr2 b).rwN_q806x (r24 b)))
      (fun b => ?_) (fun b => ?_) ?_
    · show Mem.read64 (Mem.write64 _ _ _) _ = _
      rw [read64_write64_apart _ _ _ _ ac16, vM b, read64_write64_apart _ _ _ _ a1624,
        read64_write64_same]
    · show Mem.read64 (Mem.write64 _ _ _) _ = _
      rw [e24, read64_write64_apart _ _ _ _ ac24, vM b, read64_write64_same]
    -- ldp x29, x30, [sp], #32
    refine stepLdpPost 0x1006050#64 0x5050 29#5 30#5 0x20#64 B
      (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
      (by rfl) rfl (by omega) (by omega) rfl rfl
      (fun b => ⟨by show Code (Mem.write64 _ _ _); exact code_wrote_q806x (hgV b).1 (wrC b) hW3img,
        (vF b).1, (vF b).2.1⟩) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => vS b) (fun b => spAligned_of' (by show (V b).sp.toNat % 16 = 0; rw [vS b]; exact hal))
      (fun b => (wrC b).rwN_q806x (by rw [vM b]; exact (wr2 b).rwN_q806x (r0 b)))
      (fun b => (wrC b).rwN_q806x (by rw [vM b]; exact (wr2 b).rwN_q806x (r8 b)))
      (fun b => ?_) (fun b => ?_) ?_
      (fun b => by rw [hspn b]; exact Nat.le_of_eq (toNat_add_of_q806x _ 32 (by omega)))
    · show Mem.read64 (Mem.write64 _ _ _) _ = _
      rw [read64_write64_apart _ _ _ _ ac0, vM b, read64_write64_apart _ _ _ _ a024,
        read64_write64_apart _ _ _ _ a016, read64_write64_apart _ _ _ _ a08, read64_write64_same]
    · show Mem.read64 (Mem.write64 _ _ _) _ = _
      rw [read64_write64_apart _ _ _ _ ac8, vM b, read64_write64_apart _ _ _ _ a824,
        read64_write64_apart _ _ _ _ a816, read64_write64_same]
    -- ret
    refine stepA_q806x 0x1006054#64 0x5054 (.ret (.gpr 30#5))
      (fun _ t => { t with pc := t.regs.read 30#5 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨by show Code (Mem.write64 _ _ _); exact code_wrote_q806x (hgV b).1 (wrC b) hW3img,
        (vF b).1, (vF b).2.1⟩) (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
    refine reach_named fun S' hS' => ?_
    have sM : ∀ b, (S' b).mem = (V b).mem.write64 p.cell (BitVec.ofNat 64 (p.tagLen + p.k2)) :=
      fun b => by subst hS'; rfl
    have sS : ∀ b, (S' b).sp = (pair s₁ s₂ b).sp := fun b => by
      subst hS'; show B + 0x20#64 = _; rw [hsp b]
    have sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = (V b).dit ∧ (S' b).os = (V b).os ∧
        (S' b).tpidrEl0 = (V b).tpidrEl0 ∧ (S' b).vregs = (V b).vregs ∧
        (S' b).fpsr = (V b).fpsr ∧ (S' b).exclFails = (V b).exclFails := fun b => by
      subst hS'; exact ⟨(vF b).1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have s0 : ∀ b, (S' b).regs.read 0#5 = (0x0001#16).zeroExtend 64 := fun b => by
      subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have sP : ∀ b, (S' b).pc = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
      subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have sK : ∀ b (i : BitVec 5), 19 ≤ i.toNat →
        (S' b).regs.read i = (pair s₁ s₂ b).regs.read i := by
      intro b i h19
      subst hS'
      by_cases e19 : i = 19#5
      · subst e19; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      by_cases e20 : i = 20#5
      · subst e20; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      by_cases e29 : i = 29#5
      · subst e29; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      by_cases e30 : i = 30#5
      · subst e30; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      have n0 : i ≠ 0#5 := by rintro rfl; simp at h19
      have n8 : i ≠ 8#5 := by rintro rfl; simp at h19
      simp only [rd_write_q806x, n0, e19, e20, e29, e30, ↓reduceIte]
      exact vK b i n0 n8 e19 e29
    have wS : ∀ b, Wrote W3 (pair s₁ s₂ b).mem (S' b).mem := fun b => by rw [sM b]; exact wr3 b
    have hq : ∀ b, Quiet (GW p (tagLenShape p) (pair s₁ s₂ b)) (pair s₁ s₂ b) (S' b) := by
      intro b
      refine ⟨fun a ha => ⟨(wS b).perm a, (wS b).vm a, (wS b).rd a ?_⟩,
        fun a _ => ⟨(wS b).perm a, (wS b).vm a⟩, by rw [(sF b).2.2.1, (vF b).2.2.1],
        by rw [(sF b).2.2.2.1, (vF b).2.2.2.1]⟩
      rintro (h | h)
      · exact ha (Or.inl (by rw [hspeq b]; exact h))
      · exact ha (Or.inr ⟨(p.cell, 8), by simp [tagLenShape, cellBuf], h⟩)
    have hret : ∀ b, AbiReturn (pair s₁ s₂ b) (S' b) := fun b =>
      ⟨(sF b).1, sP b, sS b, fun i h1 _ => sK b i h1,
        fun i _ _ => by rw [(sF b).2.2.2.2.1, (vF b).2.2.2.2.1]⟩
    have hAP := fun b => apiPost_quiet hH hErr (hA b) (hq b) (hret b)
    refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩)
      ⟨fun b => imageLoaded_wrote (hil b) (wS b) hW3img, ([], p.Q), ?_, fun b =>
        ⟨(hAP b).2, by rw [(sF b).2.1, (vF b).2.1, hdit b], (hAP b).1,
          fun c h => cinv_of_read8 h (objKept_quiet hH (hA b) hobj (hq b))⟩⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
      by rw [sS, sS]; exact lsp, by rw [sP, sP]; exact lreg 30 h30s,
      by rw [(sF false).2.2.2.1, (sF true).2.2.2.1, (vF false).2.2.2.1, (vF true).2.2.2.1]
         exact ltp,
      by rw [(sF false).2.2.2.2.2.1, (sF true).2.2.2.2.2.1, (vF false).2.2.2.2.2.1,
           (vF true).2.2.2.2.2.1]; exact lfpsr,
      by rw [(sF false).2.1, (sF true).2.1, (vF false).2.1, (vF true).2.1],
      by rw [(sF false).2.2.2.2.2.2, (sF true).2.2.2.2.2.2, (vF false).2.2.2.2.2.2,
           (vF true).2.2.2.2.2.2]; exact lexcl,
      by rw [(sF false).1, (sF true).1],
      by rw [(sF false).2.2.1, (sF true).2.2.1, (vF false).2.2.1, (vF true).2.2.1]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      by_cases h0 : i = 0#5
      · subst h0; rw [s0, s0]
      rcases Nat.lt_or_ge i.toNat 19 with h | h
      · exact absurd (Or.inr ⟨by omega, h0⟩) hi
      · rw [sK false i h, sK true i h]; exact lreg i hs
    · rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1, (vF false).2.2.2.2.1, (vF true).2.2.2.2.1]
      exact lvlo i (fun h => hi (Or.inl h))
    · rw [(wS false).perm, (wS true).perm]; exact lperm a
    · rw [(wS false).vm, (wS true).vm]; exact lvm a
    · by_cases hin : InRange p.cell 8 a
      · rw [sM, sM, vM, vM]; exact r8w64_eq _ _ _ _ _ hin
      · have hnW : ¬ W3 a := by
          rintro (h | h)
          · exact ha (Or.inr (Or.inr (Or.inl h)))
          · exact hin h
        rw [(wS false).rd a hnW, (wS true).rd a hnW]
        exact lmem a (fun h => ha (Or.inl h))
  · -- carry: ERR_put_error, store 0
    have rcell : ∀ b, RwN (pair s₁ s₂ b).mem p.cell 8 := fun b i hi =>
      ((hcell b).1 _ (by show InRange p.cell 8 _; unfold InRange
                         rw [toNat_add_of_q806x _ _ (by omega)]; omega)).1
    have hInC : InSet W3 p.cell 8 := fun i hi => Or.inr (by
      show InRange p.cell 8 _; unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega)
    have hgV' : ∀ b, Code (V b).mem ∧ (V b).status = .Running ∧ (V b).dit = true := hgV
    refine stepA_q806x 0x1006004#64 0x5004 (.bCond .CC 0x40#64)
      (fun _ t => { t with pc := 0x1006008#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      hgV vP (fun b => hra b _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond, vPS b, if_neg (by simp [hcar]), vP b]; rfl
    refine stepA_q806x 0x1006008#64 0x5008 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x0265#16 0)
      (fun _ t => { t with regs := t.regs.write 4#5 ((0x0265#16).zeroExtend 64), pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgV b) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => exec_movz32_q806x _ _ _ rfl) ?_
    refine stepA_q806x 0x100600c#64 0x500c (.adr true (.gpr 3#5) 0xffffffffffffa000#64)
      (fun _ t => { t with regs := t.regs.write 3#5 0x1000000#64, pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgV b) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => exec_adrp _ _ _ 0x100600c#64 _ rfl rfl (by decide)) ?_
    refine stepA_q806x 0x1006010#64 0x5010 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x280#12 false)
      (fun _ t => { t with
        regs := t.regs.write 3#5 (t.regs.read 3#5 + BitVec.zeroExtend 64 (0x280#12 : BitVec 12)),
        pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgV b) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => exec_addi _ _ _ _ rfl rfl) ?_
    refine stepA_q806x 0x1006014#64 0x5014 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgV b) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => exec_movz32_q806x _ _ _ rfl) ?_
    refine stepA_q806x 0x1006018#64 0x5018 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgV b) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => exec_movwzr _ _ rfl) ?_
    refine stepA_q806x 0x100601c#64 0x501c (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0045#16 0)
      (fun _ t => { t with regs := t.regs.write 2#5 ((0x0045#16).zeroExtend 64), pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgV b) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => exec_movz32_q806x _ _ _ rfl) ?_
    refine stepA_q806x 0x1006020#64 0x5020 (.bl 0xffffffffffffef18#64)
      (fun _ t => { t with
        regs := t.regs.write 30#5 (t.pc + 4#64),
        pc := t.pc + 0xffffffffffffef18#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgV b) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => exec_bl_q806x _ _) ?_
    refine reach_named fun U hU => ?_
    have uM : ∀ b, (U b).mem = (V b).mem := fun b => by subst hU; rfl
    have uS : ∀ b, (U b).sp = B := fun b => by rw [← vS b]; subst hU; rfl
    have uP : ∀ b, (U b).pc = errPutAddr := fun b => by
      subst hU; dsimp only; unfold errPutAddr; bv_omega
    have uF : ∀ b, (U b).status = .Running ∧ (U b).dit = true ∧ (U b).os = (pair s₁ s₂ b).os ∧
        (U b).tpidrEl0 = (pair s₁ s₂ b).tpidrEl0 ∧ (U b).vregs = (pair s₁ s₂ b).vregs ∧
        (U b).fpsr = (pair s₁ s₂ b).fpsr ∧ (U b).exclFails = (pair s₁ s₂ b).exclFails := by
      intro b
      have h := vF b
      subst hU; exact h
    have u30 : ∀ b, (U b).regs.read 30#5 = 0x1006024#64 := fun b => by
      subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have u0 : ∀ b, ((U b).regs.read 0).setWidth 32 = BitVec.ofNat 32 30 := fun b => by
      subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have u2 : ∀ b, ((U b).regs.read 2).setWidth 32 = BitVec.ofNat 32 69 := fun b => by
      subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have uLo : ∀ i : BitVec 5, i.toNat ≤ 4 → (U false).regs.read i = (U true).regs.read i := by
      intro i hi
      have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
      subst hU
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have uK : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 30#5 →
        (U b).regs.read i = (V b).regs.read i := by
      intro b i h5 h30
      have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
      have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
      have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
      have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
      have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
      subst hU
      simp only [rd_write_q806x, n0, n1, n2, n3, n4, h30, ↓reduceIte]
    have wrU : ∀ b, Wrote W (pair s₁ s₂ b).mem (U b).mem := fun b => by
      rw [uM b, vM b]; exact wr2 b
    -- the call
    have hq1 : ∀ b, Quiet (GW p (tagLenShape p) (pair s₁ s₂ b)) (pair s₁ s₂ b) (U b) := by
      intro b
      refine ⟨fun a ha => ⟨(wrU b).perm a, (wrU b).vm a,
        (wrU b).rd a (fun h => ha (Or.inl (by rw [hspeq b]; exact h)))⟩,
        fun a _ => ⟨(wrU b).perm a, (wrU b).vm a⟩, (uF b).2.2.1, (uF b).2.2.2.1⟩
    have hspU : ∀ b, (U b).sp.toNat ≤ (pair s₁ s₂ b).sp.toNat := fun b => by
      rw [uS b, hspn b]; omega
    have hsec' : ∀ b a, (secG p (B + 32#64)).mem a →
        p.sec.mem a ∨ GW p (tagLenShape p) (pair s₁ s₂ b) a := by
      rintro b a (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [hsp b]; exact h))
    have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secG p (B + 32#64)).regs i := by
      rintro i hi ⟨h, -⟩; omega
    have h30' : ¬ (secG p (B + 32#64)).regs 30 := by
      rintro ⟨-, h | h⟩
      · exact absurd h (by decide)
      · exact h30s h
    have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
    refine reach_call (hErr.put env) (putArgs p (secG p (B + 32#64)) 30 69)
      uP (fun b => (uF b).1) (fun b => imageLoaded_wrote (s := pair s₁ s₂ b) (hil b)
        (wrU b) hWimg) ?_ (fun b => ?_) ?_
      (fun b => by rw [uS b, hspn b]; omega) (fun b w s' h => h.1.1.1)
      (fun T N hcs hilT hlT hpT => ?_)
    · intro b
      rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
      · rw [uP b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, u30 b] at h
        exact absurd h (by decide)
      · rw [(uF b).1] at h; cases h
      · rw [(uF b).1] at h; cases h
    · refine ⟨(wrU b).envOk hWimg (uF b).2.2.2.1 (hE b),
        (uF b).2.1, by rw [uS b]; exact hal, by
          show (U b).regs.read 30#5 ∈ _
          rw [u30 b]; exact returnSites_put_tagLen,
        errCallPre_of hH hErr (hA b) rfl (hq1 b) (hspU b) (by rw [uS b]; unfold errStackNeed; omega)
          (hsec' b) h30' 30 69, u0 b, u2 b, (show (30 : Nat) < 2 ^ 32 by decide),
        (show (69 : Nat) < 2 ^ 32 by decide),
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
          · have n : ∀ j : BitVec 5, j.toNat ≠ 31 → i ≠ j := by rintro j hj rfl; exact hj e
            rw [uK false i h (n _ (by decide)), uK true i h (n _ (by decide)),
              vK false i (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide)),
              vK true i (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide))]
            exact lreg i hs
      · rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvlo i hi
      · rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvhi i hi
      · rw [(wrU false).perm, (wrU true).perm]; exact lperm a
      · rw [(wrU false).vm, (wrU true).vm]; exact lvm a
      · rw [(wrU false).rd a (fun h => ha (Or.inr (by rw [← hsp false]; exact h))),
          (wrU true).rd a (fun h => ha (Or.inr (by rw [← hsp false]; exact h)))]
        exact lmem a (fun h => ha (Or.inl h))
    -- after the put
    have hpost := fun b => (hpT b).2.2
    have habi := fun b => (hpost b).1.1
    have tS : ∀ b, (T b).sp = B := fun b => ((habi b).2.2.1).trans (uS b)
    have tP : ∀ b, (T b).pc = 0x1006024#64 := fun b => ((habi b).2.1).trans (u30 b)
    have tD : ∀ b, (T b).dit = true := fun b => ((hpT b).2.1).trans (uF b).2.1
    have tK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
        (T b).regs.read i = (V b).regs.read i := by
      intro b i h1 h2
      rw [(habi b).2.2.2.1 i h1 h2]
      exact uK b i (by omega) (by rintro rfl; simp at h2)
    have notfp : ∀ b a, W a → B.toNat ≤ a.toNat → ¬ HeapCallFp env p.L p.stackLo (U b)
        (fun a => ErrStatic a ∨ InLive p.O a) a := by
      intro b a ha hge
      have hoth := hstk false a ha
      rintro (⟨-, h, -⟩ | h | h | h | h | h)
      · exact h hoth
      · exact hWimg a ha (Q789.heapStatic_image h)
      · unfold stackBelow at h; rw [uS b] at h; omega
      · exact hWimg a ha (Q789.errno_image h)
      · exact hWimg a ha (Q789.errStatic_image h)
      · obtain ⟨e, he, hin⟩ := h
        exact (((hlive false).2 e (hOL e he)).2 a hin).2.1 hoth
    have tR8 : ∀ b a, W a → B.toNat ≤ a.toNat → (T b).mem.read8 a = (U b).mem.read8 a :=
      fun b a ha hge => ((hpost b).1.2.1 a (notfp b a ha hge)).2.2
    have tRd : ∀ b x, InSet W x 8 → B.toNat ≤ x.toNat → x.toNat + 8 ≤ 2 ^ 48 →
        (T b).mem.read64 x = (U b).mem.read64 x := fun b x hx hge h48 =>
      read64_congr (P := fun a => W a ∧ B.toNat ≤ a.toNat) (fun a ha => tR8 b a ha.1 ha.2) x
        (fun i hi => ⟨hx i hi, by rw [toNat_add_of_q806x _ _ (by omega)]; omega⟩)
    have tPm : ∀ b a, (env.others a ∨ InLive p.L a) → (T b).mem.perm a = (U b).mem.perm a ∧
        (T b).mem.vmMeta a = (U b).mem.vmMeta a := by
      intro b a h
      refine (hpost b).1.2.2.1 a ?_
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun x => x⟩
    have tRw : ∀ b x, (∀ i, i < 8 → env.others (x + BitVec.ofNat 64 i) ∨
        InLive p.L (x + BitVec.ofNat 64 i)) → RwN (pair s₁ s₂ b).mem x 8 → RwN (T b).mem x 8 :=
      fun b x hx hr i hi => isRw_congr (tPm b _ (hx i hi)) ((wrU b).rwN_q806x hr i hi)
    have othS : ∀ x, InSet W x 8 → ∀ i, i < 8 → env.others (x + BitVec.ofNat 64 i) ∨
        InLive p.L (x + BitVec.ofNat 64 i) := fun x hx i hi => Or.inl (hstk false _ (hx i hi))
    have othC : ∀ i, i < 8 → env.others (p.cell + BitVec.ofNat 64 i) ∨
        InLive p.L (p.cell + BitVec.ofNat 64 i) := fun i hi =>
      (gw_facts hH (hA false) (Or.inr ⟨(p.cell, 8), by simp [tagLenShape, cellBuf], by
        show InRange p.cell 8 _; unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega⟩)).1
    have rTC : ∀ b, RwN (T b).mem p.cell 8 := fun b => tRw b _ othC (rcell b)
    have wrT : ∀ b, Wrote W3 (T b).mem ((T b).mem.write64 p.cell 0#64) := fun b =>
      (Wrote.refl_q806x W3 _).then64_q806x _ hInC (rTC b)
    have hgT : ∀ b, Code (T b).mem ∧ (T b).status = .Running ∧ (T b).dit = true := fun b =>
      ⟨code_of_loaded_q806x (hilT b), (habi b).1, tD b⟩
    have hgT' : ∀ b, Code ((T b).mem.write64 p.cell 0#64) := fun b =>
      code_wrote_q806x (hgT b).1 (wrT b) hW3img
    have tB : B.toNat + 32 ≤ 2 ^ 48 := by omega
    have tv0 : ∀ b, (T b).mem.read64 B = (pair s₁ s₂ b).regs.read 29#5 := fun b => by
      rw [tRd b B i0 (Nat.le_refl _) (by omega), uM b, vM b, read64_write64_apart _ _ _ _ a024,
        read64_write64_apart _ _ _ _ a016, read64_write64_apart _ _ _ _ a08, read64_write64_same]
    have tv8 : ∀ b, (T b).mem.read64 (B + 8#64) = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
      rw [tRd b _ i8 (by omega) (by omega), uM b, vM b, read64_write64_apart _ _ _ _ a824,
        read64_write64_apart _ _ _ _ a816, read64_write64_same]
    have tv16 : ∀ b, (T b).mem.read64 (B + 0x10#64) = (pair s₁ s₂ b).regs.read 20#5 := fun b => by
      rw [tRd b _ i16 (by omega) (by omega), uM b, vM b, read64_write64_apart _ _ _ _ a1624,
        read64_write64_same]
    have tv24 : ∀ b, (T b).mem.read64 (B + 0x18#64) = (pair s₁ s₂ b).regs.read 19#5 := fun b => by
      rw [tRd b _ i24 (by omega) (by omega), uM b, vM b, read64_write64_same]
    -- mov x8, xzr; mov w0, wzr; b
    refine stepA_q806x 0x1006024#64 0x5024 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      hgT tP (fun b => hra b _ (by decide)) (fun b => exec_movxzr _ _ rfl) ?_
    refine stepA_q806x 0x1006028#64 0x5028 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgT b) (fun b => by show (T b).pc + 4#64 = _; rw [tP b]; rfl)
      (fun b => hra b _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
    refine stepA_q806x 0x100602c#64 0x502c (.b 0x1c#64)
      (fun _ t => { t with pc := t.pc + 0x1c#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => hgT b) (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [tP b]; rfl)
      (fun b => hra b _ (by decide)) (fun b => exec_b _ _) ?_
    -- str x8, [x19]
    refine stepStr_q806x 0x1006048#64 0x5048 .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0#64) p.cell
      (fun _ => 0#64) (by rfl) rfl (by omega) (by omega)
      (fun b => hgT b) (fun b => by show (T b).pc + 4#64 + 4#64 + 0x1c#64 = _; rw [tP b]; rfl)
      (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => rTC b) (fun b => ?_) ?_
    · simp only [evalAddrMode, CpuState.readReg64]
      rw [show ((19#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, BitVec.add_zero]
      rw [tK b 19#5 (by decide) (by decide), v19 b]
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
    -- ldp x20, x19, [sp, #16]
    refine stepLdp 0x100604c#64 0x504c 20#5 19#5 (.Offset .sp 0x10#64) (B + 0x10#64)
      (fun b => (pair s₁ s₂ b).regs.read 20#5) (fun b => (pair s₁ s₂ b).regs.read 19#5)
      (by rfl) rfl (by omega) (by omega) rfl rfl
      (fun b => ⟨hgT' b, (habi b).1, tD b⟩) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => by show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [tS b]; exact alB)
      (fun b => by show ((T b).sp + 0x10#64, none) = _; rw [tS b])
      (fun b => (wrT b).rwN_q806x (tRw b _ (othS _ i16) (r16 b)))
      (fun b => by rw [e24]; exact (wrT b).rwN_q806x (tRw b _ (othS _ i24) (r24 b)))
      (fun b => ?_) (fun b => ?_) ?_
    · show Mem.read64 (Mem.write64 _ _ _) _ = _
      rw [read64_write64_apart _ _ _ _ ac16, tv16 b]
    · show Mem.read64 (Mem.write64 _ _ _) _ = _
      rw [e24, read64_write64_apart _ _ _ _ ac24, tv24 b]
    -- ldp x29, x30, [sp], #32
    refine stepLdpPost 0x1006050#64 0x5050 29#5 30#5 0x20#64 B
      (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
      (by rfl) rfl (by omega) (by omega) rfl rfl
      (fun b => ⟨hgT' b, (habi b).1, tD b⟩) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => tS b) (fun b => spAligned_of' (by show (T b).sp.toNat % 16 = 0; rw [tS b]; exact hal))
      (fun b => (wrT b).rwN_q806x (tRw b _ (othS _ i0) (r0 b)))
      (fun b => (wrT b).rwN_q806x (tRw b _ (othS _ i8) (r8 b)))
      (fun b => ?_) (fun b => ?_) ?_
      (fun b => by rw [hspn b]; exact Nat.le_of_eq (toNat_add_of_q806x _ 32 (by omega)))
    · show Mem.read64 (Mem.write64 _ _ _) _ = _
      rw [read64_write64_apart _ _ _ _ ac0, tv0 b]
    · show Mem.read64 (Mem.write64 _ _ _) _ = _
      rw [read64_write64_apart _ _ _ _ ac8, tv8 b]
    -- ret
    refine stepA_q806x 0x1006054#64 0x5054 (.ret (.gpr 30#5))
      (fun _ t => { t with pc := t.regs.read 30#5 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨hgT' b, (habi b).1, tD b⟩) (fun b => rfl) (fun b => hra b _ (by decide))
      (fun b => exec_ret _) ?_
    refine reach_named fun S' hS' => ?_
    have sM : ∀ b, (S' b).mem = (T b).mem.write64 p.cell 0#64 := fun b => by subst hS'; rfl
    have sS : ∀ b, (S' b).sp = (pair s₁ s₂ b).sp := fun b => by
      subst hS'; show B + 0x20#64 = _; rw [hsp b]
    have sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = (T b).dit ∧ (S' b).os = (T b).os ∧
        (S' b).tpidrEl0 = (T b).tpidrEl0 ∧ (S' b).vregs = (T b).vregs ∧
        (S' b).fpsr = (T b).fpsr ∧ (S' b).exclFails = (T b).exclFails := fun b => by
      subst hS'; exact ⟨(habi b).1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have s0 : ∀ b, (S' b).regs.read 0#5 = 0#64 := fun b => by
      subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have sP : ∀ b, (S' b).pc = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
      subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have s31 : ∀ b, (S' b).regs.read 31#5 = (T b).regs.read 31#5 := fun b => by
      subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    have sK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
        (S' b).regs.read i = (pair s₁ s₂ b).regs.read i := by
      intro b i h19 h30
      by_cases e19 : i = 19#5
      · subst e19; subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      by_cases e20 : i = 20#5
      · subst e20; subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      by_cases e29 : i = 29#5
      · subst e29; subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      by_cases e30 : i = 30#5
      · subst e30; subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      have n0 : i ≠ 0#5 := by rintro rfl; simp at h19
      have n8 : i ≠ 8#5 := by rintro rfl; simp at h19
      have h29 : i.toNat ≤ 29 := by
        rcases (by omega : i.toNat ≤ 29 ∨ i.toNat = 30) with h | h
        · exact h
        · exact absurd (by bv_omega : i = 30#5) e30
      have e : (S' b).regs.read i = (T b).regs.read i := by
        subst hS'; simp only [rd_write_q806x, n0, n8, e19, e20, e29, e30, ↓reduceIte]
      rw [e, tK b i h19 h29, vK b i n0 n8 e19 e29]
    have wS : ∀ b, Wrote W3 (T b).mem (S' b).mem := fun b => by rw [sM b]; exact wrT b
    have hq2 : ∀ b, Quiet (GW p (tagLenShape p) (pair s₁ s₂ b)) (T b) (S' b) := by
      intro b
      refine ⟨fun a ha => ⟨(wS b).perm a, (wS b).vm a, (wS b).rd a ?_⟩,
        fun a _ => ⟨(wS b).perm a, (wS b).vm a⟩, (sF b).2.2.1, (sF b).2.2.2.1⟩
      rintro (h | h)
      · exact ha (Or.inl (by rw [hspeq b]; exact h))
      · exact ha (Or.inr ⟨(p.cell, 8), by simp [tagLenShape, cellBuf], h⟩)
    have hret : ∀ b, AbiReturn (pair s₁ s₂ b) (S' b) := fun b =>
      ⟨(sF b).1, sP b, sS b, fun i h1 h2 => sK b i h1 (by omega),
        fun i h1 h2 => by
          rw [(sF b).2.2.2.2.1, (habi b).2.2.2.2 i h1 h2, (uF b).2.2.2.2.1]⟩
    have hAP := fun b => apiPost_put hH hErr (hA b) (hq1 b) (hspU b) (hpost b) (hpT b).1 (hq2 b)
      (hret b)
    have hlT' := hlT
    obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
      hlT'
    refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩)
      ⟨fun b => imageLoaded_wrote (s := T b) (hilT b) (wS b) hW3img,
        (N, errPush p.Q (errPack 30 69)), ?_, fun b => ⟨(hAP b).2.2,
        by rw [(sF b).2.1, tD b, hdit b], (hAP b).1, fun c h => cinv_of_read8 h
          ((hAP b).2.1 hobj)⟩⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
      by rw [sS, sS]; exact lsp, by rw [sP, sP]; exact lreg 30 h30s,
      by rw [(sF false).2.2.2.1, (sF true).2.2.2.1]; exact ttp,
      by rw [(sF false).2.2.2.2.2.1, (sF true).2.2.2.2.2.1]; exact tfpsr,
      by rw [(sF false).2.1, (sF true).2.1]; exact tdit,
      by rw [(sF false).2.2.2.2.2.2, (sF true).2.2.2.2.2.2]; exact texcl,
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
        exact treg _ (by
          rintro (⟨-, h | h⟩ | h)
          · exact absurd h (by decide)
          · exact hs h
          · exact absurd h.1 (by decide))
    · rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1]; exact tvlo i hi
    · rw [(wS false).perm, (wS true).perm]; exact tperm a
    · rw [(wS false).vm, (wS true).vm]; exact tvm a
    · by_cases hin : InRange p.cell 8 a
      · rw [sM, sM]; exact r8w64_eq _ _ _ _ _ hin
      · have hnW : ¬ W3 a := by
          rintro (h | h)
          · exact ha (Or.inr (Or.inr (Or.inl h)))
          · exact hin h
        rw [(wS false).rd a hnW, (wS true).rd a hnW]
        refine tmem a ?_
        rintro ((h | h) | h)
        · exact ha (Or.inl h)
        · exact ha (Or.inr (Or.inr (Or.inl (by
            show stackBelow _ (pair s₁ s₂ false).sp a; rw [hsp false]; exact h))))
        · refine ha (Or.inr (Or.inr (Or.inl ?_)))
          have h' : stackBelow p.stackLo (U false).sp a := h
          show p.stackLo.toNat ≤ a.toNat ∧ a.toNat < (pair s₁ s₂ false).sp.toNat
          unfold stackBelow at h'
          rw [uS] at h'
          rw [hspn false]
          omega

end Q791.Ctx
end

theorem solution : type_of% @Q791.Ctx.ctx_tagLen_q806x_oai := @Q791.Ctx.ctx_tagLen_q806x_oai
