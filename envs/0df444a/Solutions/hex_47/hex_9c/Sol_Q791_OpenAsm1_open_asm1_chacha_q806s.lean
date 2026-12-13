-- Prove2me | solution 1 for Q791.OpenAsm1.open_asm1_chacha_q806s
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:46.625605+00:00
-- url     : https://prove2.me/submissions/58dd12f1-3e67-4de0-8e58-04316d764b89
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_3f.hex_1b.Def_Q806S000
import Theorems.hex_7c.hex_40.Thm_ChachaPolyCt_kernelOpenOk
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
import Theorems.hex_31.hex_97.Thm_ChachaPolyCt_memcmpOk

section
-- module Solutions.Q806S.Q789.Compose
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
-- module Solutions.Q806S.Q789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789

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

end Q789
end

section
-- module Solutions.Q806S.Q789.Fw.Compose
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
-- module Solutions.Q806S.Q789.Fw.Mem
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
-- module Solutions.Q806S.Q789.Fw.Exec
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

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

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

/-- `stp` of two doublewords, without write-back. -/
theorem stepStp (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, RwN (S b).mem ea 8) (hw2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b),
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
  · simp only [execInstPure, execStp, hal b, hea b, MemWidth.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `stp x29, x30, [sp, #off]!`. -/
theorem stepStpPre (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.PreIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hw1 : ∀ b, RwN (S b).mem (sp + off) 8) (hw2 : ∀ b, RwN (S b).mem (sp + off + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hno : (sp + off).toNat ≤ sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite (sp + off) 8, .memWrite (sp + off + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
    (fun b hb => by show (sp + off).toNat ≤ _; rw [hsp b] at hb; omega)
  · have e : evalAddrMode (S b) (.PreIndex .sp off) = (sp + off, some (.sp, sp + off)) := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, MemWidth.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, CpuState.writeReg64,
      hpc b]
  · have e : (evalAddrMode (S b) (.PreIndex .sp off)).1 = sp + off := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, pairMemWidth, MemWidth.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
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
-- module Solutions.Q806S.Q789.Fw.Nest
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

end Q789
end

section
-- module Solutions.Q806S.Q789.Fw.Call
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
-- module Solutions.Q806S.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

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

/-- `add xd, sp, #imm` (`mov x29, sp` with `imm = 0`). -/
theorem exec_addfromsp (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add, hd]

theorem exec_subfromsp (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_sub, hd]

/-- `mov sp, xn`. -/
theorem exec_movsp (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD .sp (.gpr n) 0#12 false) s
      = { s with sp := s.regs.read n, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add, hn]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_add]

/-- `and sp, xn, #mask`. -/
theorem exec_andsp (s : State) (n : BitVec 5) (mask : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .AND .sp (.gpr n) mask) s
      = { s with sp := s.regs.read n &&& mask, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn]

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

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_nop (s : State) : execInstPure .nop s = { s with pc := s.pc + 4#64 } := rfl

theorem exec_adr (s : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) s
      = { s with regs := s.regs.write d (s.pc + off), pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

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

/-- The bytes `[base + o, base + o + n)` lie in the stack below `sp0 = base + top`. -/
theorem inSet_frame (lo base : BitVec 64) (top o n : Nat) (hon : o + n ≤ top)
    (hb : lo.toNat ≤ base.toNat) (ht : base.toNat + top < 2 ^ 64) :
    InSet (stackBelow lo (base + BitVec.ofNat 64 top)) (base + BitVec.ofNat 64 o) n := by
  intro i hi
  unfold stackBelow
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of _ _ (by omega),
    toNat_add_of _ _ (by omega)]
  omega

theorem rwN_frame {m : Memory} (lo base : BitVec 64) (top o n : Nat) (hon : o + n ≤ top)
    (hb : lo.toNat ≤ base.toNat) (ht : base.toNat + top < 2 ^ 64)
    (h : ∀ a, stackBelow lo (base + BitVec.ofNat 64 top) a → IsRw m a) :
    RwN m (base + BitVec.ofNat 64 o) n :=
  fun i hi => h _ (inSet_frame lo base top o n hon hb ht i hi)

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

end Q789.SealErr
end

section
-- module Solutions.Q806S.Q789.SealErrPre
/-!
# q789 seal error path: from the wrapper's entry to the static's `cmp x4, x25`

Both runs execute the wrapper `aead_chacha20_poly1305_sealv` (frame, the tag length byte, the
two stack arguments, the call) and the static `chacha20_poly1305_sealv`'s prologue (frame, the
callee-saved registers, `sp` aligned to 64, `tag_len` reloaded into `x25`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem nfk (base : BitVec 64) (o j : Nat) :
    base + BitVec.ofNat 64 o + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b04#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid0 s lo b2 tl V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b04#64 11012 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b08#64 11016 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b0c#64 11020 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b10#64 11024 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b14#64 11028 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b18#64 11032 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b1c#64 11036 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b20#64 11040 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b24#64 11044 (.bl 0x40#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b28#64, pc := 0x1003b64#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b28#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x1003b68#64 11112 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x1003b6c#64 11116 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x1003b70#64 11120 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x1003b74#64 11124 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x1003b84#64 11140 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (rw' b 112 8 (by omega)))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64, read64_write64_same]
  refine hcont _ ⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 300000 in
theorem branches {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (tl tg nl : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (hm : Mid0 s lo b2 tl V)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hx4 : ∀ b, (s b).regs.read 4#5 = BitVec.ofNat 64 tg)
    (hx7 : ∀ b, (s b).regs.read 7#5 = BitVec.ofNat 64 nl)
    (htg : tg < 2 ^ 64) (htl : tl < 2 ^ 64) (hnl : nl < 2 ^ 64) (hbad : tg < tl ∨ nl ≠ 12)
    (hcont : ∀ (U : Bool → State) (reason line : Nat), AtPut s lo b2 tl reason line U →
      Reach k s U Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  -- cmp x4, x25
  refine stepA 0x1003b8c#64 11148 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 25#5) .LSL 0)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd, pc := 0x1003b90#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) hm.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl, hm.x4 b, hx4 b, hm.fr.x25 b, hm.pc b]
    try rfl
  have hc : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd
      = decide (tl ≤ tg) := by
    simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htg, Nat.mod_eq_of_lt htl]
  by_cases hlt : tl ≤ tg
  · -- b.cs taken
    have hc' := hc
    simp only [hlt, decide_true] at hc'
    refine stepA 0x1003b90#64 11152 (.bCond .CS 0x20#64)
      (fun _ t => { t with pc := t.pc + 0x20#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [if_pos hc']
    have hnl12 : nl ≠ 12 := by omega
    refine stepA 0x1003bb0#64 11184 (.addSubImm .W64 .SUBS .xzr (.gpr 7#5) 0x00c#12 false)
      (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 nl) (~~~((0x00c#12).zeroExtend 64)) true).snd, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_cmpi _ _ _ rfl, hm.x7 b, hx7 b]
    have hz : ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 nl) (~~~((0x00c#12).zeroExtend 64)) true).snd = true := by
      simp only [ConditionHolds, addWC_z]
      rw [show (0x00c#12).zeroExtend 64 = BitVec.ofNat 64 12 from rfl]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl] at this
      omega
    refine stepA 0x1003bb4#64 11188 (.bCond .NE 0x54#64)
      (fun _ t => { t with pc := t.pc + 0x54#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [if_pos hz]
    refine stepA 0x1003c08#64 11272 (.nop)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_nop _) ?_
    refine stepA 0x1003c0c#64 11276 (.adr false (.gpr 3#5) 0xffffffffffffc6ba#64)
      (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffc6ba#64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
    refine stepA 0x1003c10#64 11280 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003c14#64 11284 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
    refine stepA 0x1003c18#64 11288 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x79#16 0)
      (fun _ t => { t with regs := t.regs.write 2#5 ((0x79#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003c1c#64 11292 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x80#16 0)
      (fun _ t => { t with regs := t.regs.write 4#5 ((0x80#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003c20#64 11296 (.bl 0x1318#64)
      (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x1318#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
    refine hcont _ 121 128 ⟨⟨fun b => hm.fr.good b, fun b => hm.fr.il b, fun b => hm.fr.sp b,
      fun b => hm.fr.st b, fun b => hm.fr.dit b, fun b => hm.fr.tp b, fun b => hm.fr.fpsr b,
      fun b => hm.fr.excl b, fun b => hm.fr.os b, fun b => hm.fr.vregs b, ?_, ?_, ?_,
      fun b => hm.fr.mem b, fun b => hm.fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b i h1 h2 h3
      have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
        n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), ↓reduceIte]
      exact hm.fr.keep b i h1 h2 h3
    all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · exact hm.fr.x25 b
    · exact hm.fr.x29 b
    · exact hm.fr.x31 b
    all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]
  · -- b.cs not taken
    have hc' := hc
    simp only [hlt, decide_false] at hc'
    refine stepA 0x1003b90#64 11152 (.bCond .CS 0x20#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [if_neg (by simp [hc'])]
    refine stepA 0x1003b94#64 11156 (.nop)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_nop _) ?_
    refine stepA 0x1003b98#64 11160 (.adr false (.gpr 3#5) 0xffffffffffffc72e#64)
      (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffc72e#64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
    refine stepA 0x1003b9c#64 11164 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003ba0#64 11168 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
    refine stepA 0x1003ba4#64 11172 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x67#16 0)
      (fun _ t => { t with regs := t.regs.write 2#5 ((0x67#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003ba8#64 11176 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x7c#16 0)
      (fun _ t => { t with regs := t.regs.write 4#5 ((0x7c#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003bac#64 11180 (.b 0x74#64)
      (fun _ t => { t with pc := t.pc + 0x74#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_b _ _) ?_
    refine stepA 0x1003c20#64 11296 (.bl 0x1318#64)
      (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x1318#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
    refine hcont _ 103 124 ⟨⟨fun b => hm.fr.good b, fun b => hm.fr.il b, fun b => hm.fr.sp b,
      fun b => hm.fr.st b, fun b => hm.fr.dit b, fun b => hm.fr.tp b, fun b => hm.fr.fpsr b,
      fun b => hm.fr.excl b, fun b => hm.fr.os b, fun b => hm.fr.vregs b, ?_, ?_, ?_,
      fun b => hm.fr.mem b, fun b => hm.fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b i h1 h2 h3
      have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
        n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), ↓reduceIte]
      exact hm.fr.keep b i h1 h2 h3
    all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · exact hm.fr.x25 b
    · exact hm.fr.x29 b
    · exact hm.fr.x31 b
    all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]

end Q789.SealErr
end

section
-- module Solutions.Q806S.Q789.SealErrPost
/-!
# q789 seal error path: from `ERR_put_error`'s return to the wrapper's return
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epilogue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x1003c24#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, Slots (s b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30#5 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hQ : ∀ S', Fin s T S' → Q S') :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [show (s b).regs.read 30 = (s b).regs.read 30#5 from rfl, hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov w0, wzr
  refine stepA 0x1003c24#64 11300 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov sp, x29
  refine stepA 0x1003c28#64 11304 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl]
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte, hx29 b]
  refine stepLdp 0x1003c2c#64 11308 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1003c30#64 11312 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x1003c34#64 11316 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1003c38#64 11320 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1003c3c#64 11324 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1003c40#64 11328 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x1003c44#64 11332 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  -- ldp x29, x30, [sp, #32]
  refine stepLdp 0x1003b28#64 11048 29#5 30#5 (.Offset .sp 0x20#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (hne _ (by decide))
    (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 (0 + 96) + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  -- add sp, sp, #0x30
  refine stepA 0x1003b2c#64 11052 (.addSubImm .W64 .ADD .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 144, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 144 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl, nfk]
  -- ret
  refine stepA 0x1003b30#64 11056 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  have hpc' : ∀ b, (s b).regs.read 30#5 = (s b).regs.read 30#5 := fun _ => rfl
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat = 0 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 0#5 (by decide), n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q789.SealErr
end

section
-- module Solutions.Q806S.Q789.SealErr2Loop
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
  rw [rd_write, if_neg h]

theorem rd_same (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem ofNat_sum_take (lens : List Nat) (d : Nat) (h : d < lens.length) :
    BitVec.ofNat 64 (lens[d]'h) + BitVec.ofNat 64 (lens.take d).sum
      = BitVec.ofNat 64 (lens.take (d + 1)).sum := by
  rw [← List.take_concat_get h, List.concat_eq_append, List.sum_append, List.sum_singleton, BitVec.ofNat_add,
    BitVec.add_comm]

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
-- module Solutions.Q806S.Q789.SealErr2Pre
/-!
# q789 seal method: the prologue again, remembering `x1`, `x2` and the frame bytes at `b2 + 96`

A copy of `Q789.SealErr.prologue` whose continuation also receives the iovec arguments `x1`, `x2`
(untouched by the prologue) and the writability of the frame (`Mid02`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue2 {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b04#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid02 s lo b2 tl V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b04#64 11012 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b08#64 11016 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b0c#64 11020 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b10#64 11024 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b14#64 11028 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b18#64 11032 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b1c#64 11036 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b20#64 11040 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b24#64 11044 (.bl 0x40#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b28#64, pc := 0x1003b64#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b28#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x1003b68#64 11112 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x1003b6c#64 11116 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x1003b70#64 11120 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x1003b74#64 11124 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x1003b84#64 11140 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (rw' b 112 8 (by omega)))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64, read64_write64_same]
  refine hcont _ ⟨⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q789.SealErr2
end

section
-- module Solutions.Q806S.Q789.SealErr2Path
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

theorem exec_movx0 (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_lsl3 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 3), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem exec_movimm (s : State) (d : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ORR (.gpr d) .xzr imm) s
      = { s with regs := s.regs.write d imm, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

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

theorem ne12_false :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd
      = false := by
  simp only [ConditionHolds, addWC_z]
  decide

end Q789.SealErr2
end

section
-- module Solutions.Q806S.Q789.SealErr2
/-!
# q789: `seal_err2_chacha`, the "input too large" error path of the ChaCha20 seal method

The two runs execute the wrapper and the static's prologue (`prologue2`), pass both checks, load
`x19`, `x20`, sum the iovec lengths (`sum_loop`) and, the sum being at least `2^38 - 64`, call
`ERR_put_error(30, 0, 117, file, 140)` (`branches2`, `tail2`); from there the proof is that of
`seal_err_chacha` (the put via `reach_call`, the epilogue), with `x19`, `x20` among the secrets
at the call (`secP2`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

end Q789.SealErr2
end

section
-- module Solutions.Q806S.Q791.OpenErrBase
/-!
# q791 open error paths: from the wrapper's entry to the static's `cmp x4, #12`

Both runs execute the wrapper `aead_chacha20_poly1305_openv_detached` (0x1003b34: frame, the tag
length byte, the two stack arguments, the call) and the static
`chacha20_poly1305_openv_detached`'s prologue (0x100429c: frame, the callee-saved registers,
`sp` aligned to 64). A copy of `Q789.SealErr.prologue` at the open method's addresses.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

theorem ne_ra {pc x : BitVec 64} (h : RA x) (h1 : pc ≠ 0x1005a50#64) (h2 : pc ≠ 0x1005cb0#64) :
    pc ≠ x := by
  rcases h with rfl | rfl
  · exact h1
  · exact h2

theorem returnSites_open : returnSites (glueOpenAddr .chacha) = [0x1005a50#64, 0x1005cb0#64] := by
  decide +kernel

theorem ra_of_mem {x : BitVec 64} (h : x ∈ returnSites (glueOpenAddr .chacha)) : RA x := by
  rw [returnSites_open] at h
  simpa [RA] using h

theorem slots_congr {s : State} {b2 : BitVec 64} {tl : Nat} {m m' : Memory}
    (h : Slots s b2 tl m) (hb : b2.toNat + 144 < 2 ^ 64)
    (hm : ∀ a, InRange b2 144 a → m'.read8 a = m.read8 a) : Slots s b2 tl m' := by
  have r : ∀ o : Nat, o + 8 ≤ 144 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o ho
    refine read64_congr (P := InRange b2 144) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88, h112, h128, h136⟩ := h
  exact ⟨(r 0 (by omega)).trans h0, (r 8 (by omega)).trans h8, (r 16 (by omega)).trans h16,
    (r 24 (by omega)).trans h24, (r 32 (by omega)).trans h32, (r 40 (by omega)).trans h40,
    (r 48 (by omega)).trans h48, (r 56 (by omega)).trans h56, (r 64 (by omega)).trans h64,
    (r 72 (by omega)).trans h72, (r 80 (by omega)).trans h80, (r 88 (by omega)).trans h88,
    (r 112 (by omega)).trans h112, (r 128 (by omega)).trans h128, (r 136 (by omega)).trans h136⟩

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b34#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid0 s lo b2 tl V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b34#64 11060 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b38#64 11064 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b3c#64 11068 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b40#64 11072 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b44#64 11076 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b48#64 11080 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b4c#64 11084 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b50#64 11088 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b54#64 11092 (.bl 0x748#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b58#64, pc := 0x100429c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x100429c#64 12956 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b58#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b58#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x10042a0#64 12960 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x10042a4#64 12964 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x10042a8#64 12968 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x10042ac#64 12972 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x10042b0#64 12976 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x10042b4#64 12980 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x10042b8#64 12984 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x10042bc#64 12988 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  refine hcont _ ⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.OpenErrLoop
/-!
# q791 open method: the loop summing the iovec lengths (0x10042ec-0x10042fc)

```
0x10042ec  ldr  x11, [x1, x10]
0x10042f0  subs x9, x9, #0x18
0x10042f4  add  x10, x10, #0x18
0x10042f8  add  x8, x11, x8
0x10042fc  b.ne 0x10042ec
```

`sum_loop`: from the loop head with `x8 = 0`, `x9 = 24 n`, `x10 = 16`, `x1 = at`, the two runs
reach 0x1004300 with `x8` the (wrapping) sum of the `n` length words at `at + 24 j + 16`,
everything else unchanged except `x9`, `x10`, `x11` and the flags.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

theorem pc_back : (0x10042ec#64 + 4#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64)
    = 0x10042ec#64 := by decide

theorem ea_regoff (s : State) (at_ : BitVec 64) (d : Nat) (h1 : s.regs.read 1#5 = at_)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 (24 * d + 16)) :
    evalAddrMode s (.RegOffset (.gpr 1#5) (.gpr 10#5) .UXTX 0)
      = (at_ + BitVec.ofNat 64 (24 * d + 16), none) := by
  simp only [evalAddrMode, extendVal, CpuState.readReg64, h1, h10, BitVec.shiftLeft_zero]
  rfl

/-- The loop, by induction on the number `m` of entries left. -/
theorem sum_loop_aux {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64)
    (hra : ∀ b, (s₀ b).regs.read 30 ∉
      [0x10042ec#64, 0x10042f0#64, 0x10042f4#64, 0x10042f8#64, 0x10042fc#64]) :
    ∀ (m d : Nat) (S : Bool → State), d + m = lens.length → 0 < m → Good S →
    (∀ b, (S b).pc = 0x10042ec#64) →
    (∀ b, (S b).regs.read 1#5 = at_) →
    (∀ b, (S b).regs.read 8#5 = BitVec.ofNat 64 (lens.take d).sum) →
    (∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * m)) →
    (∀ b, (S b).regs.read 10#5 = BitVec.ofNat 64 (24 * d + 16)) →
    (∀ b j (h : j < lens.length), (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h)) →
    (∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1004300#64 }) Q) →
    Reach k s₀ S Q := by
  intro m
  induction m with
  | zero => intro d S _ h; omega
  | succ m ih =>
  intro d S hdm _ hg hpc hx1 hx8 hx9 hx10 hmem hcont
  have hd : d < lens.length := by omega
  have hne : ∀ b (pc : BitVec 64),
      pc ∈ [0x10042ec#64, 0x10042f0#64, 0x10042f4#64, 0x10042f8#64, 0x10042fc#64] →
      pc ≠ (s₀ b).regs.read 30 :=
    fun b pc hm h => hra b (h ▸ hm)
  -- ldr x11, [x1, x10]
  refine step 0x10042ec#64 13036
    (.ldr .W64 .X64 false (.gpr 11#5) (.RegOffset (.gpr 1#5) (.gpr 10#5) .UXTX 0))
    [.memRead (at_ + BitVec.ofNat 64 (24 * d + 16)) 8]
    (fun _ t => { t with
      regs := t.regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd)),
      pc := 0x10042ec#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) hg hpc (fun b => hne b _ (by simp))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldr _ .W64 .X64 11#5 _ (at_ + BitVec.ofNat 64 (24 * d + 16))
      (BitVec.ofNat 64 (lens[d]'hd)) rfl rfl (ea_regoff _ _ _ (hx1 b) (hx10 b)) (hmem b d hd).1
      (by simp only [ldVal, Mem.readSized]; exact (hmem b d hd).2), hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hg b).2.2 rfl
      (by rw [ea_regoff _ _ _ (hx1 b) (hx10 b)]) (hmem b d hd).1
  -- subs x9, x9, #0x18
  refine stepA 0x10042f0#64 13040 (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 9#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 9#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hne b _ (by simp)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x10, x10, #0x18
  refine stepA 0x10042f4#64 13044 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 10#5 + (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hne b _ (by simp)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- add x8, x11, x8
  refine stepA 0x10042f8#64 13048 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 11#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 11#5 + t.regs.read 8#5),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hne b _ (by simp)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- the flags: `x9` was `24 (m + 1)`
  have e9 : ∀ b, ((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 9#5
      = BitVec.ofNat 64 (24 * (m + 1)) := by
    intro b; rw [rd_ne _ _ _ _ (by decide), hx9 b]
  have hz := ne_flag m (by omega)
  have e8 : ∀ (r : RegFile), r.read 11#5 = BitVec.ofNat 64 (lens[d]'hd) →
      r.read 8#5 = BitVec.ofNat 64 (lens.take d).sum →
      r.read 11#5 + r.read 8#5 = BitVec.ofNat 64 (lens.take (d + 1)).sum := by
    intro r h11 h8
    rw [h11, h8, ofNat_sum_take]
  have r11 : ∀ b (v w : BitVec 64), ((((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).write
      9#5 v).write 10#5 w).read 11#5 = BitVec.ofNat 64 (lens[d]'hd) := by
    intro b v w
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_same]
  have r8 : ∀ b, ((((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).write 9#5
      (((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 9#5 - (0x018#12).zeroExtend 64)).write
      10#5 (((((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).write 9#5
      (((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 9#5 - (0x018#12).zeroExtend 64)).read 10#5
        + (0x018#12).zeroExtend 64))).read 8#5 = BitVec.ofNat 64 (lens.take d).sum := by
    intro b
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx8 b]
  by_cases hm : m = 0
  · subst hm
    refine stepA 0x10042fc#64 13052 (.bCond .NE 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hne b _ (by simp)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_neg (by decide)]
    refine hcont _ _ (fun b i h8 h9 h10 h11 => ?_) (fun b => ?_)
    · dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]
    · dsimp only
      rw [rd_same, e8 _ (r11 b _ _) (r8 b), show d + 1 = lens.length by omega, List.take_length]
  · refine stepA 0x10042fc#64 13052 (.bCond .NE 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hne b _ (by simp)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_pos (decide_eq_true hm)]
    refine ih (d + 1) _ (by omega) (by omega) hg (fun b => pc_back) (fun b => ?_) (fun b => ?_)
      (fun b => ?_) (fun b => ?_) hmem (fun R ps hR h8 => hcont R ps (fun b i h8 h9 h10 h11 => ?_) h8)
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        rd_ne _ _ _ _ (by decide), hx1 b]
    · dsimp only
      rw [rd_same, e8 _ (r11 b _ _) (r8 b)]
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_same, e9 b]
      rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_same, rd_ne _ _ _ _ (by decide),
        rd_ne _ _ _ _ (by decide), hx10 b,
        show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add,
        show 24 * d + 16 + 24 = 24 * (d + 1) + 16 by omega]
    · rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]

/-- The loop summing the iovec lengths: from 0x10042ec with `x8 = 0`, `x9 = 24 n`, `x10 = 16`,
`x1 = at` (n ≥ 1 entries whose length words, at `at + 24 j + 16`, are readable and hold `lens`),
both runs reach 0x1004300 with `x8` the sum, memory and all other state unchanged except `x9`,
`x10`, `x11` and the flags. -/
theorem sum_loop {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64) (hpos : 0 < lens.length)
    (hra : ∀ b, (s₀ b).regs.read 30 ∉
      [0x10042ec#64, 0x10042f0#64, 0x10042f4#64, 0x10042f8#64, 0x10042fc#64])
    (hg : Good S) (hpc : ∀ b, (S b).pc = 0x10042ec#64)
    (hx1 : ∀ b, (S b).regs.read 1#5 = at_)
    (hx8 : ∀ b, (S b).regs.read 8#5 = 0#64)
    (hx9 : ∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * lens.length))
    (hx10 : ∀ b, (S b).regs.read 10#5 = BitVec.ofNat 64 16)
    (hmem : ∀ b j (h : j < lens.length),
      (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h))
    (hcont : ∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1004300#64 }) Q) :
    Reach k s₀ S Q :=
  sum_loop_aux at_ lens hlen hra lens.length 0 S (by omega) hpos hg hpc hx1
    (fun b => by rw [hx8 b]; rfl) hx9 (fun b => by rw [hx10 b]) hmem hcont

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.OpenErrPath
/-!
# q791 open method: from the static's checks to `bl ERR_put_error` (0x1004838)

From `cmp x4, #12` (0x10042c0), the three error paths:
* `nonce_len ≠ 12`: `b.ne 0x1004328`, `ERR_put_error(30, 0, 121, file, 265)`;
* `in_tag_len ≠ tag_len` (`x24` loaded from the stack argument, the context's tag length byte):
  `b.ne 0x1004344`, `ERR_put_error(30, 0, 101, file, 270)`;
* the iovec lengths sum to at least `2^38 - 64`: `x19`, `x20` loaded, the loop `sum_loop`, `b.cc`
  not taken, `ERR_put_error(30, 0, 117, file, 282)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

theorem eq_of_lt64 (x : Nat) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 x)) true).snd
      = false := by
  simp only [ConditionHolds, addWC_z, decide_true]
  rfl

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.OpenErrFacts
/-!
# q791 open error paths: what the proof uses of the precondition

`api_facts` (registers, bounds, stack, context byte, public registers), the iovec facts (as for
seal, on `glueOpenShape`), and `ok_false`: on each error path the verdict `glueOpenOk` is false,
so the precondition's `glueOpenOk p s.mem = p.ok` forces `p.ok = false`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

/-- What the proof uses of `ApiPre`/`GluePre` for the open method, in one state. -/
theorem api_facts {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : State} (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p (glueOpenShape p) s)
    (hG : GluePre p s) :
    s.regs.read 0#5 = p.q ∧ s.regs.read 4#5 = BitVec.ofNat 64 p.nonce.2 ∧
    s.regs.read 6#5 = BitVec.ofNat 64 p.tag.2 ∧ p.tag.2 ≤ 2 ^ 48 ∧ p.nonce.2 ≤ 2 ^ 48 ∧
    p.stackLo.toNat + 24576 ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
    (∀ a, stackBelow p.stackLo s.sp a → IsRw s.mem a ∧ ¬ InImage a ∧ env.others a) ∧
    (∀ i, i < 16 → IsReadable s.mem (s.sp + BitVec.ofNat 64 i)) ∧
    IsRw s.mem (p.q + 0x238#64) ∧ ¬ env.others (p.q + 0x238#64) ∧
    (s.mem.read8 (p.q + 0x238#64)).toNat = p.tagLen ∧ p.tagLen ≤ 16 ∧
    (∀ i : BitVec 5, i.toNat < 7 → ¬ p.sec.regs i) ∧ ¬ p.sec.regs 30 := by
  obtain ⟨hHI, -, -, -, -, -, -, -, -, hargs, hbnd, -, -, -, -, -, -, -, -, -, -, hstkarg, hsecreg,
    h30, hstkok, hstkoth⟩ := hA
  obtain ⟨hobj, htl, htl16, -⟩ := hG
  have a0 := hargs.1 0 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have a4 := hargs.1 4 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have a6 := hargs.1 6 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have btag := hbnd p.tag (by simp [glueOpenShape, Shape.all])
  have bnon := hbnd p.nonce (by simp [glueOpenShape, Shape.all])
  obtain ⟨hq0, e, he, -, hine⟩ := hobj
  have hlive := ((hH.live _ _ _ _ _ _ _ hHI).2 e he)
  have hqq : p.q.toNat < 2 ^ 48 := by
    have := hine p.q ⟨hq0, by unfold InRange; simp [ctxSize]⟩
    unfold InRange at this; omega
  have hin : CtxObj p.q (p.q + 0x238#64) := by
    refine ⟨hq0, ?_⟩
    unfold InRange ctxSize
    rw [show (0x238#64 : BitVec 64) = BitVec.ofNat 64 568 from rfl, toNat_add_of _ _ (by omega)]
    omega
  have hr := hlive.2 _ (hine _ hin)
  refine ⟨by simpa [glueOpenShape] using a0, by simpa [glueOpenShape, len64] using a4,
    by simpa [glueOpenShape, len64] using a6, by simp at btag; omega, by simp at bnon; omega,
    hstkok.1, hstkok.2.1, fun a ha => ⟨(hstkok.2.2 a ha).1, (hstkok.2.2 a ha).2, hstkoth a ha⟩,
    fun i hi => (hstkarg _ ?_).2, hr.1, hr.2.1, ?_, htl16, fun i hi => hsecreg i (by
      simp [glueOpenShape]; omega) (by simp [glueOpenShape]; omega), h30⟩
  · show InRange s.sp (8 * ((glueOpenShape p).args.length - 8)) _
    simp only [glueOpenShape, List.length_cons, List.length_nil]
    have := hstkok.2.1
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  · simpa [ctxTagLenOff] using htl

variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}

theorem readLe_read64' (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem iov_args {s : State} (hA : ApiPre HInv EInv env p (glueOpenShape p) s) :
    s.regs.read 1#5 = p.iovAt ∧
      s.regs.read 2#5 = BitVec.ofNat 64 (p.iov.map fun v => v.2.2).length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a1 := hargs.1 1 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have a2 := hargs.1 2 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  refine ⟨by simpa [glueOpenShape] using a1, ?_⟩
  simpa [glueOpenShape, len64] using a2

theorem iov_bound {s : State} (hA : ApiPre HInv EInv env p (glueOpenShape p) s) :
    p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbnd, -⟩ := hA
  have := hbnd (p.iovAt, 24 * p.iov.length) (by simp [glueOpenShape, Shape.all, vecArrays])
  simpa using this

/-- The iovec length words, read from the states after the prologue. -/
theorem iov_facts_V {s V : Bool → State} {b2 : BitVec 64} {tl : Nat}
    (hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b)) (hG : ∀ b, GluePre p (s b))
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144) (hm : Mid0 s p.stackLo b2 tl V) :
    ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h) := by
  intro b j hj
  have hb := iov_bound (hA b)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hread, -, hall, -⟩ := hA b
  have hmemb : (p.iovAt, 24 * p.iov.length) ∈ (glueOpenShape p).all := by
    simp [glueOpenShape, Shape.all, vecArrays]
  have hmemr : (p.iovAt, 24 * p.iov.length) ∈ (glueOpenShape p).ins ++ (glueOpenShape p).arrays := by
    simp [glueOpenShape, vecArrays]
  have hjl : j < p.iov.length := by simpa using hj
  have inb : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + 16) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [nfk]
    unfold InBuf InRange
    rw [toNat_add_of _ _ (by omega)]
    constructor <;> dsimp only <;> omega
  have w := hm.fr.mem b
  constructor
  · exact canRead_r fun i hi => isReadable_congr ⟨w.perm _, w.vm _⟩ (hread _ hmemr _ (inb i hi))
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) x)
      (fun x hx => w.rd x hx) _ (fun i hi => by rw [← hsp b]; exact (hall _ hmemb _ (inb i hi)).2.1)]
    have e := ((hG b).2.2.2.1 j hjl).2.2
    rw [← readLe_read64'] at e
    have hlt := ((s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [List.getElem_map, BitVec.toNat_ofNat]
    omega

theorem len_readBytes (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem len_ct (m : Memory) (vs : List Iovec) :
    ((vs.map fun v => bufBytes m v.inBuf).flatten).length = (vs.map fun v => v.2.2).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
    rw [ih]
    simp [bufBytes, len_readBytes, Iovec.inBuf]

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.SealAsm1Base
/-!
# q791 `seal_asm1_chacha`: instruction and memory lemmas

Execution lemmas for the instructions of the assembly-kernel success path of
`chacha20_poly1305_sealv` that the error paths (q789) did not use (`mov xd, xm`, `cbz`/`cbnz`
taken, `ldp`/`stp` of `q` registers, loads from readable memory), and byte-level memory facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-! ## Execution -/

theorem exec_movr (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm]

theorem exec_cbz_z (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem exec_cbnz_nz (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem exec_cbnz_z (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldr x_d` of a doubleword from readable memory, without write-back. -/
theorem stepLdrR (pcv : BitVec 64) (o : Nat) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea 8 = true)
    (hv : ∀ b, (S b).mem.read64 ea = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) .W64 .X64 d addr ea (v b) hd (hal b) (hea b) (hr b)
      (by simp only [ldVal, Mem.readSized, hv b]), hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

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

theorem read8_write64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

theorem read8_write32_in (m : Memory) (a : BitVec 64) (v : BitVec 32) (i : Nat) (hi : i < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write32
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

theorem readLe_zero : ∀ (n : Nat) (m : Memory) (a : BitVec 64), Zero m a n → readLe m a n = 0
  | 0, _, _, _ => rfl
  | n + 1, m, a, h => by
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    have ih := readLe_zero n m (a + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 i])
    simp only [readLe, h0, ih]
    rfl

theorem zero_write32 (m : Memory) (a : BitVec 64) : Zero (m.write32 a 0#32) a 4 := by
  intro i hi
  rw [read8_write32_in _ _ _ _ hi]
  simp

theorem zero_congr {m m' : Memory} {a : BitVec 64} {n : Nat} (h : Zero m a n)
    (hk : ∀ i, i < n → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    Zero m' a n := fun i hi => (hk i hi).trans (h i hi)

/-- A byte at offset `o` from `base` is apart from an 8-byte write at offset `o'`. -/
theorem r8w64 (m : Memory) (base v : BitVec 64) (o o' : Nat) (h : o < o' ∨ o' + 8 ≤ o)
    (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write64 (base + BitVec.ofNat 64 o') v).read8 (base + BitVec.ofNat 64 o)
      = m.read8 (base + BitVec.ofNat 64 o) := by
  have := apart_nat base o 1 o' 8 (by omega) (by omega) (by omega) 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact read8_write64_off _ _ _ _ this

/-! ## Conditions -/

theorem cond_cc (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (x < y) := by
  simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : y ≤ x
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

theorem cond_hi (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (y < x) := by
  simp only [ConditionHolds, addWC_c, addWC_z, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  have e : (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    · rintro rfl; rfl
  by_cases h1 : y ≤ x <;> by_cases h2 : x = y <;> simp [h1, h2, e] <;> omega

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Call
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

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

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

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Pre
/-!
# q791 `seal_asm1_chacha`: the two prologues, remembering what the success path needs

A copy of `Q789.SealErr2.prologue2` whose continuation also receives `x0` (the key's address
`q + 8`), `x5` (`out_tag_len`), `x6` (the nonce) and the two stack-passed words the wrapper copied
to `b2 + 96`, `b2 + 104` (the AD array and its length) (`Mid03`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue3 {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b04#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid03 s lo b2 tl q V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b04#64 11012 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b08#64 11016 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b0c#64 11020 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b10#64 11024 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b14#64 11028 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b18#64 11032 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b1c#64 11036 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b20#64 11040 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b24#64 11044 (.bl 0x40#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b28#64, pc := 0x1003b64#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b28#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x1003b68#64 11112 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x1003b6c#64 11116 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x1003b70#64 11120 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x1003b74#64 11124 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x1003b84#64 11140 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (rw' b 112 8 (by omega)))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64, read64_write64_same]
  refine hcont _ ⟨⟨⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rw [hq0 b]; rfl
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (disch := omega) only [r64w64, read64_write64_same]

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Branch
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

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

theorem exec_bcond_f (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = false) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + 4#64 } := by
  rw [exec_bcond, h]; rfl

theorem reach_norm {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (S' : Bool → State) (h : ∀ b, S b = S' b) (r : Reach k s₀ S' Q) : Reach k s₀ S Q := by
  rw [show S = S' from funext h]; exact r

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Key
/-!
# q791 `seal_asm1_chacha`: the key copy and the nonce `memmove` (0x1003c7c → 0x1003ca4)

`ldp q0, q1, [x0]` loads the key from the context, `str wzr, [sp, #0x290]` zeroes the counter,
`stp q0, q1, [sp, #0x270]` stores the key in the data block, and `memmove(sp + 0x294, nonce, 12)`
copies the nonce.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

theorem vread_write_ne (vf : VRegFile) (i j : BitVec 5) (v : BitVec 128) (h : i ≠ j) :
    (vf.write j v).read i = vf.read i := by
  simp only [VRegFile.read, VRegFile.write, h, if_false]

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Tail
/-!
# q791 `seal_asm1_chacha`: the tag copy, `*out_tag_len`, and the epilogue (0x10041d4 → return)

`ldp x8, x0, [sp, #0x60]` (the cell and the tag pointer), `cmp x25, #0x11; b.cs` (not taken: the
tag length is at most 16), `cbz x25` (no copy for an empty tag), `memmove(out_tag, sp + 0x270,
tag_len)`, `mov w0, #1; str x25, [x8]`, `b 0x1003c28`, and the static's and the wrapper's
epilogues (`epilogue1`: q789's `epilogue` from 0x1003c28, keeping `x0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epilogue1 {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x1003c28#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, Slots (s b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30#5 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hQ : ∀ S', Fin1 s T S' → Q S') :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [show (s b).regs.read 30 = (s b).regs.read 30#5 from rfl, hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov sp, x29
  refine stepA 0x1003c28#64 11304 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl, hx29 b]
  refine stepLdp 0x1003c2c#64 11308 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1003c30#64 11312 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x1003c34#64 11316 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1003c38#64 11320 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1003c3c#64 11324 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1003c40#64 11328 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x1003c44#64 11332 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  -- ldp x29, x30, [sp, #32]
  refine stepLdp 0x1003b28#64 11048 29#5 30#5 (.Offset .sp 0x20#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (hne _ (by decide))
    (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 (0 + 96) + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  -- add sp, sp, #0x30
  refine stepA 0x1003b2c#64 11052 (.addSubImm .W64 .ADD .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 144, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 144 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl, nfk]
  -- ret
  refine stepA 0x1003b30#64 11056 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  have hpc' : ∀ b, (s b).regs.read 30#5 = (s b).regs.read 30#5 := fun _ => rfl
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h2
    have n : ∀ j : BitVec 5, 18 < j.toNat → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]


theorem isReadable_of_isRw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Facts
/-!
# q791 `seal_asm1_chacha`: facts from the method's precondition

The argument registers and stack slots, the context's key bytes, the argument arrays and their
contents, and the buffers the leaf calls receive.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

theorem inBuf_add {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 48) {i : Nat} (hi : i < x.2) :
    InBuf x (x.1 + BitVec.ofNat 64 i) := by
  unfold InBuf InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem read64_of_readLe {m : Memory} {a : BitVec 64} {n : Nat} (h : readLe m a 8 = n) :
    m.read64 a = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hlt := (m.read64 a).isLt
  rw [readLe_read64, h] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem iov_vals (hG : GluePre p s0) {v : Iovec} (hv : p.iov = [v]) :
    s0.mem.read64 (p.iovAt + BitVec.ofNat 64 0) = v.1 ∧
      s0.mem.read64 (p.iovAt + BitVec.ofNat 64 8) = v.2.1 ∧
      s0.mem.read64 (p.iovAt + BitVec.ofNat 64 16) = BitVec.ofNat 64 v.2.2 := by
  obtain ⟨h1, h2, h3⟩ := hG.2.2.2.1 0 (by simp [hv])
  simp only [hv, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add] at h1 h2 h3
  refine ⟨?_, ?_, read64_of_readLe h3⟩
  · rw [read64_of_readLe h1]; simp
  · rw [read64_of_readLe h2]; simp

theorem ad_vals (hG : GluePre p s0) {a : Buf} (ha : p.adv = [a]) :
    s0.mem.read64 (p.advAt + BitVec.ofNat 64 0) = a.1 ∧
      s0.mem.read64 (p.advAt + BitVec.ofNat 64 8) = BitVec.ofNat 64 a.2 := by
  obtain ⟨h1, h2⟩ := hG.2.2.2.2.1 0 (by simp [ha])
  simp only [ha, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add] at h1 h2
  refine ⟨?_, read64_of_readLe h2⟩
  rw [read64_of_readLe h1]; simp

end

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Base
/-!
# q791 `open_asm1_chacha`: the invariant of the assembly-kernel path, leaf calls

`OHyp p s b2`: facts about the open method's entry states. `OGen p s b2 X`: what every state of the
path keeps (frame slots of `Q791.OpenErr.Slots`, `x24 = tag_len`, `x29`, `sp`, memory written only
in the method's write set). `oreach_leaf` runs a leaf call in lockstep from an `OGen` state. Copies
of the `Q791.SealAsm1` versions for the open method's frame.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

theorem OHyp.f3 (H : OHyp p s b2) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := SealAsm1.sp3_facts (by have := H.lo; omega)

/-- Stack bytes below `sp3 + 688` (the static's frame below its saved registers) are in the stack
below the method's entry `sp`, away from the saved registers. -/
theorem OHyp.lowS (H : OHyp p s b2) {a : BitVec 64} (h1 : p.stackLo.toNat ≤ a.toNat)
    (h2 : a.toNat < (sp3 b2).toNat + 688) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a ∧ ¬ InRange b2 144 a := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold stackBelow InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem OHyp.gw (H : OHyp p s b2) (b : Bool) {a : BitVec 64}
    (h : stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a) : GW p (glueOpenShape p) (s b) a :=
  Or.inl (by rw [H.sp b]; exact h)

/-- The bytes `[sp3 + o, sp3 + o + n)`, `o + n ≤ 688`. -/
theorem OHyp.frame (H : OHyp p s b2) (o n : Nat) (h : o + n ≤ 688) (i : Nat) (hi : i < n) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange b2 144 (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have := H.f3
  have := H.lo
  have := H.h48
  apply H.lowS
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem OGen.envOk {U : Bool → State} (H : OHyp p s b2) (hG : OGen p s b2 U) (b : Bool) :
    EnvOk (U b) :=
  (hG.mem b).envOk (H.gwI b) (hG.tp b) (H.env b)

/-- A leaf call from a `OGen` state, in lockstep. -/
theorem oreach_leaf {α : Type} {entry : BitVec 64} {sh : PlainArgs α → PlainShape}
    {pre : PlainArgs α → State → Prop} {secOut : PlainArgs α → State → Secrets}
    {post : PlainArgs α → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre secOut post) (a : PlainArgs α)
    (H : OHyp p s b2) {U : Bool → State} (hG : OGen p s b2 U) (hpcU : ∀ b, (U b).pc = entry)
    (ret : BitVec 64) (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites entry)
    (hne : entry ≠ ret) (hlo : a.stackLo = p.stackLo)
    (hpre : ∀ b, PlainPre a.sec a.stackLo (sh a) (U b) ∧ pre a (U b))
    (hlow : LowEq a.sec (U false) (U true))
    (h31 : ¬ p.sec.regs 31 → ¬ (secOut a (U false)).regs 31)
    (hfp : ∀ b c, PlainOut (sh a) c → GW p (glueOpenShape p) (s b) c ∧ ¬ InRange b2 144 c)
    (hcont : ∀ T : Bool → State, OGen p s b2 T → (∀ b, (T b).pc = ret) →
      (∀ b, PlainPost a.stackLo (sh a) (U b) (T b) ∧ post a (U b) (T b)) → Reach k s T Q) :
    Reach k s U Q := by
  have f3 := H.f3
  have hlo2 := H.lo
  have h48 := H.h48
  have hspU : ∀ b, (U b).sp.toNat < (s b).sp.toNat := fun b => by
    rw [hG.sp b, H.sp b, toNat_add_of _ _ (by omega)]; omega
  -- the call's footprint
  have hfp' : ∀ b c, (PlainOut (sh a) c ∨ stackBelow a.stackLo (U b).sp c) →
      GW p (glueOpenShape p) (s b) c ∧ ¬ InRange b2 144 c := by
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
    fun h => treg 31 (h31 h), fun b => ?_,
    fun b => ((hpp b).1.2.2.2.1 29#5 (by decide) (by decide)).trans (hG.x29 b),
    fun b => ((hpp b).1.2.2.2.1 24#5 (by decide) (by decide)).trans (hG.x24 b)⟩
    (fun b => by rw [(hpp b).1.2.1, hx30 b]) (fun b => (hpT b).2.2)
  · refine ⟨fun x => ((hpp b).2.2.1 x trivial).1.trans ((hG.mem b).perm x),
      fun x => ((hpp b).2.2.1 x trivial).2.trans ((hG.mem b).vm x), fun x hx => ?_⟩
    exact ((hpp b).2.1 x (fun h => hx (hfp' b x h).1)).2.2.trans ((hG.mem b).rd x hx)
  · exact OpenErr.slots_congr (hG.slot b) (by omega)
      (fun x hx => ((hpp b).2.1 x (fun h => (hfp' b x h).2 hx)).2.2)


theorem OHyp.toNat (H : OHyp p s b2) (o : Nat) (h : o < 688) :
    (sp3 b2 + BitVec.ofNat 64 o).toNat = (sp3 b2).toNat + o := by
  have := H.f3
  have := H.lo
  have := H.h48
  exact toNat_add_of _ _ (by omega)

theorem OHyp.inA (H : OHyp p s b2) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    InSet (OGA p s b2 b) (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  ⟨H.gw b (H.frame o n h i hi).1, (H.frame o n h i hi).2⟩

theorem OHyp.rwS (H : OHyp p s b2) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    RwN (s b).mem (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  (H.stk b _ (H.frame o n h i hi).1).1

/-- A frame byte `sp3 + o + i` lies outside the frame range `[sp3 + o', sp3 + o' + n)`. -/
theorem OHyp.nin (H : OHyp p s b2) {o i o' n : Nat} (hoi : o + i < 688) (ho' : o' < 688)
    (h : o + i < o' ∨ o' + n ≤ o + i) :
    ¬ InRange (sp3 b2 + BitVec.ofNat 64 o') n (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [nfk, H.toNat _ hoi, H.toNat _ ho']
  omega

/-- A frame byte is not below `sp3`. -/
theorem OHyp.nsb (H : OHyp p s b2) {o i : Nat} (hoi : o + i < 688) :
    ¬ stackBelow p.stackLo (sp3 b2) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold stackBelow
  rw [nfk, H.toNat _ hoi]
  omega

/-- A byte of a frame buffer. -/
theorem OHyp.inBufFr (H : OHyp p s b2) {o n : Nat} (h : o + n ≤ 688) {a : BitVec 64}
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

/-- The bytes `[sp3 + o, sp3 + o + m)` lie in `[sp3 + o', sp3 + o' + n)`. -/
theorem OHyp.inR (H : OHyp p s b2) {o' n o m : Nat} (h1 : o' ≤ o) (h2 : o + m ≤ o' + n)
    (h3 : o' + n ≤ 688) :
    InSet (InRange (sp3 b2 + BitVec.ofNat 64 o') n) (sp3 b2 + BitVec.ofNat 64 o) m := by
  intro i hi
  unfold InRange
  rw [nfk, H.toNat _ (by omega), H.toNat _ (by omega)]
  omega


/-- Region writes: `Wrote` into `A` leaves the bytes outside `A`. -/
theorem OGen.ofWrote {U X : Bool → State} (H : OHyp p s b2) (hG : OGen p s b2 X)
    (w : ∀ b, Wrote (OGA p s b2 b) (X b).mem (U b).mem)
    (hst : ∀ b, (U b).status = (X b).status) (hdit : ∀ b, (U b).dit = (X b).dit)
    (hsp : ∀ b, (U b).sp = (X b).sp) (hos : ∀ b, (U b).os = (X b).os)
    (htp : ∀ b, (U b).tpidrEl0 = (X b).tpidrEl0)
    (hv8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((U b).vregs.read i).extractLsb' 0 64 = ((X b).vregs.read i).extractLsb' 0 64)
    (hfpsr : ∀ b, (U b).fpsr = (X b).fpsr) (hexcl : ∀ b, (U b).exclFails = (X b).exclFails)
    (h31 : ∀ b, (U b).regs.read 31 = (X b).regs.read 31)
    (h29 : ∀ b, (U b).regs.read 29#5 = (X b).regs.read 29#5)
    (h24 : ∀ b, (U b).regs.read 24#5 = (X b).regs.read 24#5) : OGen p s b2 U := by
  have h48 := H.h48
  refine ⟨fun b => ⟨code_wrote (hG.good b).1 (w b) (fun x hx => H.gwI b x hx.1),
      (hst b).trans (hG.good b).2.1, (hdit b).trans (hG.good b).2.2⟩,
    fun b => imageLoaded_wrote (hG.il b) (w b) (fun x hx => H.gwI b x hx.1),
    fun b => (hsp b).trans (hG.sp b), fun b => (hG.mem b).trans (Wrote.mono (w b) fun a h => h.1),
    fun b => (hos b).trans (hG.os b), fun b => (htp b).trans (hG.tp b),
    fun b i h1 h2 => (hv8 b i h1 h2).trans (hG.v8 b i h1 h2),
    by rw [hfpsr, hfpsr]; exact hG.fpsr, by rw [hexcl, hexcl]; exact hG.excl,
    fun h => by rw [h31, h31]; exact hG.x31 h,
    fun b => OpenErr.slots_congr (hG.slot b) (by omega) (fun a ha => (w b).rd a (fun h => h.2 ha)),
    fun b => (h29 b).trans (hG.x29 b), fun b => (h24 b).trans (hG.x24 b)⟩


theorem OGen.pcUpd {T : Bool → State}
    (h : OGen p s b2 T) (f : Bool → BitVec 64) : OGen p s b2 (fun b => { T b with pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl, h.x31, h.slot, h.x29, h.x24⟩

theorem OGen.regUpd {T : Bool → State}
    (h : OGen p s b2 T) (R : Bool → RegFile) (ps : Bool → PState) (f : Bool → BitVec 64)
    (h31 : ∀ b, (R b).read 31 = (T b).regs.read 31)
    (h29 : ∀ b, (R b).read 29#5 = (T b).regs.read 29#5)
    (h24 : ∀ b, (R b).read 24#5 = (T b).regs.read 24#5) :
    OGen p s b2 (fun b => { T b with regs := R b, pstate := ps b, pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl,
    fun hh => by show (R false).read 31 = (R true).read 31; rw [h31, h31]; exact h.x31 hh,
    h.slot, fun b => (h29 b).trans (h.x29 b), fun b => (h24 b).trans (h.x24 b)⟩

end

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Pre
/-!
# q791 `open_asm1_chacha`: the two prologues, remembering what the success path needs

A copy of `Q791.OpenErr.prologue` whose continuation also receives `x0` (the key's address
`q + 8`), `x3` (the nonce), `x5` (the tag) and the two stack-passed words the wrapper copied to
`b2 + 96`, `b2 + 104` (the AD array and its length) (`Mid0x`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologueO {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b34#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid0x s lo b2 tl q V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b34#64 11060 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b38#64 11064 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b3c#64 11068 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b40#64 11072 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b44#64 11076 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b48#64 11080 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b4c#64 11084 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b50#64 11088 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b54#64 11092 (.bl 0x748#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b58#64, pc := 0x100429c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x100429c#64 12956 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b58#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b58#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x10042a0#64 12960 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x10042a4#64 12964 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x10042a8#64 12968 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x10042ac#64 12972 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x10042b0#64 12976 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x10042b4#64 12980 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x10042b8#64 12984 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x10042bc#64 12988 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  refine hcont _ ⟨⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rw [hq0 b]; rfl
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (disch := omega) only [r64w64, read64_write64_same]

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Chk
/-!
# q791 `open_asm1_chacha`: from the checks to the key load

From `cmp x4, #12` (0x10042c0), both checks pass (`nonce_len = 12`, `in_tag_len = tag_len`),
`ldp x19, x20, [x29, #96]` loads the AD array and its length. With no iovec, `cbz x2` goes to
0x1004360 (`cmp x20, #1`, `str x5, [sp, #120]`, `b.hi` not taken) and reaches the key load at
0x100436c; with one, the length sum loop runs, the sum is below `2^38 - 64` (`b.cc` to 0x10043a4),
`str x5, [sp, #120]`, and neither `b.ne` (not exactly one iovec) nor `b.hi` (more than one AD
chunk) is taken: the key load at 0x10043b8 (`AtKO`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem branchO {k : State → State} (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64)
    (Q : (Bool → State) → Prop) (V : Bool → State) (H : OHyp p s b2)
    (hm : Mid0x s p.stackLo b2 p.tagLen p.q V)
    (hx1 : ∀ b, (s b).regs.read 1#5 = p.iovAt)
    (hx2 : ∀ b, (s b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length)
    (hx4 : ∀ b, (s b).regs.read 4#5 = BitVec.ofNat 64 12)
    (hx5 : ∀ b, (s b).regs.read 5#5 = p.tag.1)
    (hx6 : ∀ b, (s b).regs.read 6#5 = BitVec.ofNat 64 p.tagLen)
    (ha0 : ∀ b, (s b).mem.read64 (b2 + BitVec.ofNat 64 144) = p.advAt)
    (ha1 : ∀ b, (s b).mem.read64 (b2 + BitVec.ofNat 64 152) = BitVec.ofNat 64 p.adv.length)
    (htl : p.tagLen < 2 ^ 64)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1)
    (hmem : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h))
    (hsum : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hcont : ∀ W : Bool → State, AtKO p b2 (pcKey p.iov.length) V W → Reach k s W Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hm0 := hm.m0
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm0.fr.mem b).rwN (rwN_frame p.stackLo b2 144 o n h (by omega) (by omega)
      (fun a ha => (H.stk b a ha).1))
  have rwl : ∀ b (o n : Nat), o + n ≤ 688 → RwN (V b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h i hi => (hm0.fr.mem b).isRw (H.stk b _ (H.frame o n h i hi).1).1
  have wS : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (V b).mem
      ((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 120) p.tag.1) := fun b =>
    (Wrote.refl _ _).then64 p.tag.1 (fun i hi => (H.frame 120 8 (by omega) i hi).1)
      (rwl b 120 8 (by omega))
  have gS : ∀ b, Code ((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 120) p.tag.1) := fun b =>
    code_wrote (hm0.fr.good b).1 (wS b) (fun x hx => (H.stk b x hx).2)
  have spal : ∀ b, (V b).spAligned = true := fun b => by
    show ((V b).sp &&& 0xf#64 == 0#64) = true
    rw [hm0.fr.sp b]; exact aligned_of _ (by omega)
  -- cmp x4, #12
  refine stepA 0x10042c0#64 12992 (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x00c#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd, pc := 0x10042c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) hm0.pc (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm0.x4 b, hx4 b, hm0.pc b]
    rfl
  -- b.ne not taken
  refine stepA 0x10042c4#64 12996 (.bCond .NE 0x64#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldr x24, [x29, #112]
  refine stepLdr 0x10042c8#64 13000 .W64 .X64 24#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 p.tagLen) rfl rfl (by decide) (by decide) rfl
    (fun b => hm0.fr.good b) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rw' b 112 8 (by omega))
    (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show ((V b).regs.read 29#5 + 0x70#64, none) = _
    rw [hm0.fr.x29 b, show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, nfk]
  · simp only [ldVal, Mem.readSized]
    exact (hm0.fr.slot b).o112
  -- cmp x6, x24
  refine stepA 0x10042cc#64 13004 (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 24#5) .LSL 0)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 p.tagLen) (~~~(BitVec.ofNat 64 p.tagLen)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl]
    dsimp only
    rw [rd_ne _ _ _ _ (by decide), rd_same, hm0.x6 b, hx6 b]
  -- b.ne not taken
  refine stepA 0x10042d0#64 13008 (.bCond .NE 0x74#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [OpenErr.eq_of_lt64, if_neg (by decide)]
  -- ldp x19, x20, [x29, #96]
  refine stepLdp 0x10042d4#64 13012 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 96) (fun _ => p.advAt) (fun _ => BitVec.ofNat 64 p.adv.length)
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
    (fun b => (hm.o96 b).trans (ha0 b)) (fun b => by rw [nf8]; exact (hm.o104 b).trans (ha1 b)) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show (((V b).regs.write 24#5 _).read 29#5 + 0x60#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), hm0.fr.x29 b,
      show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  refine reach_norm (fun b => { V b with
    regs := (((V b).regs.write 24#5 (BitVec.ofNat 64 p.tagLen)).write 19#5 p.advAt).write 20#5
      (BitVec.ofNat 64 p.adv.length),
    pstate := (AddWithCarry64 (BitVec.ofNat 64 p.tagLen) (~~~(BitVec.ofNat 64 p.tagLen)) true).snd,
    pc := 0x10042d8#64 }) (fun b => rfl) ?_
  have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [hm0.x2 b, hx2 b]
  have hx1V : ∀ b, (V b).regs.read 1#5 = p.iovAt := fun b => by rw [hm0.x1 b, hx1 b]
  have hx5V : ∀ b, (V b).regs.read 5#5 = p.tag.1 := fun b => by rw [hm.x5 b, hx5 b]
  have hadv' : p.adv.length < 2 ^ 64 := by omega
  rcases (by omega : p.iov.length = 0 ∨ p.iov.length = 1) with h0 | h1
  · -- no iovec: cbz taken
    rw [show pcKey p.iov.length = 0x100436c#64 by rw [pcKey, if_pos h0]] at hcont
    refine stepA 0x10042d8#64 13016 (.cbz .W64 false (.gpr 2#5) 0x88#64)
      (fun _ t => { t with pc := t.pc + 0x88#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_z _ _ _ rfl ?_
      show ((((V b).regs.write 24#5 _).write 19#5 _).write 20#5 _).read 2#5 = 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        hx2V b, h0]
    -- cmp x20, #1
    refine stepA 0x1004360#64 13152 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmpi _ _ _ rfl) ?_
    -- str x5, [sp, #120]
    refine stepStr 0x1004364#64 13156 .X64 (.gpr 5#5) (.Offset .sp 0x78#64)
      (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm0.fr.good b) (fun _ => rfl)
      (hne _ (by decide) (by decide))
      (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
      (fun b => rwl b 120 8 (by omega)) (fun b => ?_) ?_
    · show ((V b).sp + 0x78#64, none) = _
      rw [hm0.fr.sp b]
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hx5V b
    -- b.hi not taken
    refine stepA 0x1004368#64 13160 (.bCond .HI 0x94#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
        cond_hi _ _ hadv' (by decide), decide_eq_false (by omega)]
    refine hcont _ ⟨fun _ => rfl,
      fun b i h8 h9 h10 h11 h19 h20 h24 => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h19, h20, h24, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · -- one iovec
    rw [show pcKey p.iov.length = 0x10043b8#64 by rw [pcKey, if_neg (by omega)]] at hcont
    have hlen : 24 * (p.iov.map fun v => v.2.2).length < 2 ^ 64 := by
      simp only [List.length_map]; omega
    have hpos : 0 < (p.iov.map fun v => v.2.2).length := by simp only [List.length_map]; omega
    have hn0 : BitVec.ofNat 64 p.iov.length ≠ 0#64 := by rw [h1]; decide
    refine stepA 0x10042d8#64 13016 (.cbz .W64 false (.gpr 2#5) 0x88#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_nz _ _ _ rfl ?_
      show ((((V b).regs.write 24#5 _).write 19#5 _).write 20#5 _).read 2#5 ≠ 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b]
      exact hn0
    -- add x9, x2, x2, lsl #1
    refine stepA 0x10042dc#64 13020 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
      (fun _ t => { t with
        regs := t.regs.write 9#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
    -- mov x8, xzr
    refine stepA 0x10042e0#64 13024 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movx0 _ _ rfl) ?_
    -- mov w10, #0x10
    refine stepA 0x10042e4#64 13028 (.moveWide .W32 .MOVZ (.gpr 10#5) 0x0010#16 0)
      (fun _ t => { t with regs := t.regs.write 10#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movz32 _ _ _ rfl) ?_
    -- lsl x9, x9, #3
    refine stepA 0x10042e8#64 13032 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
      (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
    -- the loop
    refine OpenErr.sum_loop p.iovAt (p.iov.map fun v => v.2.2) hlen hpos
      (fun b => by rcases H.ra b with h | h <;> rw [h] <;> decide)
      (fun b => hm0.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
      hmem (fun R ps hR h8 => ?_)
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hx1V b
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hx2V b]
      have := times24 _ (show 24 * p.iov.length < 2 ^ 64 by omega)
      simpa using this
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    -- registers after the loop, against `V`
    refine reach_norm (fun b => { V b with regs := R b, pstate := ps b, pc := 0x1004300#64 })
      (fun b => rfl) ?_
    have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
        i ≠ 20#5 → i ≠ 24#5 → (R b).read i = (V b).regs.read i := by
      intro b i h8 h9 h10 h11 h19 h20 h24
      rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
        rd_ne _ _ _ _ h20, rd_ne _ _ _ _ h24]
    have hR19 : ∀ b, (R b).read 19#5 = p.advAt := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hR20 : ∀ b, (R b).read 20#5 = BitVec.ofNat 64 p.adv.length := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hR24 : ∀ b, (R b).read 24#5 = BitVec.ofNat 64 p.tagLen := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hsum64 : (p.iov.map fun v => v.2.2).sum < 2 ^ 64 := by unfold callLimit at hsum; omega
    -- mov x9, #0x3fffffffc0
    refine stepA 0x1004300#64 13056 (.logicalImm .W64 .ORR (.gpr 9#5) .xzr 0x0000003fffffffc0#64)
      (fun _ t => { t with regs := t.regs.write 9#5 0x0000003fffffffc0#64, pc := 0x1004304#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => by rw [exec_movimm _ _ _ rfl]; rfl) ?_
    -- cmp x8, x9
    refine stepA 0x1004304#64 13060 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~(t.regs.read 9#5)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmp _ _ _ rfl rfl) ?_
    -- b.cc taken
    refine stepA 0x1004308#64 13064 (.bCond .CC 0x9c#64)
      (fun _ t => { t with pc := t.pc + 0x9c#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]
      dsimp only
      rw [rd_ne _ _ _ _ (show (8#5 : BitVec 5) ≠ 9#5 by decide), h8 b, rd_same,
        show (0x0000003fffffffc0#64 : BitVec 64) = BitVec.ofNat 64 274877906880 from rfl,
        cond_cc _ _ hsum64 (by decide), decide_eq_true (by unfold callLimit at hsum; omega),
        if_pos rfl]
    -- cmp x2, #1
    refine stepA 0x10043a4#64 13220 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 2#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmpi _ _ _ rfl) ?_
    -- str x5, [sp, #120]
    refine stepStr 0x10043a8#64 13224 .X64 (.gpr 5#5) (.Offset .sp 0x78#64)
      (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm0.fr.good b) (fun _ => rfl)
      (hne _ (by decide) (by decide))
      (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
      (fun b => rwl b 120 8 (by omega)) (fun b => ?_) ?_
    · show ((V b).sp + 0x78#64, none) = _
      rw [hm0.fr.sp b]
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx5V b
    -- b.ne not taken
    refine stepA 0x10043ac#64 13228 (.bCond .NE 0x50#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      show ConditionHolds .NE (AddWithCarry64 ((R b).read 2#5) (~~~((0x001#12).zeroExtend 64)) true).snd = false
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hx2V b, h1, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, OpenErr.eq_of_lt64]
    -- cmp x20, #1
    refine stepA 0x10043b0#64 13232 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
    -- b.hi not taken
    refine stepA 0x10043b4#64 13236 (.bCond .HI 0x48#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      show ConditionHolds .HI (AddWithCarry64 ((R b).read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd = false
      rw [hR20 b, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
        cond_hi _ _ hadv' (by decide), decide_eq_false (by omega)]
    refine hcont _ ⟨fun _ => rfl,
      fun b i h8 h9 h10 h11 h19 h20 h24 => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h9, ↓reduceIte]
      exact hRV b i h8 h9 h10 h11 h19 h20 h24
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR19 b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR20 b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR24 b

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Mem
/-!
# q791 `open_asm1_chacha`: byte-level memory facts

Bytes of 64- and 128-bit loads and stores (the key copy `ldp q0, q1` / `stp q0, q1`), and
`readBytes` by bytes.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Mem.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Mem.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-- Byte `j` of a 128-bit store. -/
theorem read8_write128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  simp only [Mem.write128]
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  by_cases h : j < 8
  · rw [r8w64 _ _ _ j 8 (by omega) (by omega) (by omega), read8_write64_in _ _ _ _ h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [show i < 8 from hi, show 8 * j + i < 64 by omega]
  · rw [show a + BitVec.ofNat 64 j = a + BitVec.ofNat 64 8 + BitVec.ofNat 64 (j - 8) by
      rw [add_add_ofNat, show 8 + (j - 8) = j by omega], read8_write64_in _ _ _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    rw [show 64 + (8 * (j - 8) + i) = 8 * j + i by omega]
    simp [show i < 8 from hi, show 8 * (j - 8) + i < 64 by omega]

/-- A 128-bit copy: the stored bytes are the loaded ones. -/
theorem read8_write128_read128 (m m' : Memory) (a c : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.write128 a (m'.read128 c)).read8 (a + BitVec.ofNat 64 j) = m'.read8 (c + BitVec.ofNat 64 j) := by
  rw [read8_write128_in _ _ _ _ hj, read128_byte _ _ _ hj]

theorem readBytes_ext {m m' : Memory} {a c : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m.read8 (a + BitVec.ofNat 64 j) = m'.read8 (c + BitVec.ofNat 64 j)) :
    readBytes m a n = readBytes m' c n := by
  unfold readBytes
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m.read8 (a + BitVec.ofNat 64 j) = m'.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m a n = readBytes m' a n := readBytes_ext h

theorem readBytes_take (m : Memory) (a : BitVec 64) {n k : Nat} (h : k ≤ n) :
    (readBytes m a n).take k = readBytes m a k := by
  unfold readBytes
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1KeyA
/-!
# q791 `open_asm1_chacha`: the key copy and the nonce `memmove`, no iovec (0x100436c → 0x100438c)

`ldp q0, q1, [x0]` loads the key from the context, `str wzr, [sp, #0x2a0]` zeroes the counter,
`stp q0, q1, [sp, #0x280]` stores the key in the data block, and `memmove(sp + 0x2a4, nonce, 12)`
copies the nonce. The data block then holds the context's key, a zero counter and the nonce
(`AtM`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

/-- The state at the key load, as an `OGen` state, and memory written only on the stack. -/
theorem gen_keyO {p : ApiArgs} {s V W : Bool → State} {b2 pcK : BitVec 64} (H : OHyp p s b2)
    (hm : Mid0x s p.stackLo b2 p.tagLen p.q V) (hk : AtKO p b2 pcK V W) :
    OGen p s b2 W ∧
      ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (W b).mem := by
  have fr := hm.m0.fr
  have h48 := H.h48
  have hl := H.low
  obtain ⟨lreg, -, -, -, -, -, -, -, -, -, lfpsr, -, lexcl, -, -⟩ := hl
  have wVW : ∀ b, Wrote (OGA p s b2 b) (V b).mem (W b).mem := fun b => by
    rw [hk.mem b]
    exact (Wrote.refl _ _).then64 _ (H.inA b 120 8 (by omega))
      ((fr.mem b).rwN (H.rwS b 120 8 (by omega)))
  have wS : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (W b).mem :=
    fun b => by
      rw [hk.mem b]
      exact (fr.mem b).then64 _ (fun i hi => (H.frame 120 8 (by omega) i hi).1)
        (H.rwS b 120 8 (by omega))
  have rk : ∀ b (i : BitVec 5), i = 29#5 ∨ i = 31#5 →
      (W b).regs.read i = (V b).regs.read i := by
    intro b i h
    refine hk.regs b i ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rcases h with rfl | rfl <;> decide
  refine ⟨⟨fun b => ⟨code_wrote (code_of_loaded (fr.il b)) (wVW b) (fun x hx => H.gwI b x hx.1),
      (hk.st b).trans (fr.good b).2.1, (hk.dit b).trans (fr.good b).2.2⟩,
    fun b => imageLoaded_wrote (fr.il b) (wVW b) (fun x hx => H.gwI b x hx.1),
    fun b => (hk.sp b).trans (fr.sp b),
    fun b => (Wrote.mono (fr.mem b) fun a h => H.gw b h).trans (Wrote.mono (wVW b) fun a h => h.1),
    fun b => (hk.os b).trans (fr.os b), fun b => (hk.tp b).trans (fr.tp b),
    fun b i _ _ => by rw [hk.vregs b, fr.vregs b],
    by rw [hk.fpsr, hk.fpsr, fr.fpsr, fr.fpsr]; exact lfpsr,
    by rw [hk.excl, hk.excl, fr.excl, fr.excl]; exact lexcl,
    fun h => ?_,
    fun b => OpenErr.slots_congr (fr.slot b) (by omega) (fun a ha => (wVW b).rd a (fun h => h.2 ha)),
    fun b => ?_, hk.x24⟩, wS⟩
  · show (W false).regs.read 31#5 = (W true).regs.read 31#5
    rw [rk false _ (Or.inr rfl), rk true _ (Or.inr rfl), fr.x31, fr.x31]
    exact lreg 31 h
  · rw [rk b _ (Or.inl rfl)]; exact fr.x29 b

/-- The data-block bytes after `str wzr` and `stp q0, q1`: the key from `c` and a zero counter. -/
theorem key_bytes {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64} (H : OHyp p s b2) (M W : Memory) (c : BitVec 64) :
    (∀ j, j < 32 → (((M.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) (W.read128 c)).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) (W.read128 (c + 16#64))).read8
          (sp3 b2 + BitVec.ofNat 64 640 + BitVec.ofNat 64 j) = W.read8 (c + BitVec.ofNat 64 j)) ∧
    Zero (((M.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) (W.read128 c)).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) (W.read128 (c + 16#64)))
      (sp3 b2 + BitVec.ofNat 64 672) 4 := by
  have e16 : sp3 b2 + BitVec.ofNat 64 640 + 16#64 = sp3 b2 + BitVec.ofNat 64 656 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
  have off128 : ∀ (m : Memory) (o o' : Nat) (v : BitVec 128), o + 1 ≤ o' ∨ o' + 16 ≤ o →
      o < 688 → o' < 688 →
      (m.write128 (sp3 b2 + BitVec.ofNat 64 o') v).read8 (sp3 b2 + BitVec.ofNat 64 o)
        = m.read8 (sp3 b2 + BitVec.ofNat 64 o) := by
    intro m o o' v h h1 h2
    simp only [Mem.write128]
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, nfk,
      r8w64 _ _ _ o (o' + 8) (by omega) (by omega) (by omega),
      r8w64 _ _ _ o o' (by omega) (by omega) (by omega)]
  rw [e16]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_cases h : j < 16
    · rw [nfk, off128 _ _ _ _ (by omega) (by omega) (by omega), ← nfk,
        read8_write128_read128 _ _ _ _ _ h]
    · rw [show sp3 b2 + BitVec.ofNat 64 640 + BitVec.ofNat 64 j =
          sp3 b2 + BitVec.ofNat 64 656 + BitVec.ofNat 64 (j - 16) by
          rw [nfk, nfk, show 656 + (j - 16) = 640 + j by omega],
        read8_write128_read128 _ _ _ _ _ (by omega),
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat,
        show 16 + (j - 16) = j by omega]
  · rw [nfk, off128 _ _ _ _ (by omega) (by omega) (by omega),
      off128 _ _ _ _ (by omega) (by omega) (by omega), ← nfk]
    exact zero_write32 M _ j hj

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem keySegA {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s : Bool → State)
    (b2 : BitVec 64) (Q : (Bool → State) → Prop) (W : Bool → State) (H : OHyp p s b2)
    (hG : OGen p s b2 W)
    (hw : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (W b).mem)
    (hpc : ∀ b, (W b).pc = 0x100436c#64)
    (ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
    (hx0 : ∀ b, (W b).regs.read 0#5 = p.q + 8#64) (hx3 : ∀ b, (W b).regs.read 3#5 = p.nonce.1)
    (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
    (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
    (hkey : ∀ b, RwN (W b).mem (p.q + 8#64) 32)
    (hkns : ∀ j, j < 32 → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)
      (p.q + 8#64 + BitVec.ofNat 64 j))
    (hnr : ∀ b a, InBuf (p.nonce.1, 12) a → IsReadable (W b).mem a)
    (hns : ∀ a, InBuf (p.nonce.1, 12) a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a)
    (hnb : p.nonce.1.toNat + 12 ≤ 2 ^ 48)
    (hcont : ∀ T, AtM p s b2 0x100438c#64 T → Reach k s T Q) :
    Reach k s W Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have rwW : ∀ b (o n : Nat), o + n ≤ 688 → RwN (W b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  have spal : ∀ b, (W b).spAligned = true := fun b => by
    show ((W b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  -- ldp q0, q1, [x0]
  refine stepLdpQ 0x100436c#64 13164 0#5 1#5 (.Offset (.gpr 0#5) 0#64) (p.q + 8#64)
    (fun b => (W b).mem.read128 (p.q + 8#64)) (fun b => (W b).mem.read128 (p.q + 8#64 + 16#64))
    rfl rfl (by decide) (by decide) hG.good hpc (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => ?_)
    (fun b => canRead_rw (fun i hi => hkey b i (by omega))) (fun b => canRead_rw (fun i hi => ?_))
    (fun _ => rfl) (fun _ => rfl) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    rw [hx0 b, BitVec.add_zero]
  · have := hkey b (16 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  -- add x8, sp, #0x280
  refine stepA 0x1004370#64 13168 (.addSubImm .W64 .ADD (.gpr 8#5) .sp 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.sp + (0x280#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- add x0, x8, #0x24
  refine stepA 0x1004374#64 13172 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 0x024#12 false)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (t.regs.read 8#5 + (0x024#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x1, x3
  refine stepA 0x1004378#64 13176 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov w2, #12
  refine stepA 0x100437c#64 13180 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x000c#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x000c#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str wzr, [sp, #0x2a0]
  refine stepStr 0x1004380#64 13184 .W32 .xzr (.Offset .sp 0x2a0#64)
    (sp3 b2 + BitVec.ofNat 64 672) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hG.good (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwW b 672 4 (by omega)) (fun _ => rfl) ?_
  · show ((W b).sp + 0x2a0#64, none) = _
    rw [hG.sp b]
  have w1 : ∀ b, Wrote (OGA p s b2 b) (W b).mem
      ((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64) := fun b =>
    Wrote.then32 _ (Wrote.refl _ _) (H.inA b 672 4 (by omega)) (rwW b 672 4 (by omega))
  have g1 : ∀ b, Code ((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64) := fun b =>
    code_wrote (hG.good b).1 (w1 b) (fun x hx => H.gwI b x hx.1)
  -- stp q0, q1, [sp, #0x280]
  refine stepStpQ 0x1004384#64 13188 0#5 1#5 (.Offset .sp 0x280#64) (sp3 b2 + BitVec.ofNat 64 640)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => (w1 b).rwN (rwW b 640 32 (by omega))) ?_
  · show ((W b).sp + 0x280#64, none) = _
    rw [hG.sp b]
  have w2s : ∀ (A : BitVec 64 → Prop), InSet A (sp3 b2 + BitVec.ofNat 64 640) 32 →
      InSet A (sp3 b2 + BitVec.ofNat 64 672) 4 → ∀ b : Bool, Wrote A (W b).mem
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))) := by
    intro A h32 h4 b
    refine Wrote.then128 _ (Wrote.then128 _ (Wrote.then32 _ (Wrote.refl _ _) h4
      (rwW b 672 4 (by omega))) (fun i hi => h32 i (by omega)) (rwW b 640 16 (by omega))) ?_ ?_
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      intro i hi
      have := h32 (16 + i) (by omega)
      rwa [nfk, ← Nat.add_assoc, ← nfk] at this
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      exact rwW b 656 16 (by omega)
  have w2' : ∀ b, Wrote (OGA p s b2 b) (W b).mem _ := fun b =>
    w2s (OGA p s b2 b) (H.inA b 640 32 (by omega)) (H.inA b 672 4 (by omega)) b
  have g2 : ∀ b, Code ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))) :=
    fun b => code_wrote (hG.good b).1 (w2' b) (fun x hx => H.gwI b x hx.1)
  -- bl memmove
  refine stepA 0x1004388#64 13192 (.bl 0x957c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x957c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g2 b, (hG.good b).2.1, (hG.good b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { W b with
    regs := (((((W b).regs.write 8#5 ((W b).sp + (0x280#12).zeroExtend 64)).write 0#5
      ((W b).sp + (0x280#12).zeroExtend 64 + (0x024#12).zeroExtend 64)).write 1#5
      ((W b).regs.read 3#5)).write 2#5 ((0x000c#16).zeroExtend 64)).write 30#5 0x100438c#64,
    vregs := ((W b).vregs.write 0#5 ((W b).mem.read128 (p.q + 8#64))).write 1#5
      ((W b).mem.read128 (p.q + 8#64 + 16#64)),
    mem := (((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64)),
    pc := memmoveAddr }) (fun b => rfl) ?_
  have e640 : (0x280#12).zeroExtend 64 = BitVec.ofNat 64 640 := rfl
  have e36 : (0x024#12).zeroExtend 64 = BitVec.ofNat 64 36 := rfl
  -- the stores, as one region write
  have w3 : ∀ b, Wrote (InRange (sp3 b2 + BitVec.ofNat 64 640) 36) (W b).mem
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))) :=
    w2s _ (H.inR (by omega) (by omega) (by omega)) (H.inR (by omega) (by omega) (by omega))
  have wst2 : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))) :=
    fun b => (hw b).trans (w2s _ (fun i hi => (H.frame 640 32 (by omega) i hi).1)
      (fun i hi => (H.frame 672 4 (by omega) i hi).1) b)
  have hGU : OGen p s b2 (fun b => { W b with
    regs := (((((W b).regs.write 8#5 ((W b).sp + (0x280#12).zeroExtend 64)).write 0#5
      ((W b).sp + (0x280#12).zeroExtend 64 + (0x024#12).zeroExtend 64)).write 1#5
      ((W b).regs.read 3#5)).write 2#5 ((0x000c#16).zeroExtend 64)).write 30#5 0x100438c#64,
    vregs := ((W b).vregs.write 0#5 ((W b).mem.read128 (p.q + 8#64))).write 1#5
      ((W b).mem.read128 (p.q + 8#64 + 16#64)),
    mem := (((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64)),
    pc := memmoveAddr }) := by
    refine OGen.ofWrote H hG w2' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun b i h1 h2 => ?_) (fun _ => rfl) (fun _ => rfl) (fun b => ?_) (fun b => ?_)
      (fun b => ?_)
    · dsimp only
      rw [vread_write_ne _ _ _ _ (by rintro rfl; simp at h1),
        vread_write_ne _ _ _ _ (by rintro rfl; simp at h1)]
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hsp3 : (sp3 b2).toNat < (b2 + BitVec.ofNat 64 144).toNat := by
    rw [toNat_add_of _ _ (by omega)]; omega
  have hsb : ∀ a, stackBelow p.stackLo (sp3 b2) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a := fun a ha => by
    unfold stackBelow at ha ⊢; omega
  refine oreach_leaf (ChachaPolyCt.memOk k hk).memmove
    ⟨callSec p pr3 (fun _ => False), p.stackLo, ⟨sp3 b2 + BitVec.ofNat 64 676, p.nonce.1, 12⟩⟩
    H hGU (fun _ => rfl) 0x100438c#64 (fun b => ?_) (by decide) (by decide) rfl (fun b => ?_) ?_
    (fun h h' => ?_) ?_ (fun T hGT hpcT hpost => ?_)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [copyShape]; omega)⟩, by simp [copyShape],
      by simp [copyShape], by simp [copyShape], fun i hi h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by show (12 : Nat) ≤ 2 ^ 63; omega⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [copyShape] at hi; omega
      rcases this with rfl | rfl | rfl
      · show _ = sp3 b2 + BitVec.ofNat 64 676
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hG.sp b, e640, e36, nfk]
      · show _ = p.nonce.1
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hx3 b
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
      · exact ⟨by show 12 < 2 ^ 64; omega, by show p.nonce.1.toNat + 12 ≤ 2 ^ 64; omega⟩
      · refine ⟨by show 12 < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 676).toNat + 12 ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      exact isReadable_congr ⟨(w2' b).perm a, (w2' b).vm a⟩ (hnr b a ha)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
      exact (w2' b).isRw (rwW b 676 12 (by omega) i hi)
    · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro x (rfl | rfl) a ha
      · intro h'
        exact hns a ha (hsb a (by rw [← hG.sp b]; exact h'))
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        show ¬ stackBelow p.stackLo (W b).sp _
        rw [hG.sp b]; exact H.nsb (by omega)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha hf
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
      exact (H.stk b _ (H.frame 676 12 (by omega) i hi).1).2 (frozen_image hf)
    · refine ⟨by show p.stackLo.toNat + 256 ≤ (W b).sp.toNat; rw [hG.sp b]; omega,
        by show (W b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (hsb a ha')
      exact ⟨(w2' b).isRw ((hG.mem b).isRw hS.1), hS.2⟩
  · refine lowEq_callSec pr3 (fun _ => False) H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm) rfl
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl <;> dsimp only <;>
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · rw [hG.sp, hG.sp]
      · rw [hx3, hx3]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · exact h (by simpa [copySecOut, Secrets.afterCall, Secrets.minusMem, callSec] using h')
  · rintro b c ⟨x, hx, hc⟩
    simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) hc
    exact H.inA b 676 12 (by omega) i hi
  · -- after the call
    have hU := fun b => (hpost b).1
    have mf : ∀ b (o i : Nat), o + i < 688 → (o + i < 676 ∨ 688 ≤ o + i) →
        (T b).mem.read8 (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
          = ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
            (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
            (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))).read8
            (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      intro b o i h1 h2
      refine ((hU b).2.1 _ ?_).2.2
      rintro (⟨x, hx, hc⟩ | hs)
      · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact H.nin (o := o) (i := i) (o' := 676) (n := 12) h1 (by omega) h2 hc
      · exact H.nsb h1 ⟨hs.1, lt_of_lt_of_eq hs.2 (congrArg BitVec.toNat (hG.sp b))⟩
    -- memory written only on the stack
    have wT : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (T b).mem := by
      intro b
      refine (wst2 b).trans ⟨fun x => ((hU b).2.2.1 x trivial).1, fun x => ((hU b).2.2.1 x trivial).2,
        fun x hx => ((hU b).2.1 x ?_).2.2⟩
      rintro (⟨y, hy, hc⟩ | hs)
      · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) hc
        exact hx (H.frame 676 12 (by omega) i hi).1
      · exact hx (hsb x ⟨hs.1, lt_of_lt_of_eq hs.2 (congrArg BitVec.toNat (hG.sp b))⟩)
    have hkb := fun b => key_bytes (b2 := b2) (p := p) H ((W b).mem) ((W b).mem) (p.q + 8#64)
    have hab := fun b => (hU b).1
    refine hcont T ⟨hGT, wT, hpcT, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_⟩
    · rw [read64_congr (P := fun a => (T b).mem.read8 a = (W b).mem.read8 a) (fun a h => h) _
        (fun i hi => ?_)]
      · exact ho120 b
      · rw [mf b 120 i (by omega) (by omega)]
        exact (w3 b).rd _ (H.nin (by omega) (by omega) (by omega))
    · refine readBytes_ext fun j hj => ?_
      rw [mf b 640 j (by omega) (by omega), (hkb b).1 j hj]
      exact (hw b).rd _ (hkns j hj)
    · exact zero_congr (hkb b).2 (fun i hi => mf b 672 i (by omega) (by omega))
    · rw [show sp3 b2 + BitVec.ofNat 64 676 = (⟨callSec p pr3 (fun _ => False), p.stackLo,
          ⟨sp3 b2 + BitVec.ofNat 64 676, p.nonce.1, 12⟩⟩ : PlainArgs CopyArgs).arg.dst from rfl,
        (hpost b).2.2]
      refine readBytes_congr fun j hj => ?_
      exact (wst2 b).rd _ (hns _ (inBuf_add (x := (p.nonce.1, 12)) hnb hj))
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx19 b
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx20 b

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1KeyB
/-!
# q791 `open_asm1_chacha`: the key copy and the nonce `memmove`, one iovec (0x10043b8 → 0x10043dc)

As `keySegA`, with `mov x21, x1` (the iovec array pointer) between the address computations.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem keySegB {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s : Bool → State)
    (b2 : BitVec 64) (Q : (Bool → State) → Prop) (W : Bool → State) (H : OHyp p s b2)
    (hG : OGen p s b2 W)
    (hw : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (W b).mem)
    (hpc : ∀ b, (W b).pc = 0x10043b8#64)
    (ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
    (hx0 : ∀ b, (W b).regs.read 0#5 = p.q + 8#64) (hx3 : ∀ b, (W b).regs.read 3#5 = p.nonce.1)
    (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
    (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
    (hkey : ∀ b, RwN (W b).mem (p.q + 8#64) 32)
    (hkns : ∀ j, j < 32 → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)
      (p.q + 8#64 + BitVec.ofNat 64 j))
    (hnr : ∀ b a, InBuf (p.nonce.1, 12) a → IsReadable (W b).mem a)
    (hns : ∀ a, InBuf (p.nonce.1, 12) a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a)
    (hnb : p.nonce.1.toNat + 12 ≤ 2 ^ 48)
    (hx1 : ∀ b, (W b).regs.read 1#5 = p.iovAt)
    (hcont : ∀ T, AtM p s b2 0x10043dc#64 T → (∀ b, (T b).regs.read 21#5 = p.iovAt) →
      Reach k s T Q) :
    Reach k s W Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have rwW : ∀ b (o n : Nat), o + n ≤ 688 → RwN (W b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  have spal : ∀ b, (W b).spAligned = true := fun b => by
    show ((W b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  -- ldp q0, q1, [x0]
  refine stepLdpQ 0x10043b8#64 13240 0#5 1#5 (.Offset (.gpr 0#5) 0#64) (p.q + 8#64)
    (fun b => (W b).mem.read128 (p.q + 8#64)) (fun b => (W b).mem.read128 (p.q + 8#64 + 16#64))
    rfl rfl (by decide) (by decide) hG.good hpc (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => ?_)
    (fun b => canRead_rw (fun i hi => hkey b i (by omega))) (fun b => canRead_rw (fun i hi => ?_))
    (fun _ => rfl) (fun _ => rfl) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    rw [hx0 b, BitVec.add_zero]
  · have := hkey b (16 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  -- add x8, sp, #0x280
  refine stepA 0x10043bc#64 13244 (.addSubImm .W64 .ADD (.gpr 8#5) .sp 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.sp + (0x280#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- add x0, x8, #0x24
  refine stepA 0x10043c0#64 13248 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 0x024#12 false)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (t.regs.read 8#5 + (0x024#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x21, x1
  refine stepA 0x10043c4#64 13252 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x1, x3
  refine stepA 0x10043c8#64 13256 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov w2, #12
  refine stepA 0x10043cc#64 13260 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x000c#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x000c#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str wzr, [sp, #0x2a0]
  refine stepStr 0x10043d0#64 13264 .W32 .xzr (.Offset .sp 0x2a0#64)
    (sp3 b2 + BitVec.ofNat 64 672) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hG.good (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwW b 672 4 (by omega)) (fun _ => rfl) ?_
  · show ((W b).sp + 0x2a0#64, none) = _
    rw [hG.sp b]
  have w1 : ∀ b, Wrote (OGA p s b2 b) (W b).mem
      ((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64) := fun b =>
    Wrote.then32 _ (Wrote.refl _ _) (H.inA b 672 4 (by omega)) (rwW b 672 4 (by omega))
  have g1 : ∀ b, Code ((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64) := fun b =>
    code_wrote (hG.good b).1 (w1 b) (fun x hx => H.gwI b x hx.1)
  -- stp q0, q1, [sp, #0x280]
  refine stepStpQ 0x10043d4#64 13268 0#5 1#5 (.Offset .sp 0x280#64) (sp3 b2 + BitVec.ofNat 64 640)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b, (hG.good b).2.1, (hG.good b).2.2⟩)
    (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => (w1 b).rwN (rwW b 640 32 (by omega))) ?_
  · show ((W b).sp + 0x280#64, none) = _
    rw [hG.sp b]
  have w2s : ∀ (A : BitVec 64 → Prop), InSet A (sp3 b2 + BitVec.ofNat 64 640) 32 →
      InSet A (sp3 b2 + BitVec.ofNat 64 672) 4 → ∀ b : Bool, Wrote A (W b).mem
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))) := by
    intro A h32 h4 b
    refine Wrote.then128 _ (Wrote.then128 _ (Wrote.then32 _ (Wrote.refl _ _) h4
      (rwW b 672 4 (by omega))) (fun i hi => h32 i (by omega)) (rwW b 640 16 (by omega))) ?_ ?_
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      intro i hi
      have := h32 (16 + i) (by omega)
      rwa [nfk, ← Nat.add_assoc, ← nfk] at this
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, nfk]
      exact rwW b 656 16 (by omega)
  have w2' : ∀ b, Wrote (OGA p s b2 b) (W b).mem _ := fun b =>
    w2s (OGA p s b2 b) (H.inA b 640 32 (by omega)) (H.inA b 672 4 (by omega)) b
  have g2 : ∀ b, Code ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))) :=
    fun b => code_wrote (hG.good b).1 (w2' b) (fun x hx => H.gwI b x hx.1)
  -- bl memmove
  refine stepA 0x10043d8#64 13272 (.bl 0x952c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x952c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g2 b, (hG.good b).2.1, (hG.good b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { W b with
    regs := ((((((W b).regs.write 8#5 ((W b).sp + (0x280#12).zeroExtend 64)).write 0#5
      ((W b).sp + (0x280#12).zeroExtend 64 + (0x024#12).zeroExtend 64)).write 21#5
      ((W b).regs.read 1#5)).write 1#5
      ((W b).regs.read 3#5)).write 2#5 ((0x000c#16).zeroExtend 64)).write 30#5 0x10043dc#64,
    vregs := ((W b).vregs.write 0#5 ((W b).mem.read128 (p.q + 8#64))).write 1#5
      ((W b).mem.read128 (p.q + 8#64 + 16#64)),
    mem := (((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64)),
    pc := memmoveAddr }) (fun b => rfl) ?_
  have e640 : (0x280#12).zeroExtend 64 = BitVec.ofNat 64 640 := rfl
  have e36 : (0x024#12).zeroExtend 64 = BitVec.ofNat 64 36 := rfl
  -- the stores, as one region write
  have w3 : ∀ b, Wrote (InRange (sp3 b2 + BitVec.ofNat 64 640) 36) (W b).mem
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))) :=
    w2s _ (H.inR (by omega) (by omega) (by omega)) (H.inR (by omega) (by omega) (by omega))
  have wst2 : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem
      ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))) :=
    fun b => (hw b).trans (w2s _ (fun i hi => (H.frame 640 32 (by omega) i hi).1)
      (fun i hi => (H.frame 672 4 (by omega) i hi).1) b)
  have hGU : OGen p s b2 (fun b => { W b with
    regs := ((((((W b).regs.write 8#5 ((W b).sp + (0x280#12).zeroExtend 64)).write 0#5
      ((W b).sp + (0x280#12).zeroExtend 64 + (0x024#12).zeroExtend 64)).write 21#5
      ((W b).regs.read 1#5)).write 1#5
      ((W b).regs.read 3#5)).write 2#5 ((0x000c#16).zeroExtend 64)).write 30#5 0x10043dc#64,
    vregs := ((W b).vregs.write 0#5 ((W b).mem.read128 (p.q + 8#64))).write 1#5
      ((W b).mem.read128 (p.q + 8#64 + 16#64)),
    mem := (((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
        (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
        (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64)),
    pc := memmoveAddr }) := by
    refine OGen.ofWrote H hG w2' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun b i h1 h2 => ?_) (fun _ => rfl) (fun _ => rfl) (fun b => ?_) (fun b => ?_)
      (fun b => ?_)
    · dsimp only
      rw [vread_write_ne _ _ _ _ (by rintro rfl; simp at h1),
        vread_write_ne _ _ _ _ (by rintro rfl; simp at h1)]
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hsp3 : (sp3 b2).toNat < (b2 + BitVec.ofNat 64 144).toNat := by
    rw [toNat_add_of _ _ (by omega)]; omega
  have hsb : ∀ a, stackBelow p.stackLo (sp3 b2) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a := fun a ha => by
    unfold stackBelow at ha ⊢; omega
  refine oreach_leaf (ChachaPolyCt.memOk k hk).memmove
    ⟨callSec p pr3 (fun _ => False), p.stackLo, ⟨sp3 b2 + BitVec.ofNat 64 676, p.nonce.1, 12⟩⟩
    H hGU (fun _ => rfl) 0x10043dc#64 (fun b => ?_) (by decide) (by decide) rfl (fun b => ?_) ?_
    (fun h h' => ?_) ?_ (fun T hGT hpcT hpost => ?_)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [copyShape]; omega)⟩, by simp [copyShape],
      by simp [copyShape], by simp [copyShape], fun i hi h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by show (12 : Nat) ≤ 2 ^ 63; omega⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [copyShape] at hi; omega
      rcases this with rfl | rfl | rfl
      · show _ = sp3 b2 + BitVec.ofNat 64 676
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hG.sp b, e640, e36, nfk]
      · show _ = p.nonce.1
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hx3 b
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
      · exact ⟨by show 12 < 2 ^ 64; omega, by show p.nonce.1.toNat + 12 ≤ 2 ^ 64; omega⟩
      · refine ⟨by show 12 < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 676).toNat + 12 ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      exact isReadable_congr ⟨(w2' b).perm a, (w2' b).vm a⟩ (hnr b a ha)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
      exact (w2' b).isRw (rwW b 676 12 (by omega) i hi)
    · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro x (rfl | rfl) a ha
      · intro h'
        exact hns a ha (hsb a (by rw [← hG.sp b]; exact h'))
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        show ¬ stackBelow p.stackLo (W b).sp _
        rw [hG.sp b]; exact H.nsb (by omega)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha hf
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
      exact (H.stk b _ (H.frame 676 12 (by omega) i hi).1).2 (frozen_image hf)
    · refine ⟨by show p.stackLo.toNat + 256 ≤ (W b).sp.toNat; rw [hG.sp b]; omega,
        by show (W b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (hsb a ha')
      exact ⟨(w2' b).isRw ((hG.mem b).isRw hS.1), hS.2⟩
  · refine lowEq_callSec pr3 (fun _ => False) H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm) rfl
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl <;> dsimp only <;>
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · rw [hG.sp, hG.sp]
      · rw [hx3, hx3]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · exact h (by simpa [copySecOut, Secrets.afterCall, Secrets.minusMem, callSec] using h')
  · rintro b c ⟨x, hx, hc⟩
    simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) hc
    exact H.inA b 676 12 (by omega) i hi
  · -- after the call
    have hU := fun b => (hpost b).1
    have mf : ∀ b (o i : Nat), o + i < 688 → (o + i < 676 ∨ 688 ≤ o + i) →
        (T b).mem.read8 (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
          = ((((W b).mem.writeSized .W32 (sp3 b2 + BitVec.ofNat 64 672) 0#64).write128
            (sp3 b2 + BitVec.ofNat 64 640) ((W b).mem.read128 (p.q + 8#64))).write128
            (sp3 b2 + BitVec.ofNat 64 640 + 16#64) ((W b).mem.read128 (p.q + 8#64 + 16#64))).read8
            (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      intro b o i h1 h2
      refine ((hU b).2.1 _ ?_).2.2
      rintro (⟨x, hx, hc⟩ | hs)
      · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact H.nin (o := o) (i := i) (o' := 676) (n := 12) h1 (by omega) h2 hc
      · exact H.nsb h1 ⟨hs.1, lt_of_lt_of_eq hs.2 (congrArg BitVec.toNat (hG.sp b))⟩
    -- memory written only on the stack
    have wT : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (T b).mem := by
      intro b
      refine (wst2 b).trans ⟨fun x => ((hU b).2.2.1 x trivial).1, fun x => ((hU b).2.2.1 x trivial).2,
        fun x hx => ((hU b).2.1 x ?_).2.2⟩
      rintro (⟨y, hy, hc⟩ | hs)
      · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) hc
        exact hx (H.frame 676 12 (by omega) i hi).1
      · exact hx (hsb x ⟨hs.1, lt_of_lt_of_eq hs.2 (congrArg BitVec.toNat (hG.sp b))⟩)
    have hkb := fun b => key_bytes (b2 := b2) (p := p) H ((W b).mem) ((W b).mem) (p.q + 8#64)
    have hab := fun b => (hU b).1
    refine hcont T ⟨hGT, wT, hpcT, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_⟩ fun b => ?_
    · rw [read64_congr (P := fun a => (T b).mem.read8 a = (W b).mem.read8 a) (fun a h => h) _
        (fun i hi => ?_)]
      · exact ho120 b
      · rw [mf b 120 i (by omega) (by omega)]
        exact (w3 b).rd _ (H.nin (by omega) (by omega) (by omega))
    · refine readBytes_ext fun j hj => ?_
      rw [mf b 640 j (by omega) (by omega), (hkb b).1 j hj]
      exact (hw b).rd _ (hkns j hj)
    · exact zero_congr (hkb b).2 (fun i hi => mf b 672 i (by omega) (by omega))
    · rw [show sp3 b2 + BitVec.ofNat 64 676 = (⟨callSec p pr3 (fun _ => False), p.stackLo,
          ⟨sp3 b2 + BitVec.ofNat 64 676, p.nonce.1, 12⟩⟩ : PlainArgs CopyArgs).arg.dst from rfl,
        (hpost b).2.2]
      refine readBytes_congr fun j hj => ?_
      exact (wst2 b).rd _ (hns _ (inBuf_add (x := (p.nonce.1, 12)) hnb hj))
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx19 b
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx20 b
    · rw [(hab b).2.2.2.1 _ (by decide) (by decide)]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hx1 b

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Kern
/-!
# q791 `open_asm1_chacha`: the kernel call (0x10043f0 → 0x100480c)

`add x5, sp, #0x280; bl chacha20_poly1305_open; b 0x100480c`, with the iovec's buffers (or zeros)
in `x0`–`x2` and the AD chunk (or zeros) in `x3`, `x4`. After it, the first 16 bytes of the data
block hold RFC 8439's tag over the AD and the ciphertext under the context's key and the nonce,
all as on entry to the method; the given tag is unchanged.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem kcallO {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s : Bool → State)
    (b2 : BitVec 64) (Q : (Bool → State) → Prop) (Y : Bool → State) (H : OHyp p s b2)
    (hG : OGen p s b2 Y)
    (hw : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (Y b).mem)
    (hpc : ∀ b, (Y b).pc = 0x10043f0#64)
    (ho120 : ∀ b, (Y b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
    (hkey : ∀ b, readBytes (Y b).mem (sp3 b2 + BitVec.ofNat 64 640) 32 =
      readBytes (s b).mem (p.q + 8#64) 32)
    (hz : ∀ b, Zero (Y b).mem (sp3 b2 + BitVec.ofNat 64 672) 4)
    (hnon : ∀ b, readBytes (Y b).mem (sp3 b2 + BitVec.ofNat 64 676) 12 =
      readBytes (s b).mem p.nonce.1 12)
    (out inp ad : BitVec 64) (n adLen : Nat)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = out) (hx1 : ∀ b, (Y b).regs.read 1#5 = inp)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n) (hx3 : ∀ b, (Y b).regs.read 3#5 = ad)
    (hx4 : ∀ b, (Y b).regs.read 4#5 = BitVec.ofNat 64 adLen)
    (hb : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], x.1.toNat + x.2 ≤ 2 ^ 48)
    (hns : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a)
    (hrd : ∀ b, ∀ x ∈ [(inp, n), (ad, adLen)], ∀ a, InBuf x a → IsReadable (s b).mem a)
    (hrw : ∀ b a, InBuf (out, n) a → IsRw (s b).mem a)
    (hgw : ∀ b a, InBuf (out, n) a → GW p (glueOpenShape p) (s b) a)
    (hsd : SameOrDisjoint (out, n) (inp, n))
    (hn : n < 2 ^ 38 - 64) (hl : adLen < 2 ^ 63)
    (htb : p.tag.1.toNat + p.tagLen ≤ 2 ^ 48)
    (htg : ∀ a, InBuf (p.tag.1, p.tagLen) a →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a ∧ ¬ InBuf (out, n) a)
    (hcont : ∀ T, AtK p s b2 inp n ad adLen T → Reach k s T Q) :
    Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have e640 : (0x280#12).zeroExtend 64 = BitVec.ofNat 64 640 := rfl
  have hsp3 : (sp3 b2).toNat < (b2 + BitVec.ofNat 64 144).toNat := by
    rw [toNat_add_of _ _ (by omega)]; omega
  have hsb : ∀ a, stackBelow p.stackLo (sp3 b2) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a := fun a ha => by
    unfold stackBelow at ha ⊢; omega
  -- add x5, sp, #0x280
  refine stepA 0x10043f0#64 13296 (.addSubImm .W64 .ADD (.gpr 5#5) .sp 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 5#5 (t.sp + (0x280#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide) (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- bl chacha20_poly1305_open
  refine stepA 0x10043f4#64 13300 (.bl 0x37cc#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x37cc#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by show (Y b).pc + 4#64 = _; rw [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { Y b with
    regs := ((Y b).regs.write 5#5 ((Y b).sp + (0x280#12).zeroExtend 64)).write 30#5
      ((Y b).pc + 4#64 + 4#64),
    pc := (Y b).pc + 4#64 + 0x37cc#64 }) (fun b => rfl) ?_
  have hGU : OGen p s b2 (fun b => { Y b with
      regs := ((Y b).regs.write 5#5 ((Y b).sp + (0x280#12).zeroExtend 64)).write 30#5
        ((Y b).pc + 4#64 + 4#64),
      pc := (Y b).pc + 4#64 + 0x37cc#64 }) := by
    refine OGen.ofWrote H hG (fun b => Wrote.refl _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => ?_) (fun b => ?_) (fun b => ?_)
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hreg : ∀ b, ∀ i : BitVec 5, i ≠ 5#5 → i ≠ 30#5 →
      (((Y b).regs.write 5#5 ((Y b).sp + (0x280#12).zeroExtend 64)).write 30#5
        ((Y b).pc + 4#64 + 4#64)).read i = (Y b).regs.read i := by
    intro b i h5 h30
    rw [rd_ne _ _ _ _ h30, rd_ne _ _ _ _ h5]
  have hr5 : ∀ b, (((Y b).regs.write 5#5 ((Y b).sp + (0x280#12).zeroExtend 64)).write 30#5
        ((Y b).pc + 4#64 + 4#64)).read 5#5 = sp3 b2 + BitVec.ofNat 64 640 := by
    intro b
    rw [rd_ne _ _ _ _ (by decide), rd_same, hG.sp b, e640]
  have hr30 : ∀ b, (((Y b).regs.write 5#5 ((Y b).sp + (0x280#12).zeroExtend 64)).write 30#5
        ((Y b).pc + 4#64 + 4#64)).read 30#5 = 0x10043f8#64 := by
    intro b
    rw [rd_same, hpc b]; rfl
  have hfr : ∀ a, InBuf (sp3 b2 + BitVec.ofNat 64 640, 48) a →
      ∃ i, i < 48 ∧ a = sp3 b2 + BitVec.ofNat 64 640 + BitVec.ofNat 64 i :=
    fun a ha => H.inBufFr (by omega) ha
  have hinB : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], ∀ a, InBuf x a →
      ∀ i, i < 48 → a ≠ sp3 b2 + BitVec.ofNat 64 640 + BitVec.ofNat 64 i := by
    intro x hx a ha i hi e
    subst e
    exact hns x hx _ ha (H.frame 640 48 (by omega) i hi).1
  refine oreach_leaf (ChachaPolyCt.kernelOpenOk k hk)
    ⟨callSec p pk (fun _ => False), p.stackLo,
      ⟨out, inp, n, ad, adLen, sp3 b2 + BitVec.ofNat 64 640, 0#64, 0⟩⟩
    H hGU (fun b => by show (Y b).pc + 4#64 + 0x37cc#64 = _; rw [hpc b]; rfl) 0x10043f8#64
    (fun b => hr30 b) (by decide) (by decide) rfl (fun b => ?_) ?_ (fun h h' => ?_) ?_
    (fun T hGT hpcT hpost => ?_)
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [kShape]; omega)⟩,
      by simp [kShape], by simp [kShape], by simp [kShape], fun i hi h => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ⟨hsd, ?_, ?_, by show n + 0 < 2 ^ 38 - 64; omega, hl⟩⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [kShape] at hi; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 0#5 = out
        rw [hreg b _ (by decide) (by decide)]; exact hx0 b
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 1#5 = inp
        rw [hreg b _ (by decide) (by decide)]; exact hx1 b
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 2#5 = len64 n
        rw [hreg b _ (by decide) (by decide)]; exact hx2 b
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 3#5 = ad
        rw [hreg b _ (by decide) (by decide)]; exact hx3 b
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 4#5 = len64 adLen
        rw [hreg b _ (by decide) (by decide)]; exact hx4 b
      · exact hr5 b
    · simp only [kShape] at hi
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hi
      · exact h (Or.inl (by omega))
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h (Or.inr rfl)
    · simp (config := { decide := true }) only [kShape, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, List.singleton_append, List.append_nil]
      rintro x (rfl | rfl | rfl | rfl)
      · have := hb (inp, n) (by simp); exact ⟨by dsimp only at this ⊢; omega, by dsimp only at this ⊢; omega⟩
      · have := hb (ad, adLen) (by simp); exact ⟨by dsimp only at this ⊢; omega, by dsimp only at this ⊢; omega⟩
      · have := hb (out, n) (by simp); exact ⟨by dsimp only at this ⊢; omega, by dsimp only at this ⊢; omega⟩
      · refine ⟨by show (48 : Nat) < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 640).toNat + 48 ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
    · simp (config := { decide := true }) only [kShape, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, List.append_nil]
      rintro x (rfl | rfl) a ha
      · exact isReadable_congr ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩ (hrd b _ (by simp) a ha)
      · exact isReadable_congr ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩ (hrd b _ (by simp) a ha)
    · simp (config := { decide := true }) only [kShape, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) a ha
      · exact (hGU.mem b).isRw (hrw b a ha)
      · obtain ⟨i, hi, rfl⟩ := hfr a ha
        exact (hGU.mem b).isRw (H.stk b _ (H.frame 640 48 (by omega) i hi).1).1
    · simp (config := { decide := true }) only [kShape, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, List.singleton_append, List.append_nil]
      rintro x (rfl | rfl | rfl | rfl) a ha h'
      · exact hns _ (by simp) a ha (hsb a ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩)
      · exact hns _ (by simp) a ha (hsb a ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩)
      · exact hns _ (by simp) a ha (hsb a ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩)
      · obtain ⟨i, hi, rfl⟩ := hfr a ha
        exact H.nsb (by omega) ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩
    · simp (config := { decide := true }) only [kShape, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) a ha hf
      · exact H.gwI b a (hgw b a ha) (frozen_image hf)
      · obtain ⟨i, hi, rfl⟩ := hfr a ha
        exact (H.stk b _ (H.frame 640 48 (by omega) i hi).1).2 (frozen_image hf)
    · refine ⟨by show p.stackLo.toNat + 1024 ≤ (Y b).sp.toNat; rw [hG.sp b]; omega,
        by show (Y b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (hsb a ha')
      exact ⟨(hG.mem b).isRw hS.1, hS.2⟩
    · simp (config := { decide := true }) only [kShape, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, List.singleton_append, List.append_nil]
      rintro x (rfl | rfl | rfl) a ha ha'
      · obtain ⟨i, hi, rfl⟩ := hfr a ha; exact hinB _ (by simp) _ ha' i hi rfl
      · obtain ⟨i, hi, rfl⟩ := hfr a ha; exact hinB _ (by simp) _ ha' i hi rfl
      · obtain ⟨i, hi, rfl⟩ := hfr a ha; exact hinB _ (by simp) _ ha' i hi rfl
    · show readLe (Y b).mem (sp3 b2 + BitVec.ofNat 64 640 + 32#64) 4 = 0
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, nfk]
      exact readLe_zero 4 _ _ (hz b)
  · refine lowEq_callSec pk _ H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm)
      (by show (Y false).pc + _ + _ = (Y true).pc + _ + _; rw [hpc, hpc])
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 := by bv_omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · show (((Y false).regs.write 5#5 _).write 30#5 _).read 0#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 0#5
        rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx0, hx0]
      · show (((Y false).regs.write 5#5 _).write 30#5 _).read 1#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 1#5
        rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx1, hx1]
      · show (((Y false).regs.write 5#5 _).write 30#5 _).read 2#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 2#5
        rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx2, hx2]
      · show (((Y false).regs.write 5#5 _).write 30#5 _).read 3#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 3#5
        rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx3, hx3]
      · show (((Y false).regs.write 5#5 _).write 30#5 _).read 4#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 4#5
        rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx4, hx4]
      · exact (hr5 false).trans (hr5 true).symm
    · exact (hr30 false).trans (hr30 true).symm
  · exact h (by simpa [plainSecOut, Secrets.afterCall, callSec] using h')
  · rintro b c ⟨x, hx, hc⟩
    simp (config := { decide := true }) only [kShape, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨hgw b c hc, fun hr => hns _ (by simp) c hc ?_⟩
      unfold InRange at hr; unfold stackBelow; rw [toNat_add_of _ _ (by omega)]; omega
    · obtain ⟨i, hi, rfl⟩ := hfr c hc
      exact H.inA b 640 48 (by omega) i hi
  · -- b 0x100480c
    refine stepA 0x10043f8#64 13304 (.b 0x414#64)
      (fun _ t => { t with pc := t.pc + 0x414#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGT.good hpcT (hne _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
    -- bytes outside the kernel's footprint
    have mf : ∀ b a, ¬ InBuf (out, n) a → ¬ InBuf (sp3 b2 + BitVec.ofNat 64 640, 48) a →
        ¬ stackBelow p.stackLo (sp3 b2) a → (T b).mem.read8 a = (Y b).mem.read8 a := by
      intro b a h1 h2 h3
      refine ((hpost b).1.2.1 a ?_).2.2
      rintro (⟨x, hx, hc⟩ | hs)
      · simp (config := { decide := true }) only [kShape, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h1 hc
        · exact h2 hc
      · exact h3 ⟨hs.1, lt_of_lt_of_eq hs.2 (congrArg BitVec.toNat (hG.sp b))⟩
    have hoff : ∀ a, ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a →
        ¬ InBuf (sp3 b2 + BitVec.ofNat 64 640, 48) a ∧ ¬ stackBelow p.stackLo (sp3 b2) a := by
      intro a ha
      refine ⟨fun h => ?_, fun h => ha (hsb a h)⟩
      obtain ⟨i, hi, rfl⟩ := hfr a h
      exact ha (H.frame 640 48 (by omega) i hi).1
    have hsY : ∀ b x, x ∈ [(inp, n), (ad, adLen), (out, n)] →
        readBytes (Y b).mem x.1 x.2 = readBytes (s b).mem x.1 x.2 := by
      intro b x hx
      refine readBytes_congr fun j hj => (hw b).rd _ (hns x hx _ (inBuf_add (hb x hx) hj))
    refine hcont _ ⟨hGT.pcUpd _, fun b => by show (T b).pc + 0x414#64 = _; rw [hpcT b]; rfl,
      fun b => ?_, fun b => ?_, fun b => ?_⟩
    · show (T b).mem.read64 _ = _
      rw [read64_congr (P := fun a => (T b).mem.read8 a = (Y b).mem.read8 a) (fun a h => h) _
        (fun i hi => ?_)]
      · exact ho120 b
      · refine mf b _ (fun hc => hns (out, n) (by simp) _ hc (H.frame 120 8 (by omega) i hi).1)
          (fun hc => H.nin (o := 120) (i := i) (o' := 640) (n := 48) (by omega) (by omega)
            (by omega) hc) (H.nsb (by omega))
    · show readBytes (T b).mem _ 16 = _
      rw [(hpost b).2]
      show ChachaPolyBoringssl.aeadTag (readBytes (Y b).mem _ 32) (readBytes (Y b).mem _ 12)
        (readBytes (Y b).mem ad adLen) (readBytes (Y b).mem inp n) = _
      rw [hkey b, show sp3 b2 + BitVec.ofNat 64 640 + 36#64 = sp3 b2 + BitVec.ofNat 64 676 by
          rw [show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, nfk],
        hnon b, hsY b (ad, adLen) (by simp), hsY b (inp, n) (by simp)]
    · show readBytes (T b).mem _ _ = _
      refine readBytes_congr fun j hj => ?_
      have hj' : InBuf (p.tag.1, p.tagLen) (p.tag.1 + BitVec.ofNat 64 j) :=
        inBuf_add (x := (p.tag.1, p.tagLen)) htb hj
      obtain ⟨h1, h2⟩ := htg _ hj'
      rw [mf b _ h2 (hoff _ h1).1 (hoff _ h1).2]
      exact (hw b).rd _ h1

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Args
/-!
# q791 `open_asm1_chacha`: the kernel's arguments (0x100438c / 0x10043dc → 0x10043f0)

No iovec: `mov x1, xzr; mov x0, xzr; mov x2, xzr; cbz x20`; one iovec:
`ldp x0, x1, [x21]; ldr x2, [x21, #16]; cbnz x20`. Then the AD chunk: `ldp x3, x4, [x19]; b`
(0x100439c) or `mov x3, xzr; mov x4, xzr` (0x10043e8).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

/-- An argument array of the method in the runs' memory: readable, out of the write set, with its
doublewords. -/
theorem oarr_read {p : ApiArgs} {s Z : Bool → State} {b2 : BitVec 64} (hG : OGen p s b2 Z)
    (b : Bool) (at_ : BitVec 64) (len o : Nat) (ho : o + 8 ≤ len)
    (h : ∀ i, i < len → IsReadable (s b).mem (at_ + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueOpenShape p) (s b) (at_ + BitVec.ofNat 64 i)) :
    (Z b).mem.canRead (at_ + BitVec.ofNat 64 o) 8 = true ∧
      (Z b).mem.read64 (at_ + BitVec.ofNat 64 o) = (s b).mem.read64 (at_ + BitVec.ofNat 64 o) := by
  refine ⟨canRead_r fun i hi => ?_, read64_congr (P := fun x => ¬ GW p (glueOpenShape p) (s b) x)
    (fun x hx => (hG.mem b).rd x hx) _ (fun i hi => ?_)⟩
  · rw [nfk]; exact isReadable_congr ⟨(hG.mem b).perm _, (hG.mem b).vm _⟩ (h _ (by omega)).1
  · rw [nfk]; exact (h _ (by omega)).2

theorem DB.upd {p : ApiArgs} {s Z : Bool → State} {b2 : BitVec 64} (h : DB p s b2 Z)
    (R : Bool → RegFile) (ps : Bool → PState) (f : Bool → BitVec 64) :
    DB p s b2 (fun b => { Z b with regs := R b, pstate := ps b, pc := f b }) :=
  ⟨h.wst, h.o120, h.key, h.z672, h.non⟩

theorem AtM.db {p : ApiArgs} {s T : Bool → State} {b2 pcR : BitVec 64} (h : AtM p s b2 pcR T) :
    DB p s b2 T := ⟨h.wst, h.o120, h.key, h.z672, h.non⟩

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem adSegO {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s : Bool → State)
    (b2 : BitVec 64) (Q : (Bool → State) → Prop) (Z : Bool → State) (H : OHyp p s b2)
    (hG : OGen p s b2 Z) (hD : DB p s b2 Z)
    (hpc : ∀ b, (Z b).pc = if p.adv = [] then 0x10043e8#64 else 0x100439c#64)
    (out inp : BitVec 64) (n : Nat)
    (hx0 : ∀ b, (Z b).regs.read 0#5 = out) (hx1 : ∀ b, (Z b).regs.read 1#5 = inp)
    (hx2 : ∀ b, (Z b).regs.read 2#5 = BitVec.ofNat 64 n)
    (hx19 : ∀ b, (Z b).regs.read 19#5 = p.advAt)
    (hadv : p.adv.length ≤ 1)
    (hadR : ∀ b i, i < 16 * p.adv.length → IsReadable (s b).mem (p.advAt + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueOpenShape p) (s b) (p.advAt + BitVec.ofNat 64 i))
    (hadV : ∀ b a, p.adv = [a] → (s b).mem.read64 (p.advAt + BitVec.ofNat 64 0) = a.1 ∧
      (s b).mem.read64 (p.advAt + BitVec.ofNat 64 8) = BitVec.ofNat 64 a.2)
    (hK : KIn p s b2 out inp n (adO p).1 (adO p).2)
    (hcont : ∀ T, AtK p s b2 inp n (adO p).1 (adO p).2 T → Reach k s T Q) :
    Reach k s Z Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  rcases h : p.adv with _ | ⟨a, l⟩
  · simp only [h, if_true] at hpc
    have eA : adO p = (0#64, 0) := by simp [adO, h]
    rw [eA] at hK hcont
    -- mov x3, xzr; mov x4, xzr
    refine stepA 0x10043e8#64 13288 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 3#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hG.good hpc (hne _ (by decide) (by decide)) (fun b => exec_movx0 _ _ rfl) ?_
    refine stepA 0x10043ec#64 13292 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 4#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hG.good (fun b => by show (Z b).pc + 4#64 = _; rw [hpc b]; rfl)
      (hne _ (by decide) (by decide)) (fun b => exec_movx0 _ _ rfl) ?_
    refine reach_norm (fun b => { Z b with
      regs := ((Z b).regs.write 3#5 0#64).write 4#5 0#64,
      pstate := (Z b).pstate, pc := (Z b).pc + 4#64 + 4#64 }) (fun b => rfl) ?_
    have hD' := hD.upd (fun b => ((Z b).regs.write 3#5 0#64).write 4#5 0#64) (fun b => (Z b).pstate)
      (fun b => (Z b).pc + 4#64 + 4#64)
    refine kcallO hk p s b2 Q _ H (hG.regUpd _ _ _ (fun b => ?_) (fun b => ?_) (fun b => ?_))
      hD'.wst (fun b => by show (Z b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl) hD'.o120 hD'.key
      hD'.z672 hD'.non out inp 0#64 n 0
      (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) hK.hb hK.hns hK.hrd
      hK.hrw hK.hgw hK.hsd hK.hn hK.hl hK.htb hK.htg hcont
    any_goals (simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    · exact hx0 b
    · exact hx1 b
    · exact hx2 b
  · have hl : l = [] := by
      rcases l with _ | ⟨_, _⟩
      · rfl
      · rw [h] at hadv; simp at hadv
    subst hl
    have eA : adO p = a := by simp [adO, h]
    rw [eA] at hK hcont
    have hpc' : ∀ b, (Z b).pc = 0x100439c#64 := fun b => by rw [hpc b, h]; simp
    have hr := fun b o (ho : o + 8 ≤ 16) => oarr_read hG b p.advAt 16 o ho
      (fun i hi => hadR b i (by rw [h]; simp; omega))
    -- ldp x3, x4, [x19]
    refine stepLdpR 0x100439c#64 13212 3#5 4#5 (.Offset (.gpr 19#5) 0#64) p.advAt
      (fun _ => a.1) (fun _ => BitVec.ofNat 64 a.2)
      rfl rfl (by decide) (by decide) rfl rfl hG.good hpc' (hne _ (by decide) (by decide))
      (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
      rw [hx19 b, BitVec.add_zero]
    · have := (hr b 0 (by omega)).1; rwa [BitVec.add_zero] at this
    · have := (hr b 8 (by omega)).1; rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
    · have := (hr b 0 (by omega)).2
      rw [BitVec.add_zero] at this
      rw [this, ← BitVec.add_zero p.advAt, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact (hadV b a h).1
    · have := (hr b 8 (by omega)).2
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, this]
      exact (hadV b a h).2
    -- b 0x10043f0
    refine stepA 0x10043a0#64 13216 (.b 0x50#64)
      (fun _ t => { t with pc := t.pc + 0x50#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
    refine reach_norm (fun b => { Z b with
      regs := ((Z b).regs.write 3#5 a.1).write 4#5 (BitVec.ofNat 64 a.2),
      pstate := (Z b).pstate, pc := 0x100439c#64 + 4#64 + 0x50#64 }) (fun b => rfl) ?_
    have hD' := hD.upd (fun b => ((Z b).regs.write 3#5 a.1).write 4#5 (BitVec.ofNat 64 a.2))
      (fun b => (Z b).pstate) (fun b => 0x100439c#64 + 4#64 + 0x50#64)
    refine kcallO hk p s b2 Q _ H (hG.regUpd _ _ _ (fun b => ?_) (fun b => ?_) (fun b => ?_))
      hD'.wst (fun b => rfl) hD'.o120 hD'.key hD'.z672 hD'.non out inp a.1 n a.2
      (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) hK.hb hK.hns hK.hrd
      hK.hrw hK.hgw hK.hsd hK.hn hK.hl hK.htb hK.htg hcont
    any_goals (simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    · exact hx0 b
    · exact hx1 b
    · exact hx2 b

/-- The `cbz`/`cbnz x20` on the AD count, as a branch to the AD code. -/
theorem adv_branch {p : ApiArgs} (hadv : p.adv.length ≤ 1) (r : BitVec 64)
    (hr : r = BitVec.ofNat 64 p.adv.length) :
    (p.adv = [] → r = 0#64) ∧ (p.adv ≠ [] → r ≠ 0#64) := by
  subst hr
  refine ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
  have : p.adv.length = 1 := by
    have : p.adv.length ≠ 0 := fun h0 => h (List.eq_nil_of_length_eq_zero h0)
    omega
  rw [this]; decide

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
/-- No iovec: zero `x0`–`x2`, then the AD code. -/
theorem argsA {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s : Bool → State)
    (b2 : BitVec 64) (Q : (Bool → State) → Prop) (T : Bool → State) (H : OHyp p s b2)
    (hT : AtM p s b2 0x100438c#64 T)
    (hadv : p.adv.length ≤ 1)
    (hadR : ∀ b i, i < 16 * p.adv.length → IsReadable (s b).mem (p.advAt + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueOpenShape p) (s b) (p.advAt + BitVec.ofNat 64 i))
    (hadV : ∀ b a, p.adv = [a] → (s b).mem.read64 (p.advAt + BitVec.ofNat 64 0) = a.1 ∧
      (s b).mem.read64 (p.advAt + BitVec.ofNat 64 8) = BitVec.ofNat 64 a.2)
    (hK : KIn p s b2 0#64 0#64 0 (adO p).1 (adO p).2)
    (hcont : ∀ T', AtK p s b2 0#64 0 (adO p).1 (adO p).2 T' → Reach k s T' Q) :
    Reach k s T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hG := hT.gen
  refine stepA 0x100438c#64 13196 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := 0x1004390#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hT.pc (hne _ (by decide) (by decide)) (fun b => by rw [exec_movx0 _ _ rfl, hT.pc b]; rfl) ?_
  refine stepA 0x1004390#64 13200 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_movx0 _ _ rfl) ?_
  refine stepA 0x1004394#64 13204 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_movx0 _ _ rfl) ?_
  -- cbz x20
  refine stepA 0x1004398#64 13208 (.cbz .W64 false (.gpr 20#5) 0x50#64)
    (fun _ t => { t with pc := if p.adv = [] then t.pc + 0x50#64 else t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · have e20 : ((((T b).regs.write 1#5 0#64).write 0#5 0#64).write 2#5 0#64).read 20#5
        = BitVec.ofNat 64 p.adv.length := by
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hT.x20 b]
    have hab := adv_branch hadv _ e20
    by_cases ha : p.adv = []
    · rw [if_pos ha]
      exact exec_cbz_z _ _ _ rfl (hab.1 ha)
    · rw [if_neg ha]
      exact exec_cbz_nz _ _ _ rfl (hab.2 ha)
  refine reach_norm (fun b => { T b with
    regs := (((T b).regs.write 1#5 0#64).write 0#5 0#64).write 2#5 0#64,
    pstate := (T b).pstate,
    pc := if p.adv = [] then 0x10043e8#64 else 0x100439c#64 }) (fun b => rfl) ?_
  refine adSegO hk p s b2 Q _ H (hG.regUpd _ _ _ (fun b => ?_) (fun b => ?_) (fun b => ?_))
    (hT.db.upd _ _ _) (fun _ => rfl) 0#64 0#64 0 (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) hadv hadR hadV hK hcont
  any_goals (dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  all_goals first | rfl | exact hT.x19 b

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
/-- One iovec `v`: load it into `x0`–`x2`, then the AD code. -/
theorem argsB {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s : Bool → State)
    (b2 : BitVec 64) (Q : (Bool → State) → Prop) (T : Bool → State) (H : OHyp p s b2)
    (v : Iovec) (hT : AtM p s b2 0x10043dc#64 T) (hx21 : ∀ b, (T b).regs.read 21#5 = p.iovAt)
    (hivR : ∀ b i, i < 24 → IsReadable (s b).mem (p.iovAt + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueOpenShape p) (s b) (p.iovAt + BitVec.ofNat 64 i))
    (hivV : ∀ b, (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 0) = v.1 ∧
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 8) = v.2.1 ∧
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 16) = BitVec.ofNat 64 v.2.2)
    (hadv : p.adv.length ≤ 1)
    (hadR : ∀ b i, i < 16 * p.adv.length → IsReadable (s b).mem (p.advAt + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueOpenShape p) (s b) (p.advAt + BitVec.ofNat 64 i))
    (hadV : ∀ b a, p.adv = [a] → (s b).mem.read64 (p.advAt + BitVec.ofNat 64 0) = a.1 ∧
      (s b).mem.read64 (p.advAt + BitVec.ofNat 64 8) = BitVec.ofNat 64 a.2)
    (hK : KIn p s b2 v.1 v.2.1 v.2.2 (adO p).1 (adO p).2)
    (hcont : ∀ T', AtK p s b2 v.2.1 v.2.2 (adO p).1 (adO p).2 T' → Reach k s T' Q) :
    Reach k s T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hG := hT.gen
  have hr := fun b o (ho : o + 8 ≤ 24) => oarr_read hG b p.iovAt 24 o ho
    (fun i hi => hivR b i (by omega))
  -- ldp x0, x1, [x21]
  refine stepLdpR 0x10043dc#64 13276 0#5 1#5 (.Offset (.gpr 21#5) 0#64) p.iovAt
    (fun _ => v.1) (fun _ => v.2.1)
    rfl rfl (by decide) (by decide) rfl rfl hG.good hT.pc (hne _ (by decide) (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    rw [hx21 b, BitVec.add_zero]
  · have := (hr b 0 (by omega)).1; rwa [BitVec.add_zero] at this
  · have := (hr b 8 (by omega)).1; rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  · have := (hr b 0 (by omega)).2
    rw [BitVec.add_zero] at this
    rw [this, ← BitVec.add_zero p.iovAt, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact (hivV b).1
  · have := (hr b 8 (by omega)).2
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, this]
    exact (hivV b).2.1
  -- ldr x2, [x21, #16]
  refine stepLdrR 0x10043e0#64 13280 2#5 (.Offset (.gpr 21#5) 0x10#64) (p.iovAt + BitVec.ofNat 64 16)
    (fun _ => BitVec.ofNat 64 v.2.2)
    rfl rfl (by decide) (by decide) rfl hG.good (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    show ((((T b).regs.write 0#5 v.1).write 1#5 v.2.1).read 21#5 + 0x10#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx21 b]
  · exact (hr b 16 (by omega)).1
  · exact (hr b 16 (by omega)).2.trans (hivV b).2.2
  -- cbnz x20
  refine stepA 0x10043e4#64 13284 (.cbz .W64 true (.gpr 20#5) 0xffffffffffffffb8#64)
    (fun _ t => { t with pc := if p.adv = [] then t.pc + 4#64 else t.pc + 0xffffffffffffffb8#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · have e20 : ((((T b).regs.write 0#5 v.1).write 1#5 v.2.1).write 2#5
        (BitVec.ofNat 64 v.2.2)).read 20#5 = BitVec.ofNat 64 p.adv.length := by
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hT.x20 b]
    have hab := adv_branch hadv _ e20
    by_cases ha : p.adv = []
    · rw [if_pos ha]
      exact exec_cbnz_z _ _ _ rfl (hab.1 ha)
    · rw [if_neg ha]
      exact exec_cbnz_nz _ _ _ rfl (hab.2 ha)
  refine reach_norm (fun b => { T b with
    regs := (((T b).regs.write 0#5 v.1).write 1#5 v.2.1).write 2#5 (BitVec.ofNat 64 v.2.2),
    pstate := (T b).pstate,
    pc := if p.adv = [] then 0x10043e0#64 + 4#64 + 4#64
      else 0x10043e0#64 + 4#64 + 0xffffffffffffffb8#64 }) (fun b => rfl) ?_
  have e1 : (0x10043e0#64 + 4#64 + 4#64 : BitVec 64) = 0x10043e8#64 := by decide
  have e2 : (0x10043e0#64 + 4#64 + 0xffffffffffffffb8#64 : BitVec 64) = 0x100439c#64 := by decide
  refine adSegO hk p s b2 Q _ H (hG.regUpd _ _ _ (fun b => ?_) (fun b => ?_) (fun b => ?_))
    (hT.db.upd _ _ _) (fun _ => by dsimp only; rw [e1, e2]) v.1 v.2.1 v.2.2 (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) hadv hadR hadV hK hcont
  any_goals (dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  all_goals first | rfl | exact hT.x19 b

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Cmp
/-!
# q791 `open_asm1_chacha`: the tag comparison (0x100480c → 0x1004820 / 0x1004860)

`ldr x1, [sp, #0x78]; add x0, sp, #0x280; mov x2, x24; bl CRYPTO_memcmp; cbz w0, 0x1004860`.
`CRYPTO_memcmp`'s result is secret, but in each run it is zero exactly when the computed tag's
first `tag_len` bytes equal the given tag, that is when the verdict `p.ok` (public) holds; so both
runs take the same branch.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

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

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem cmpSeg {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s : Bool → State)
    (b2 : BitVec 64) (Q : (Bool → State) → Prop) (T : Bool → State) (H : OHyp p s b2)
    (inp : BitVec 64) (n : Nat) (ad : BitVec 64) (adLen : Nat)
    (hT : AtK p s b2 inp n ad adLen T)
    (htl : p.tagLen ≤ 16) (htb : p.tag.1.toNat + p.tagLen ≤ 2 ^ 48)
    (htns : ∀ a, InBuf (p.tag.1, p.tagLen) a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a)
    (htrd : ∀ b a, InBuf (p.tag.1, p.tagLen) a → IsReadable (s b).mem a)
    (hok : ∀ b, (ChachaPolyBoringssl.aeadTag (readBytes (s b).mem (p.q + 8#64) 32)
        (readBytes (s b).mem p.nonce.1 12) (readBytes (s b).mem ad adLen)
        (readBytes (s b).mem inp n)).take p.tagLen = readBytes (s b).mem p.tag.1 p.tagLen ↔
      p.ok = true)
    (hcont : ∀ U, OGen p s b2 U → (∀ b, (U b).pc = if p.ok then 0x1004860#64 else 0x1004820#64) →
      Reach k s U Q) :
    Reach k s T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hT.gen
  have rwT : ∀ b (o n : Nat), o + n ≤ 688 → RwN (T b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  have spal : ∀ b, (T b).spAligned = true := fun b => by
    show ((T b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  have hsp3 : (sp3 b2).toNat < (b2 + BitVec.ofNat 64 144).toNat := by
    rw [toNat_add_of _ _ (by omega)]; omega
  have hsb : ∀ a, stackBelow p.stackLo (sp3 b2) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a := fun a ha => by
    unfold stackBelow at ha ⊢; omega
  -- ldr x1, [sp, #0x78]
  refine stepLdr 0x100480c#64 14348 .W64 .X64 1#5 (.Offset .sp 0x78#64)
    (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1) rfl rfl (by decide) (by decide) rfl
    hG.good hT.pc (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwT b 120 8 (by omega)) (fun b => ?_) ?_
  · show ((T b).sp + 0x78#64, none) = _
    rw [hG.sp b]
  · simp only [ldVal, Mem.readSized]
    exact hT.o120 b
  -- add x0, sp, #0x280
  refine stepA 0x1004810#64 14352 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (t.sp + (0x280#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- mov x2, x24
  refine stepA 0x1004814#64 14356 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 24#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 24#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- bl CRYPTO_memcmp
  refine stepA 0x1004818#64 14360 (.bl 0x19d4#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x19d4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { T b with
    regs := ((((T b).regs.write 1#5 p.tag.1).write 0#5
      ((T b).sp + (0x280#12).zeroExtend 64)).write 2#5 ((T b).regs.read 24#5)).write 30#5
      0x100481c#64,
    pc := cryptoMemcmpAddr }) (fun b => rfl) ?_
  have e640 : (0x280#12).zeroExtend 64 = BitVec.ofNat 64 640 := rfl
  have hGU : OGen p s b2 (fun b => { T b with
    regs := ((((T b).regs.write 1#5 p.tag.1).write 0#5
      ((T b).sp + (0x280#12).zeroExtend 64)).write 2#5 ((T b).regs.read 24#5)).write 30#5
      0x100481c#64,
    pc := cryptoMemcmpAddr }) := by
    refine OGen.ofWrote H hG (fun b => Wrote.refl _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => ?_) (fun b => ?_) (fun b => ?_)
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx24 := hG.x24
  refine oreach_leaf (ChachaPolyCt.memcmpOk k hk)
    ⟨callSec p pr3 (fun _ => False), p.stackLo, ⟨sp3 b2 + BitVec.ofNat 64 640, p.tag.1, p.tagLen⟩⟩
    H hGU (fun _ => rfl) 0x100481c#64 (fun b => ?_) (by decide) (by decide) rfl (fun b => ?_) ?_
    (fun h h' => ?_) ?_ (fun U hGT hpcT hpost => ?_)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [cmpShape]; omega)⟩,
      by simp [cmpShape], by simp [cmpShape], by simp [cmpShape], fun i hi h => ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, trivial⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [cmpShape] at hi; omega
      rcases this with rfl | rfl | rfl
      · show _ = sp3 b2 + BitVec.ofNat 64 640
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hG.sp b, e640]
      · show _ = p.tag.1
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · show _ = len64 p.tagLen
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hx24 b]; rfl
    · simp only [cmpShape] at hi
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hi
      · exact h (Or.inl (by omega))
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h (Or.inr rfl)
    · simp only [cmpShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, List.append_nil]
      rintro x (rfl | rfl)
      · refine ⟨by show p.tagLen < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 640).toNat + p.tagLen ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
      · exact ⟨by show p.tagLen < 2 ^ 64; omega, by show p.tag.1.toNat + p.tagLen ≤ 2 ^ 64; omega⟩
    · simp only [cmpShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) a ha
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        exact isReadable_of_isRw ((hGU.mem b).isRw (H.stk b _ (H.frame 640 p.tagLen (by omega) i hi).1).1)
      · exact isReadable_congr ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩ (htrd b a ha)
    · simp [cmpShape]
    · simp only [cmpShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, List.append_nil]
      rintro x (rfl | rfl) a ha
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        show ¬ stackBelow p.stackLo (T b).sp _
        rw [hG.sp b]; exact H.nsb (by omega)
      · intro h'
        exact htns a ha (hsb a (by rw [← hG.sp b]; exact h'))
    · simp [cmpShape]
    · refine ⟨by show p.stackLo.toNat + 256 ≤ (T b).sp.toNat; rw [hG.sp b]; omega,
        by show (T b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (hsb a ha')
      exact ⟨(hG.mem b).isRw hS.1, hS.2⟩
  · refine lowEq_callSec pr3 (fun _ => False) H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm) rfl
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl <;> dsimp only <;>
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · rw [hG.sp, hG.sp]
      · rw [hx24, hx24]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · exact h (by simpa [plainSecOut, Secrets.afterCall, callSec] using h')
  · rintro b c ⟨x, hx, -⟩
    simp [cmpShape] at hx
  · -- the comparison's result
    have hz : ∀ b, (retInt (U b) = 0#32) ↔ p.ok = true := by
      intro b
      rw [(hpost b).2, ← hok b]
      show readBytes (T b).mem _ p.tagLen = readBytes (T b).mem p.tag.1 p.tagLen ↔ _
      rw [hT.tagk b, ← readBytes_take _ _ htl, hT.tagv b]
    -- cbz w0
    refine stepA 0x100481c#64 14364 (.cbz .W32 false (.gpr 0#5) 0x44#64)
      (fun _ t => { t with pc := if p.ok then t.pc + 0x44#64 else t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGT.good hpcT (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_cbz32 _ _ _ rfl]
      have := hz b
      unfold retInt at this
      change (BitVec.setWidth 32 ((U b).regs.read 0#5) = 0#32) ↔ _ at this
      by_cases ho : p.ok = true
      · rw [if_pos (this.2 ho), if_pos ho]
      · rw [if_neg (fun h => ho (this.1 h)), if_neg ho]
    refine hcont _ (hGT.pcUpd _) (fun b => ?_)
    show (if p.ok then (U b).pc + 0x44#64 else (U b).pc + 4#64) = _
    rw [hpcT b]
    split <;> rfl

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Epi
/-!
# q791 `open_asm1_chacha`: the success return, from 0x1004840 to the wrapper's return

A copy of `Q791.OpenErr.epilogue` without its first instruction (`mov w0, wzr`): `w0` keeps the
value set before the jump to 0x1004840.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epi1 {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x1004840#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, OpenErr.Slots (s b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, RA ((s b).regs.read 30#5))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hQ : ∀ S', Fin1 s T S' → Q S') :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov sp, x29
  refine stepA 0x1004840#64 14400 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl, hx29 b]
  refine stepLdp 0x1004844#64 14404 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1004848#64 14408 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x100484c#64 14412 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1004850#64 14416 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1004854#64 14420 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1004858#64 14424 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b58#64)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x100485c#64 14428 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  -- ldp x29, x30, [sp, #32]
  refine stepLdp 0x1003b58#64 11096 29#5 30#5 (.Offset .sp 0x20#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (hne _ (by decide) (by decide))
    (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 (0 + 96) + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  -- add sp, sp, #0x30
  refine stepA 0x1003b5c#64 11100 (.addSubImm .W64 .ADD .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 144, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 144 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl, nfk]
  -- ret
  refine stepA 0x1003b60#64 11104 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  have hpc' : ∀ b, (s b).regs.read 30#5 = (s b).regs.read 30#5 := fun _ => rfl
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat = 0 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 0#5 (by decide), n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Facts
/-!
# q791 `open_asm1_chacha`: facts from the method's precondition, and the verdict

Open versions (on `glueOpenShape`) of the seal facts: buffers, arrays, argument registers, stack
arguments, the context's key bytes, the iovec's in-place pair; the given tag is disjoint from the
iovec's output (it is an input with no in-place partner). `verdict`: when the checks pass, with at
most one iovec and one AD chunk, `glueOpenOk` holds exactly when the first `tag_len` bytes of
RFC 8439's tag (key from the context, the nonce, the AD chunk, the ciphertext) equal the given tag.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

theorem oall_of_ins {x : Buf} (hx : x ∈ (glueOpenShape p).ins) : x ∈ (glueOpenShape p).all := by
  unfold Shape.all; simp [hx]

theorem oall_of_outs {x : Buf} (hx : x ∈ (glueOpenShape p).outs) : x ∈ (glueOpenShape p).all := by
  unfold Shape.all; simp [hx]

theorem oall_of_arrays {x : Buf} (hx : x ∈ (glueOpenShape p).arrays) :
    x ∈ (glueOpenShape p).all := by
  unfold Shape.all; simp [hx]

theorem obuf_bound (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).all) : x.1.toNat + x.2 ≤ 2 ^ 48 :=
  hA.2.2.2.2.2.2.2.2.2.2.1 x hx

theorem obuf_ns (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).all) {a : BitVec 64} (ha : InBuf x a) :
    ¬ stackBelow p.stackLo s0.sp a :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx a ha).2.1

theorem obuf_rd (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).ins) {a : BitVec 64} (ha : InBuf x a) : IsReadable s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx) a ha

theorem obuf_rw (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).outs) {a : BitVec 64} (ha : InBuf x a) : IsRw s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx) a ha

/-- The bytes of an argument array: readable, outside the write set. -/
theorem oarr_ok (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).arrays) {i : Nat} (hi : i < x.2) :
    IsReadable s0.mem (x.1 + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueOpenShape p) s0 (x.1 + BitVec.ofNat 64 i) := by
  have hb := obuf_bound hA (oall_of_arrays hx)
  have hin := inBuf_add hb hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hrd, -, hall, -, -, hdis, -⟩ := hA
  refine ⟨hrd x (List.mem_append_right _ hx) _ hin, ?_⟩
  rintro (hs | ⟨o, ho, hin'⟩)
  · exact (hall x (oall_of_arrays hx) _ hin).2.1 hs
  · rcases List.mem_append.mp ho with ho | ho
    · exact hdis o (List.mem_append_left _ ho) x (List.mem_append_right _ hx) _ hin' hin
    · simp [glueOpenShape] at ho

theorem oargs_regs (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) :
    s0.regs.read 3#5 = p.nonce.1 ∧ s0.regs.read 5#5 = p.tag.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a3 := hargs.1 3 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have a5 := hargs.1 5 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  exact ⟨by simpa [glueOpenShape] using a3, by simpa [glueOpenShape] using a5⟩

theorem ostack_args (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) :
    s0.mem.read64 (s0.sp + BitVec.ofNat 64 0) = p.advAt ∧
      s0.mem.read64 (s0.sp + BitVec.ofNat 64 8) = BitVec.ofNat 64 p.adv.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a0 := hargs.2 0 (by simp [glueOpenShape])
  have a1 := hargs.2 1 (by simp [glueOpenShape])
  simp only [glueOpenShape, len64] at a0 a1
  refine ⟨?_, ?_⟩
  · rw [read64_of_readLe a0]; simp
  · rw [read64_of_readLe a1]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, BitVec.toNat_ofNat]
    apply BitVec.eq_of_toNat_eq
    simp

/-- The context's bytes: read-write, not in `others` (so not on the stack). -/
theorem octx (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p (glueOpenShape p) s0)
    (hG : GluePre p s0) {i : Nat} (hi : i < 576) :
    IsRw s0.mem (p.q + BitVec.ofNat 64 i) ∧ ¬ env.others (p.q + BitVec.ofNat 64 i) := by
  obtain ⟨hHI, -⟩ := hA
  obtain ⟨⟨hq0, e, he, -, hine⟩, -⟩ := hG
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2 e he
  have hqq : p.q.toNat < 2 ^ 48 := by
    have := hine p.q ⟨hq0, by unfold InRange; simp [ctxSize]⟩
    have := hlive.1
    unfold InRange at *
    omega
  have hin : CtxObj p.q (p.q + BitVec.ofNat 64 i) := by
    refine ⟨hq0, ?_⟩
    unfold InRange ctxSize
    rw [toNat_add_of _ _ (by omega)]
    omega
  exact ⟨(hlive.2 _ (hine _ hin)).1, (hlive.2 _ (hine _ hin)).2.1⟩

theorem octx_key (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p (glueOpenShape p) s0)
    (hG : GluePre p s0) {i : Nat} (hi : i < 32) :
    IsRw s0.mem (p.q + 8#64 + BitVec.ofNat 64 i) ∧
      ¬ stackBelow p.stackLo s0.sp (p.q + 8#64 + BitVec.ofNat 64 i) := by
  rw [show p.q + 8#64 + BitVec.ofNat 64 i = p.q + BitVec.ofNat 64 (8 + i) by
    rw [BitVec.add_assoc, BitVec.ofNat_add]]
  have h := octx hH hA hG (i := 8 + i) (by omega)
  exact ⟨h.1, fun hs => h.2 (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hs)⟩

theorem oiov_arr : (p.iovAt, 24 * p.iov.length) ∈ (glueOpenShape p).arrays := by
  simp [glueOpenShape, vecArrays]

theorem oad_arr : (p.advAt, 16 * p.adv.length) ∈ (glueOpenShape p).arrays := by
  simp [glueOpenShape, vecArrays]

theorem oiov_in {v : Iovec} (hv : p.iov = [v]) : (v.2.1, v.2.2) ∈ (glueOpenShape p).ins := by
  simp [glueOpenShape, hv, Iovec.inBuf]

theorem oiov_out {v : Iovec} (hv : p.iov = [v]) : (v.1, v.2.2) ∈ (glueOpenShape p).outs := by
  simp [glueOpenShape, hv, Iovec.outBuf]

theorem oad_in {a : Buf} (ha : p.adv = [a]) : a ∈ (glueOpenShape p).ins := by
  simp [glueOpenShape, ha]

theorem ononce_in : p.nonce ∈ (glueOpenShape p).ins := by
  simp [glueOpenShape]

theorem otag_in : p.tag ∈ (glueOpenShape p).ins := by
  simp [glueOpenShape]

theorem ogw_out {x : Buf} (hx : x ∈ (glueOpenShape p).outs) {a : BitVec 64} (ha : InBuf x a) :
    GW p (glueOpenShape p) s0 a :=
  Or.inr ⟨x, List.mem_append_left _ hx, ha⟩

theorem oiov_sd (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {v : Iovec} (hv : p.iov = [v]) :
    SameOrDisjoint (v.1, v.2.2) (v.2.1, v.2.2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -⟩ := hA
  have h := hal 0 (by simp [glueOpenShape, hv]) (1 + p.adv.length)
    (by simp [glueOpenShape, hv]; omega)
  have e1 : ((glueOpenShape p).outs[0]'(by simp [glueOpenShape, hv])) = (v.1, v.2.2) := by
    simp [glueOpenShape, hv, Iovec.outBuf]
  have e2 : ((glueOpenShape p).ins[1 + p.adv.length]'(by simp [glueOpenShape, hv]; omega)) =
      (v.2.1, v.2.2) := by
    simp only [glueOpenShape, hv, List.map_cons, List.map_nil]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [Iovec.inBuf]
  rw [e1, e2] at h
  rcases h with h | ⟨-, h⟩
  · exact Or.inr h
  · exact Or.inl h

/-- The given tag shares no byte with the iovec's output. -/
theorem otag_disj (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {v : Iovec} (hv : p.iov = [v]) :
    BufDisjoint (v.1, v.2.2) p.tag := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -⟩ := hA
  have h := hal 0 (by simp [glueOpenShape, hv]) (2 + p.adv.length)
    (by simp [glueOpenShape, hv]; omega)
  have e1 : ((glueOpenShape p).outs[0]'(by simp [glueOpenShape, hv])) = (v.1, v.2.2) := by
    simp [glueOpenShape, hv, Iovec.outBuf]
  have e2 : ((glueOpenShape p).ins[2 + p.adv.length]'(by simp [glueOpenShape, hv]; omega)) =
      p.tag := by
    simp only [glueOpenShape, hv, List.map_cons, List.map_nil]
    rw [List.getElem_append_right (by simp; omega)]
    simp
  rw [e1, e2] at h
  rcases h with h | ⟨h, -⟩
  · exact h
  · simp [glueOpenShape, iovInplace, hv] at h

theorem oiov_small {v : Iovec} (hv : p.iov = [v])
    (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit) : v.2.2 < 2 ^ 38 - 64 := by
  simp only [hv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    callLimit] at hsmall
  omega

end

theorem adO_nil {p : ApiArgs} (h : p.adv = []) : adO p = (0#64, 0) := by simp [adO, h]

theorem adO_one {p : ApiArgs} {a : Buf} (h : p.adv = [a]) : adO p = a := by simp [adO, h]

theorem iovO_nil {p : ApiArgs} (h : p.iov = []) : iovO p = (0#64, 0#64, 0) := by simp [iovO, h]

theorem iovO_one {p : ApiArgs} {v : Iovec} (h : p.iov = [v]) : iovO p = v := by simp [iovO, h]

theorem ad_flat {p : ApiArgs} (m : Memory) (hadv : p.adv.length ≤ 1) :
    (p.adv.map (bufBytes m)).flatten = readBytes m (adO p).1 (adO p).2 := by
  rcases h : p.adv with _ | ⟨a, l⟩
  · rw [adO_nil h]; rfl
  · have hl : l = [] := by
      rcases l with _ | ⟨_, _⟩
      · rfl
      · rw [h] at hadv; simp at hadv
    subst hl
    rw [adO_one h]
    simp [bufBytes]

theorem ct_flat {p : ApiArgs} (m : Memory) (hiov : p.iov.length ≤ 1) :
    (p.iov.map fun v => bufBytes m v.inBuf).flatten = readBytes m (iovO p).2.1 (iovO p).2.2 := by
  rcases h : p.iov with _ | ⟨v, l⟩
  · rw [iovO_nil h]; rfl
  · have hl : l = [] := by
      rcases l with _ | ⟨_, _⟩
      · rfl
      · rw [h] at hiov; simp at hiov
    subst hl
    rw [iovO_one h]
    simp [bufBytes, Iovec.inBuf]

/-- The verdict, when the checks pass. -/
theorem verdict {p : ApiArgs} {m : Memory} (hae : p.ae = .chacha)
    (htlm : (m.read8 (p.q + ctxTagLenOff)).toNat = p.tagLen)
    (hn : p.nonce.2 = 12) (ht : p.tag.2 = p.tagLen)
    (hsum : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1) :
    glueOpenOk p m = true ↔
      (ChachaPolyBoringssl.aeadTag (readBytes m (p.q + 8#64) 32) (readBytes m p.nonce.1 12)
        (readBytes m (adO p).1 (adO p).2) (readBytes m (iovO p).2.1 (iovO p).2.2)).take
          p.tagLen = readBytes m p.tag.1 p.tagLen := by
  unfold glueOpenOk detachedOk
  rw [ad_flat m hadv, ← ct_flat m hiov, OpenErr.len_ct]
  simp only [ctxOfBytes, bufBytes, OpenErr.len_readBytes, hae, htlm, nonceLen, hn, ht, hsum,
    coreKeyNonce, ctxKeyOff, decide_true, Bool.true_and, decide_eq_true_eq]

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Ok
/-!
# q791 `open_asm1_chacha`: the tags agree, return 1 (0x1004860 → the wrapper's return)

`mov w0, #1; b 0x1004840`, the epilogue (`epi1`), and the stop's obligations: low equivalence
for `apiSecOut`, `ApiPost` (`apiPost_quiet`: only stack and output bytes changed), the context
kept, `w0 = 1 = boolInt p.ok`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

set_option maxHeartbeats 4000000 in
theorem finS {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (H : OHyp p s b2)
    (hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b)) (hGP : ∀ b, GluePre p (s b))
    (hdit : ∀ b, (s b).dit = true) (h30 : ¬ p.sec.regs 30)
    (U : Bool → State) (hG : OGen p s b2 U) (hpc : ∀ b, (U b).pc = 0x1004860#64)
    (hok : p.ok = true) :
    Reach k s U (Q791.OpenQ HInv EInv env p s) := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hlo2 := H.lo
  have h48 := H.h48
  have hsp := H.sp
  have hlow' := H.low
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  -- mov w0, #1
  refine stepA 0x1004860#64 14432 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := 0x1004864#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide) (by decide))
    (fun b => by rw [exec_movz32 _ _ _ rfl, hpc b]; try rfl) ?_
  -- b 0x1004840
  refine stepA 0x1004864#64 14436 (.b 0xffffffffffffffdc#64)
    (fun _ t => { t with pc := t.pc + 0xffffffffffffffdc#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  have eB : (0x1004864#64 : BitVec 64) + 0xffffffffffffffdc#64 = 0x1004840#64 := by decide
  refine reach_norm (fun b => { U b with
    regs := (U b).regs.write 0#5 ((0x0001#16).zeroExtend 64), pstate := (U b).pstate,
    pc := 0x1004840#64 }) (fun b => by dsimp only; rw [eB]) ?_
  have hGE : OGen p s b2 (fun b => { U b with
      regs := (U b).regs.write 0#5 ((0x0001#16).zeroExtend 64), pstate := (U b).pstate,
      pc := 0x1004840#64 }) :=
    hG.regUpd _ _ _ (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
      (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
      (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  refine epi1 s _ p.stackLo b2 p.tagLen _ hGE.good (fun _ => rfl) hGE.sp hGE.x29 hGE.slot
    (fun b a ha => (hGE.mem b).isRw (H.stk b a ha).1) hsp (fun b => H.ra b) H.al hlo2 (by omega)
    (fun S' hFin => ?_)
  have hx0 : ∀ b, (S' b).regs.read 0#5 = 1#64 := fun b => by
    rw [hFin.x0 b]; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  -- the postcondition
  have hilS : ∀ b, ImageLoaded (S' b) := fun b => by
    unfold ImageLoaded; rw [hFin.mem b]; exact hGE.il b
  have hq : ∀ b, Quiet (GW p (glueOpenShape p) (s b)) (s b) (S' b) := fun b =>
    ⟨fun a ha => by
      rw [hFin.mem b]; exact ⟨(hGE.mem b).perm a, (hGE.mem b).vm a, (hGE.mem b).rd a ha⟩,
     fun a _ => by rw [hFin.mem b]; exact ⟨(hGE.mem b).perm a, (hGE.mem b).vm a⟩,
     (hFin.os b).trans (hGE.os b), (hFin.tp b).trans (hGE.tp b)⟩
  have hret : ∀ b, AbiReturn (s b) (S' b) := fun b =>
    ⟨(hFin.st b).trans (hGE.good b).2.1, hFin.pc b, hFin.sp b,
     fun i h1 h2 => hFin.hi b i h1 (by omega),
     fun i h1 h2 => by rw [hFin.vregs b]; exact hGE.v8 b i h1 h2⟩
  have hAP := fun b => apiPost_quiet hH hErr (hA b) (hq b) (hret b)
  refine ⟨hilS, ([], p.Q), ?_, fun b => ⟨(hAP b).2,
    by rw [hFin.dit b, (hGE.good b).2.2, hdit b], (hAP b).1,
    objKept_quiet hH (hA b) (hGP b).1 (hq b), ?_⟩⟩
  rotate_left
  · unfold retInt boolInt
    rw [hok, show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, hx0 b]
    rfl
  -- low equivalence at the return
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
    fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hFin.sp, hFin.sp]; exact lsp,
    by rw [hFin.pc, hFin.pc]; exact lreg 30 h30,
    by rw [hFin.tp, hFin.tp, hGE.tp, hGE.tp]; exact ltp,
    by rw [hFin.fpsr, hFin.fpsr]; exact hGE.fpsr,
    by rw [hFin.dit, hFin.dit, (hGE.good false).2.2, (hGE.good true).2.2],
    by rw [hFin.excl, hFin.excl]; exact hGE.excl,
    by rw [hFin.st, hFin.st, (hGE.good false).2.1, (hGE.good true).2.1],
    by rw [hFin.os, hFin.os, hGE.os, hGE.os]; exact los⟩
  · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
    have hlt := i.isLt
    by_cases h0 : i = 0#5
    · subst h0
      rw [hx0, hx0]
    rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31)
      with h | h | h
    · exact absurd (Or.inr ⟨h, h0⟩) hi
    · rw [hFin.hi false i h.1 h.2, hFin.hi true i h.1 h.2]; exact lreg i hs
    · have : i = 31#5 := by bv_omega
      subst this
      rw [hFin.x31, hFin.x31]
      exact hGE.x31 hs
  · have hs : ¬ p.sec.vlo i := fun h => hi (Or.inl h)
    have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
    rw [hFin.vregs, hFin.vregs, hGE.v8 false i h8.1 h8.2, hGE.v8 true i h8.1 h8.2]
    exact lvlo i hs
  · rw [hFin.mem, hFin.mem, (hGE.mem false).perm, (hGE.mem true).perm]; exact lperm a
  · rw [hFin.mem, hFin.mem, (hGE.mem false).vm, (hGE.mem true).vm]; exact lvm a
  · have hs : ¬ p.sec.mem a := fun h => ha (Or.inl h)
    have nGW : ∀ b, ¬ GW p (glueOpenShape p) (s b) a := by
      intro b
      rintro (h | ⟨x, hx, hin⟩)
      · refine ha (Or.inr (Or.inr (Or.inl ?_)))
        have h' : stackBelow p.stackLo (s b).sp a := h
        rwa [hsp b, ← hsp false] at h'
      · rcases List.mem_append.mp hx with hx | hx
        · exact ha (Or.inr (Or.inl ⟨x, hx, hin⟩))
        · simp [glueOpenShape] at hx
    rw [hFin.mem, hFin.mem, (hGE.mem false).rd a (nGW false), (hGE.mem true).rd a (nGW true)]
    exact lmem a hs

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenErrPost
/-!
# q791 open error paths: from `ERR_put_error`'s return (0x100483c) to the wrapper's return

A copy of `Q789.SealErr.epilogue` at the open method's addresses.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epilogue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x100483c#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, Slots (s b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, RA ((s b).regs.read 30#5))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hQ : ∀ S', Fin s T S' → Q S') :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov w0, wzr
  refine stepA 0x100483c#64 14396 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov sp, x29
  refine stepA 0x1004840#64 14400 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl]
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte, hx29 b]
  refine stepLdp 0x1004844#64 14404 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1004848#64 14408 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x100484c#64 14412 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1004850#64 14416 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1004854#64 14420 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1004858#64 14424 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b58#64)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x100485c#64 14428 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  -- ldp x29, x30, [sp, #32]
  refine stepLdp 0x1003b58#64 11096 29#5 30#5 (.Offset .sp 0x20#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (hne _ (by decide) (by decide))
    (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 (0 + 96) + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  -- add sp, sp, #0x30
  refine stepA 0x1003b5c#64 11100 (.addSubImm .W64 .ADD .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 144, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 144 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl, nfk]
  -- ret
  refine stepA 0x1003b60#64 11104 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  have hpc' : ∀ b, (s b).regs.read 30#5 = (s b).regs.read 30#5 := fun _ => rfl
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat = 0 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 0#5 (by decide), n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Bad
/-!
# q791 `open_asm1_chacha`: the tags differ, `ERR_put_error` and return 0 (0x1004820 → return)

`nop; adr x3; mov w0, #30; mov w1, wzr; mov w2, #101; mov w4, #328; bl ERR_put_error`, then the
error epilogue (`OpenErr.epilogue`, `w0 = 0`). The put is called with the secrets `secB`: the
caller's, `x5`–`x29`, the low halves of `v0`–`v7`, `v16`–`v31`, the high halves, the flags, and
the bytes the method may have written (stack below its entry `sp`, the outputs).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

theorem returnSites_put_mem' : (0x100483c#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem finF {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64) (H : OHyp p s b2)
    (hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b)) (hGP : ∀ b, GluePre p (s b))
    (hrun : ∀ b, (s b).status = .Running)
    (hdit : ∀ b, (s b).dit = true) (h30 : ¬ p.sec.regs 30)
    (hreg7 : ∀ i : BitVec 5, i.toNat < 7 → ¬ p.sec.regs i)
    (hstkO : ∀ (b : Bool) a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a → env.others a)
    (U0 : Bool → State) (hG : OGen p s b2 U0) (hpc : ∀ b, (U0 b).pc = 0x1004820#64)
    (hok : p.ok = false) :
    Reach k s U0 (Q791.OpenQ HInv EInv env p s) := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hlo2 := H.lo
  have h48' := H.h48
  have h48 : b2.toNat + 144 < 2 ^ 64 := by omega
  have hsp := H.sp
  have hal := H.al
  have hra := H.ra
  have hE := H.env
  have hlow' := H.low
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  -- nop
  refine stepA 0x1004820#64 14368 (.nop)
    (fun _ t => { t with pc := 0x1004824#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide) (by decide)) (fun b => by rw [exec_nop, hpc b]; try rfl) ?_
  refine stepA 0x1004824#64 14372 (.adr false (.gpr 3#5) 0xffffffffffffbaa2#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffbaa2#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
  refine stepA 0x1004828#64 14376 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x100482c#64 14380 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA 0x1004830#64 14384 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x65#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x65#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004834#64 14388 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x148#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x148#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004838#64 14392 (.bl 0x700#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x700#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { U0 b with
    regs := (((((((U0 b).regs.write 3#5 (0x1004824#64 + 0xffffffffffffbaa2#64)).write 0#5
      ((0x001e#16).zeroExtend 64)).write 1#5 0#64).write 2#5 ((0x65#16).zeroExtend 64)).write 4#5
      ((0x148#16).zeroExtend 64)).write 30#5 (0x1004838#64 + 4#64)),
    pstate := (U0 b).pstate,
    pc := 0x1004838#64 + 0x700#64 }) (fun b => rfl) ?_
  have hGU := hG.regUpd (fun b => (((((((U0 b).regs.write 3#5 (0x1004824#64 + 0xffffffffffffbaa2#64)).write 0#5
      ((0x001e#16).zeroExtend 64)).write 1#5 0#64).write 2#5 ((0x65#16).zeroExtend 64)).write 4#5
      ((0x148#16).zeroExtend 64)).write 30#5 (0x1004838#64 + 4#64)))
    (fun b => (U0 b).pstate) (fun _ => 0x1004838#64 + 0x700#64)
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  generalize hUdef : (fun b => { U0 b with
    regs := (((((((U0 b).regs.write 3#5 (0x1004824#64 + 0xffffffffffffbaa2#64)).write 0#5
      ((0x001e#16).zeroExtend 64)).write 1#5 0#64).write 2#5 ((0x65#16).zeroExtend 64)).write 4#5
      ((0x148#16).zeroExtend 64)).write 30#5 (0x1004838#64 + 4#64)),
    pstate := (U0 b).pstate,
    pc := 0x1004838#64 + 0x700#64 } : Bool → State) = U at hGU ⊢
  have hUpc : ∀ b, (U b).pc = errPutAddr := fun b => by rw [← hUdef]; rfl
  have hUr : ∀ b (i : BitVec 5), (U b).regs.read i = ((((((((U0 b).regs.write 3#5
      (0x1004824#64 + 0xffffffffffffbaa2#64)).write 0#5
      ((0x001e#16).zeroExtend 64)).write 1#5 0#64).write 2#5 ((0x65#16).zeroExtend 64)).write 4#5
      ((0x148#16).zeroExtend 64)).write 30#5 (0x1004838#64 + 4#64))).read i := fun b i => by
    rw [← hUdef]
  have hx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx1 : ∀ b, (U b).regs.read 1#5 = 0#64 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 101 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 328 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx30 : ∀ b, (U b).regs.read 30#5 = 0x100483c#64 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  -- the call to `ERR_put_error`
  have f3 := H.f3
  have hspU' : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [hGU.sp b, hsp b, toNat_add_of _ _ h48]; omega
  have hq1 : ∀ b, Quiet (GW p (glueOpenShape p) (s b)) (s b) (U b) := fun b =>
    ⟨fun a ha => ⟨(hGU.mem b).perm a, (hGU.mem b).vm a, (hGU.mem b).rd a ha⟩,
     fun a _ => ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩, hGU.os b, hGU.tp b⟩
  have hsec' : ∀ b a, (secB p (b2 + BitVec.ofNat 64 144)).mem a →
      p.sec.mem a ∨ GW p (glueOpenShape p) (s b) a := by
    rintro b a (h | h | ⟨x, hx, hin⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hsp b]; exact h))
    · exact Or.inr (Or.inr ⟨x, List.mem_append_left _ hx, hin⟩)
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secB p (b2 + BitVec.ofNat 64 144)).regs i := by
    rintro i hi (h | h)
    · exact hreg7 i (by omega) h
    · omega
  have h30' : ¬ (secB p (b2 + BitVec.ofNat 64 144)).regs 30 := by
    rintro (h | h)
    · exact h30 h
    · exact absurd h.2 (by decide)
  have hgwS : ∀ b a, GW p (glueOpenShape p) (s b) a ↔ GW p (glueOpenShape p) (s false) a := by
    intro b a
    unfold GW
    rw [hsp b, hsp false]
  refine reach_call (hErr.put env)
    (putArgs p (secB p (b2 + BitVec.ofNat 64 144)) 30 (101 % 2 ^ 32))
    hUpc (fun b => (hGU.good b).2.1) hGU.il ?_ (fun b => ?_) ?_ ?_
    (fun b w s' h => h.1.1.1) (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hUpc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hx30 b] at h
      exact absurd h (by decide)
    · rw [(hGU.good b).2.1] at h; cases h
    · rw [(hGU.good b).2.1] at h; cases h
  · refine ⟨hGU.envOk H b, (hGU.good b).2.2, ?_, ?_, errCallPre_of hH hErr (hA b) rfl (hq1 b)
      (hspU' b) ?_ (hsec' b) h30' 30 _, ?_, ?_, (show (30 : Nat) < 2 ^ 32 by decide),
      Nat.mod_lt _ (by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
    · rw [hGU.sp b]; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hx30 b]; exact returnSites_put_mem'
    · rw [hGU.sp b]; unfold errStackNeed; omega
    · rw [show (U b).regs.read 0 = (U b).regs.read 0#5 from rfl, hx0 b]; rfl
    · rw [show (U b).regs.read 2 = (U b).regs.read 2#5 from rfl, hx2 b]
      apply BitVec.eq_of_toNat_eq
      simp only [putArgs, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hGU.sp, hGU.sp], by rw [hUpc, hUpc],
      by rw [hGU.tp, hGU.tp]; exact ltp, hGU.fpsr,
      by rw [(hGU.good false).2.2, (hGU.good true).2.2], hGU.excl,
      by rw [(hGU.good false).2.1, (hGU.good true).2.1], by rw [hGU.os, hGU.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      rcases (by omega : i.toNat ≤ 4 ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 29) ∨ i.toNat = 30 ∨
          i.toNat = 31) with h | h | h | h
      · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [hx0, hx0]
        · rw [hx1, hx1]
        · rw [hx2, hx2]
        · rw [hx3, hx3]
        · rw [hx4, hx4]
      · exact absurd (Or.inr h) hi
      · have : i = 30#5 := by bv_omega
        subst this; rw [hx30, hx30]
      · have : i = 31#5 := by bv_omega
        subst this; exact hGU.x31 hs
    · have hs : ¬ p.sec.vlo i := fun h => hi (Or.inl h)
      have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
      rw [hGU.v8 false i h8.1 h8.2, hGU.v8 true i h8.1 h8.2]
      exact lvlo i hs
    · rw [(hGU.mem false).perm, (hGU.mem true).perm]; exact lperm a
    · rw [(hGU.mem false).vm, (hGU.mem true).vm]; exact lvm a
    · have nGW : ∀ b, ¬ GW p (glueOpenShape p) (s b) a := by
        intro b
        rintro (h | ⟨x, hx, hin⟩)
        · exact ha (Or.inr (Or.inl (by rw [← hsp b]; exact h)))
        · rcases List.mem_append.mp hx with hx | hx
          · exact ha (Or.inr (Or.inr ⟨x, hx, hin⟩))
          · simp [glueOpenShape] at hx
      rw [(hGU.mem false).rd a (nGW false), (hGU.mem true).rd a (nGW true)]
      exact lmem a (fun h => ha (Or.inl h))
  · intro b
    rw [hGU.sp b, hsp b, toNat_add_of _ _ h48]; omega
  -- after the put: the two epilogues
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have hOL := (hA false).2.2.1
  have hlive := (hH.live _ _ _ _ _ _ _ (hA false).1).2
  have notfp : ∀ b a, InRange b2 144 a → ¬ HeapCallFp env p.L p.stackLo (U b)
      (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha
    have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a := by
      unfold InRange at ha; unfold stackBelow; rw [toNat_add_of _ _ h48]; omega
    have hni := (H.stk b a hst).2
    have hoth := hstkO b a hst
    rintro (⟨-, h, -⟩ | h | h | h | h | ⟨e, he, hin⟩)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; unfold InRange at ha; rw [hGU.sp b] at h; omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
  refine OpenErr.epilogue s T p.stackLo b2 p.tagLen _
    (fun b => ⟨code_of_loaded (hilT b), (habi b).1, by rw [(hpT b).2.1, (hGU.good b).2.2]⟩)
    (fun b => by rw [(habi b).2.1]; exact hx30 b) (fun b => by rw [(habi b).2.2.1]; exact hGU.sp b)
    (fun b => by rw [(habi b).2.2.2.1 29#5 (by decide) (by decide)]; exact hGU.x29 b)
    (fun b => OpenErr.slots_congr (hGU.slot b) h48
      (fun a ha => ((hpost b).1.2.1 a (notfp b a ha)).2.2))
    (fun b a ha => isRw_congr ((hpost b).1.2.2.1 a (Or.inl (hstkO b a ha)))
      ((hGU.mem b).isRw (H.stk b a ha).1)) hsp (fun b => hra b) hal hlo2 h48 (fun S' hFin => ?_)
  have hilS : ∀ b, ImageLoaded (S' b) := fun b => by
    unfold ImageLoaded; rw [hFin.mem b]; exact hilT b
  have hq2 : ∀ b, Quiet (GW p (glueOpenShape p) (s b)) (T b) (S' b) := fun b =>
    ⟨fun a _ => by rw [hFin.mem b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hFin.mem b]; exact ⟨rfl, rfl⟩,
      hFin.os b, hFin.tp b⟩
  have hret : ∀ b, AbiReturn (s b) (S' b) := fun b =>
    ⟨(hFin.st b).trans (habi b).1, hFin.pc b, by rw [hFin.sp b],
      fun i h1 h2 => hFin.hi b i h1 (by omega),
      fun i h1 h2 => by rw [hFin.vregs b, (habi b).2.2.2.2 i h1 h2]; exact hGU.v8 b i h1 h2⟩
  have hAP := fun b => apiPost_put hH hErr (hA b) (hq1 b) (hspU' b) (hpost b) (hpT b).1 (hq2 b)
    (hret b)
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  refine ⟨hilS, (N, errPush p.Q (errPack 30 (101 % 2 ^ 32))), ?_, fun b => ⟨(hAP b).2.2,
    by rw [hFin.dit b, (hpT b).2.1, (hGU.good b).2.2, hdit b], (hAP b).1, (hAP b).2.1 (hGP b).1,
    ?_⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hFin.sp, hFin.sp]; exact lsp,
      by rw [hFin.pc, hFin.pc]; exact lreg 30 h30, by rw [hFin.tp, hFin.tp]; exact ttp,
      by rw [hFin.fpsr, hFin.fpsr]; exact tfpsr, by rw [hFin.dit, hFin.dit]; exact tdit,
      by rw [hFin.excl, hFin.excl]; exact texcl, by rw [hFin.st, hFin.st]; exact tst,
      by rw [hFin.os, hFin.os]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0; rw [hFin.x0, hFin.x0]
      rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31)
        with h | h | h
      · exact absurd (Or.inr ⟨h, h0⟩) hi
      · rw [hFin.hi false i h.1 h.2, hFin.hi true i h.1 h.2]; exact lreg i hs
      · have : i = 31#5 := by bv_omega
        subst this
        rw [hFin.x31, hFin.x31]
        exact treg _ (by
          rintro ((h | h) | h)
          · exact hs h
          · exact absurd h.2 (by decide)
          · exact absurd h.1 (by decide))
    · rw [hFin.vregs, hFin.vregs]
      refine tvlo i ?_
      rintro ((h | h) | h)
      · exact hi (Or.inl h)
      · exact hi (Or.inr h)
      · exact hi (Or.inr h)
    · rw [hFin.mem, hFin.mem]; exact tperm a
    · rw [hFin.mem, hFin.mem]; exact tvm a
    · rw [hFin.mem, hFin.mem]
      refine tmem a ?_
      rintro (((h | h | ⟨x, hx, hin⟩) | h))
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inl (by rw [hsp false]; exact h))))
      · exact ha (Or.inr (Or.inl ⟨x, hx, hin⟩))
      · refine ha (Or.inr (Or.inr (Or.inl ?_)))
        have h' : stackBelow p.stackLo (U false).sp a := h
        unfold stackBelow at h' ⊢
        have := hspU' false
        omega
  · rw [hok]
    unfold retInt boolInt
    rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, hFin.x0 b]
    rfl

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Tail
/-!
# q791 `open_asm1_chacha`: the two key-load paths to the end

`MCtx` bundles what the segments use of the method's precondition. `tailAll`: from the kernel's
return, the tag comparison and either return. `caseA` (no iovec) and `caseB` (one iovec): from the
key load to the end.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {b2 : BitVec 64}

theorem MCtx.nsb (C : MCtx HInv EInv env p s b2) {x : Buf} (hx : x ∈ (glueOpenShape p).all)
    (a : BitVec 64) (ha : InBuf x a) : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a := by
  rw [← C.H.sp false]; exact obuf_ns (C.hA false) hx ha

theorem MCtx.tagI (C : MCtx HInv EInv env p s b2) {a : BitVec 64}
    (ha : InBuf (p.tag.1, p.tagLen) a) : InBuf p.tag a := by
  unfold InBuf at *; rw [C.htag]; exact ha

theorem MCtx.htb (C : MCtx HInv EInv env p s b2) : p.tag.1.toNat + p.tagLen ≤ 2 ^ 48 := by
  have := obuf_bound (C.hA false) (oall_of_ins (otag_in (p := p))); rw [C.htag] at this; exact this

/-- The AD chunk's facts. -/
theorem MCtx.adOk (C : MCtx HInv EInv env p s b2) :
    (adO p).1.toNat + (adO p).2 ≤ 2 ^ 48 ∧
    (∀ a, InBuf (adO p) a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a) ∧
    (∀ b a, InBuf (adO p) a → IsReadable (s b).mem a) := by
  rcases h : p.adv with _ | ⟨x, l⟩
  · rw [adO_nil h]
    exact ⟨by decide, fun a ha => absurd ha.2 (by simp), fun b a ha => absurd ha.2 (by simp)⟩
  · have hl : l = [] := by
      rcases l with _ | ⟨_, _⟩
      · rfl
      · have := C.hadv; rw [h] at this; simp at this
    subst hl
    rw [adO_one h]
    exact ⟨obuf_bound (C.hA false) (oall_of_ins (oad_in h)), C.nsb (oall_of_ins (oad_in h)),
      fun b a ha => obuf_rd (C.hA b) (oad_in h) ha⟩

end

set_option maxHeartbeats 4000000 in
/-- From the kernel's return to the end. -/
theorem tailAll {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64)
    (C : MCtx HInv EInv env p s b2) (T : Bool → State)
    (hT : AtK p s b2 (iovO p).2.1 (iovO p).2.2 (adO p).1 (adO p).2 T) :
    Reach k s T (Q791.OpenQ HInv EInv env p s) := by
  have H := C.H
  have hGl := C.hGP
  refine cmpSeg hk p s b2 _ T H _ _ _ _ hT C.htl16 C.htb
    (fun a ha => C.nsb (oall_of_ins otag_in) a (C.tagI ha))
    (fun b a ha => obuf_rd (C.hA b) otag_in (C.tagI ha))
    (fun b => by
      rw [← C.hok b]
      exact (verdict C.hae (by simpa [ctxTagLenOff] using (hGl b).2.1) C.hnonce C.htag C.hsmall
        C.hiov C.hadv).symm)
    (fun U hGU hpcU => ?_)
  cases hb : p.ok
  · exact finF hH hErr env p s b2 H C.hA C.hGP C.hrun C.hdit C.h30 C.hreg7 C.hstkO U hGU
      (fun b => by rw [hpcU b, hb]; rfl) hb
  · exact finS hH hErr env p s b2 H C.hA C.hGP C.hdit C.h30 U hGU
      (fun b => by rw [hpcU b, hb]; rfl) hb

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Path
/-!
# q791 `open_asm1_chacha`: from the key load to the end, no iovec (`caseA`) or one (`caseB`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {b2 : BitVec 64}

theorem MCtx.nonceI (C : MCtx HInv EInv env p s b2) {a : BitVec 64}
    (ha : InBuf (p.nonce.1, 12) a) : InBuf p.nonce a := by
  unfold InBuf at *; rw [C.hnonce]; exact ha

theorem MCtx.hnb (C : MCtx HInv EInv env p s b2) : p.nonce.1.toNat + 12 ≤ 2 ^ 48 := by
  have := obuf_bound (C.hA false) (oall_of_ins (ononce_in (p := p))); rw [C.hnonce] at this
  exact this

theorem MCtx.keyNs {prog : Program} (hH : HeapOk prog HInv) (C : MCtx HInv EInv env p s b2) (j : Nat)
    (hj : j < 32) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) (p.q + 8#64 + BitVec.ofNat 64 j) := by
  rw [← C.H.sp false]; exact (octx_key hH (C.hA false) (C.hGP false) hj).2

theorem MCtx.adR (C : MCtx HInv EInv env p s b2) (b : Bool) (i : Nat) (hi : i < 16 * p.adv.length) :
    IsReadable (s b).mem (p.advAt + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueOpenShape p) (s b) (p.advAt + BitVec.ofNat 64 i) :=
  oarr_ok (C.hA b) oad_arr hi

theorem MCtx.tagNs (C : MCtx HInv EInv env p s b2) (a : BitVec 64) (ha : InBuf (p.tag.1, p.tagLen) a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a :=
  C.nsb (oall_of_ins otag_in) a (C.tagI ha)

end

set_option maxHeartbeats 4000000 in
theorem caseA {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64)
    (C : MCtx HInv EInv env p s b2) (hv : p.iov = []) (W : Bool → State)
    (hGW : OGen p s b2 W)
    (hwW : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (W b).mem)
    (hpcW : ∀ b, (W b).pc = 0x100436c#64)
    (ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
    (hx0 : ∀ b, (W b).regs.read 0#5 = p.q + 8#64) (hx3 : ∀ b, (W b).regs.read 3#5 = p.nonce.1)
    (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
    (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length) :
    Reach k s W (Q791.OpenQ HInv EInv env p s) := by
  have H := C.H
  have ad := C.adOk
  refine keySegA hk p s b2 _ W H hGW hwW hpcW ho120 hx0 hx3 hx19 hx20
    (fun b i hi => (hGW.mem b).isRw (octx_key hH (C.hA b) (C.hGP b) hi).1) (C.keyNs hH)
    (fun b a ha => isReadable_congr ⟨(hGW.mem b).perm a, (hGW.mem b).vm a⟩
      (obuf_rd (C.hA b) ononce_in (C.nonceI ha)))
    (fun a ha => C.nsb (oall_of_ins ononce_in) a (C.nonceI ha)) C.hnb (fun T hT => ?_)
  refine argsA hk p s b2 _ T H hT C.hadv C.adR (fun b a ha => ad_vals (C.hGP b) ha) ?_
    (fun T' hT' => tailAll hk hH hErr env p s b2 C T' (by rw [iovO_nil hv]; exact hT'))
  refine ⟨?_, ?_, ?_, fun b a ha => absurd ha.2 (by simp), fun b a ha => absurd ha.2 (by simp),
    Or.inl rfl, by decide, by have := ad.1; omega, C.htb,
    fun a ha => ⟨C.tagNs a ha, fun h => absurd h.2 (by simp)⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · decide
    · exact ad.1
    · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) a ha
    · exact absurd ha.2 (by simp)
    · exact ad.2.1 a ha
    · exact absurd ha.2 (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b x (rfl | rfl) a ha
    · exact absurd ha.2 (by simp)
    · exact ad.2.2 b a ha

set_option maxHeartbeats 4000000 in
theorem caseB {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State) (b2 : BitVec 64)
    (C : MCtx HInv EInv env p s b2) (v : Iovec) (hv : p.iov = [v]) (W : Bool → State)
    (hGW : OGen p s b2 W)
    (hwW : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 144)) (s b).mem (W b).mem)
    (hpcW : ∀ b, (W b).pc = 0x10043b8#64)
    (ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
    (hx0 : ∀ b, (W b).regs.read 0#5 = p.q + 8#64) (hx3 : ∀ b, (W b).regs.read 3#5 = p.nonce.1)
    (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
    (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
    (hx1 : ∀ b, (W b).regs.read 1#5 = p.iovAt) :
    Reach k s W (Q791.OpenQ HInv EInv env p s) := by
  have H := C.H
  have ad := C.adOk
  have hin := oiov_in (p := p) hv
  have hout := oiov_out (p := p) hv
  refine keySegB hk p s b2 _ W H hGW hwW hpcW ho120 hx0 hx3 hx19 hx20
    (fun b i hi => (hGW.mem b).isRw (octx_key hH (C.hA b) (C.hGP b) hi).1) (C.keyNs hH)
    (fun b a ha => isReadable_congr ⟨(hGW.mem b).perm a, (hGW.mem b).vm a⟩
      (obuf_rd (C.hA b) ononce_in (C.nonceI ha)))
    (fun a ha => C.nsb (oall_of_ins ononce_in) a (C.nonceI ha)) C.hnb hx1 (fun T hT hx21 => ?_)
  refine argsB hk p s b2 _ T H v hT hx21
    (fun b i hi => oarr_ok (C.hA b) oiov_arr (by rw [hv]; simpa using hi))
    (fun b => iov_vals (C.hGP b) hv) C.hadv C.adR (fun b a ha => ad_vals (C.hGP b) ha) ?_
    (fun T' hT' => tailAll hk hH hErr env p s b2 C T' (by rw [iovO_one hv]; exact hT'))
  refine ⟨?_, ?_, ?_, fun b a ha => obuf_rw (C.hA b) hout ha, fun b a ha => ogw_out hout ha,
    oiov_sd (C.hA false) hv, oiov_small hv C.hsmall, by have := ad.1; omega, C.htb,
    fun a ha => ⟨C.tagNs a ha, fun h => otag_disj (C.hA false) hv a h (C.tagI ha)⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · exact obuf_bound (C.hA false) (oall_of_ins hin)
    · exact ad.1
    · exact obuf_bound (C.hA false) (oall_of_outs hout)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) a ha
    · exact C.nsb (oall_of_ins hin) a ha
    · exact ad.2.1 a ha
    · exact C.nsb (oall_of_outs hout) a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b x (rfl | rfl) a ha
    · exact obuf_rd (C.hA b) hin ha
    · exact ad.2.2 b a ha

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1
/-!
# q791 `open_asm1_chacha`: the assembly-kernel path of the ChaCha20 open method

The two runs execute the wrapper's and the static's prologues (`prologueO`), pass the checks and
dispatch to the assembly kernel (`branchO`), copy the key and the nonce (`keySegA`/`keySegB`),
load the kernel's arguments (`argsA`/`argsB`, `adSegO`), call `chacha20_poly1305_open`
(`kcallO`), compare the computed and given tags with `CRYPTO_memcmp` (`cmpSeg`), and either return
1 (`finS`) or call `ERR_put_error` and return 0 (`finF`). The comparison's result is secret, but
in each run it is zero exactly when the verdict `glueOpenOk` holds (`verdict`), which the
precondition equates with the public `p.ok`; so both runs take the same branch, and the return
value is `boolInt p.ok`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

set_option maxHeartbeats 4000000 in
theorem open_asm1_chacha_q806s_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueOpenAddr .chacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, OpenPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hnonce : p.nonce.2 = 12) (htag : p.tag.2 = p.tagLen)
    (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1) :
    Q789.Reach k s s (OpenQ HInv EInv env p s) := by
  have hE : ∀ b, EnvOk (s b) := fun b => (hpre b).1
  have hdit : ∀ b, (s b).dit = true := fun b => (hpre b).2.1
  have hra : ∀ b, RA ((s b).regs.read 30) := fun b => OpenErr.ra_of_mem (hpre b).2.2.2.1
  have hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b) := fun b => (hpre b).2.2.2.2.1
  have hae : p.ae = .chacha := (hpre false).2.2.2.2.2.1
  have hGP : ∀ b, GluePre p (s b) := fun b => (hpre b).2.2.2.2.2.2.1
  have hF := fun b => OpenErr.api_facts hH (hA b) (hGP b)
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 144#64 := ⟨_, rfl⟩
  have hspf := (hF false).2.2.2.2.2.1
  have hsp48 := (hF false).2.2.2.2.2.2.1
  have hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144 := by
    intro b
    have e : (s false).sp = b2 + BitVec.ofNat 64 144 := by subst hb2; bv_omega
    cases b
    · exact e
    · exact lsp.symm.trans e
  have hb2n : b2.toNat + 144 = (s false).sp.toNat := by
    rw [hsp false, toNat_add_of _ _ (by subst hb2; bv_omega)]
  have hal : b2.toNat % 16 = 0 := by
    have := (hpre false).2.2.1; omega
  have hlo2 : p.stackLo.toNat + 24432 ≤ b2.toNat := by omega
  have h48 : b2.toNat + 144 < 2 ^ 64 := by omega
  have hg : Good s := fun b => ⟨code_of_loaded (hil b), hrun b, hdit b⟩
  have hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a →
      IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
    intro b a ha; rw [← hsp b] at ha; exact (hF b).2.2.2.2.2.2.2.1 a ha
  have hqo := (hF false).2.2.2.2.2.2.2.2.2.2.1
  have H : OHyp p s b2 := ⟨hsp, hra, hal, hlo2, by omega, hE,
    fun b a ha => ⟨(hstk b a ha).1, (hstk b a ha).2.1⟩,
    fun b a ha => (gw_facts hH (hA b) ha).2.2, hlow⟩
  have C : MCtx HInv EInv env p s b2 := ⟨H, hA, hGP, hrun, hdit,
    (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.2, (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun b a ha => (hstk b a ha).2.2, fun b => (hpre b).2.2.2.2.2.2.2, hae, hnonce, htag, hsmall,
    hiov, hadv, (hF false).2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  -- the prologues
  refine prologueO s p.stackLo b2 p.q p.tagLen _ hg hil (fun b => hpc b) hsp hra hal hlo2 h48
    (fun b a ha => (hstk b a ha).1) (fun a ha => (hstk false a ha).2.1)
    (fun b i hi => by
      have := (hF b).2.2.2.2.2.2.2.2.1 i hi
      rwa [hsp b, nfk] at this)
    (fun b => (hF b).1) (fun b => (hF b).2.2.2.2.2.2.2.2.2.1)
    (fun ha => hqo (hstk false _ ha).2.2) (fun b => (hF b).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun V hm => ?_)
  -- the checks and the dispatch
  have hmemV := OpenErr.iov_facts_V hA hGP hsp hm.m0
  refine branchO p s b2 _ V H hm (fun b => (OpenErr.iov_args (hA b)).1)
    (fun b => by rw [(OpenErr.iov_args (hA b)).2, List.length_map])
    (fun b => by rw [(hF b).2.1, hnonce]) (fun b => (oargs_regs (hA b)).2)
    (fun b => by rw [(hF b).2.2.1, htag])
    (fun b => by
      have := (ostack_args (hA b)).1
      rw [hsp b, nfk] at this
      exact this)
    (fun b => by
      have := (ostack_args (hA b)).2
      rw [hsp b, nfk] at this
      exact this)
    (by have := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.1; omega) hiov hadv hmemV hsmall
    (fun W hK => ?_)
  -- the key load
  obtain ⟨hGW, hwW⟩ := gen_keyO H hm hK
  have ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1 := fun b => by
    rw [hK.mem b]; exact read64_write64_same _ _ _
  have hx0 : ∀ b, (W b).regs.read 0#5 = p.q + 8#64 := fun b => by
    rw [hK.regs b 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact hm.x0 b
  have hx3 : ∀ b, (W b).regs.read 3#5 = p.nonce.1 := fun b => by
    rw [hK.regs b 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hm.x3 b]
    exact (oargs_regs (hA b)).1
  rcases hv : p.iov with _ | ⟨v, l⟩
  · have hpcW : ∀ b, (W b).pc = 0x100436c#64 := fun b => by
      rw [hK.pc b, pcKey, hv]; rfl
    exact caseA hk hH hErr env p s b2 C hv W hGW hwW hpcW ho120 hx0 hx3 hK.x19 hK.x20
  · have hl : l = [] := by
      rcases l with _ | ⟨_, _⟩
      · rfl
      · rw [hv] at hiov; simp at hiov
    subst hl
    have hpcW : ∀ b, (W b).pc = 0x10043b8#64 := fun b => by
      rw [hK.pc b, pcKey, hv]; rfl
    have hx1 : ∀ b, (W b).regs.read 1#5 = p.iovAt := fun b => by
      rw [hK.regs b 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hm.m0.x1 b]
      exact (OpenErr.iov_args (hA b)).1
    exact caseB hk hH hErr env p s b2 C v hv W hGW hwW hpcW ho120 hx0 hx3 hK.x19 hK.x20 hx1

end Q791.OpenAsm1
end

theorem solution : type_of% @Q791.OpenAsm1.open_asm1_chacha_q806s_oai := @Q791.OpenAsm1.open_asm1_chacha_q806s_oai
