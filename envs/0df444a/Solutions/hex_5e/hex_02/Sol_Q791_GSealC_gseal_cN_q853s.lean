-- Prove2me | solution 1 for Q791.GSealC.gseal_cN_q853s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:55:59.014647+00:00
-- url     : https://prove2.me/submissions/99d3cc22-61e3-407f-a45f-44d4a2f2dc04

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_f6.hex_ed.Def_Q853S000
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_f5.hex_4d.Thm_Arm64Ct_rwN_wrote
import Theorems.hex_3b.hex_69.Thm_Arm64Ct_wrote_refl
import Theorems.hex_65.hex_65.Thm_ChachaPolyCt_Inst_codeAt_wrote_offImage
import Theorems.hex_22.hex_9e.Thm_ChachaPolyCt_Inst_code_of_imageLoaded
import Theorems.hex_9f.hex_16.Thm_ChachaPolyCt_Inst_envOk_of_isRw
import Theorems.hex_c9.hex_7d.Thm_ChachaPolyCt_Inst_envOk_wrote_offImage
import Theorems.hex_9e.hex_7c.Thm_ChachaPolyCt_Inst_errStatic_image
import Theorems.hex_15.hex_c3.Thm_ChachaPolyCt_Inst_frozenStatic_image
import Theorems.hex_9e.hex_97.Thm_ChachaPolyCt_Inst_imageLoaded_wrote_offImage
import Theorems.hex_e7.hex_16.Thm_ChachaPolyCt_Inst_vmlock_image
import Theorems.hex_66.hex_15.Thm_ChachaPolyCt_exists_polyOk
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
import Theorems.hex_f6.hex_76.Thm_Q789_stepLdp_q853s
import Theorems.hex_c8.hex_92.Thm_Q791_GSealC_branchC_q853s
import Theorems.hex_54.hex_2c.Thm_Q791_GSealC_midC_q853s

section
-- module Solutions.Q853S.Q789.Compose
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

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a :=
  ChachaPolyCt.Inst.errStatic_image h

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a :=
  ChachaPolyCt.Inst.frozenStatic_image h

theorem inLive_append {L N : Live} {a : BitVec 64} : InLive (L ++ N) a ↔ InLive L a ∨ InLive N a := by
  unfold InLive; simp [List.mem_append, or_and_right, exists_or]

theorem metaReadable_of_vmMeta {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  split <;> split <;> simp_all

theorem isRw_of_kept {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp ▸ h.1, (metaReadable_of_vmMeta hv) ▸ h.2⟩

/-! ## Quiet segments -/

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

/-- What the write set avoids under `ApiPre`: it lies in caller memory (`others` or a live block),
off the queue's blocks and off the image. -/
theorem gw_facts (hH : HeapOk_v2 prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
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

theorem heapFrame_of_quiet (hH : HeapOk_v2 prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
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

theorem errFrame_of_quiet (hH : HeapOk_v2 prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) {N : Live}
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
theorem envKept_quiet (hH : HeapOk_v2 prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : EnvKept s s' := by
  obtain ⟨hmf, hpk, _, htp⟩ := hq
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => ?_⟩
  exact (hmf a (fun hg => (gw_facts hH hpre hg).2.2 (frozen_image ha))).2.2

/-- Success path: own steps and leaf calls only. -/
theorem apiPost_quiet (hH : HeapOk_v2 prog HInv) (hErr : ErrOk prog HInv EInv)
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
theorem not_gw_ctx (hH : HeapOk_v2 prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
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

theorem objKept_quiet (hH : HeapOk_v2 prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {s s' : State} (hq : Quiet (GW p sh s₀) s s') : ObjKept p.q s s' :=
  fun a ha => (hq.1 a (not_gw_ctx hH hpre hobj ha)).2.2

end
end Q789
end

section
-- module Solutions.Q853S.Q789.Fw.Common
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

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem :=
  ChachaPolyCt.Inst.code_of_imageLoaded h

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) :=
  Arm64Ct.fetch_of_codeAt prog hc a o (by rw [ha, BitVec.ofNat_add]) ho h4 (by decide) (by decide)

end Q789
end

section
-- module Solutions.Q853S.Q789.Fw.Compose
/-!
# q771: composing an inner call, and the missing clause

`CtCall` gives a run of the callee to its own first return `CallStop t`. A caller entered at `s₀`
needs the same states to be no `CallStop s₀`. `CtCall` says nothing about the callee's intermediate
states, so this does not follow from `HeapOk_v2`. `Below prog t` is the clause that is missing: the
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
-- module Solutions.Q853S.Q789.Fw.Mem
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
  (try unfold Off at h); unfold Arm64Ct.Off at h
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
theorem inImage_of_inVmlock {a : BitVec 64} (h : InVmlock a) : InImage a :=
  ChachaPolyCt.Inst.vmlock_image h

/-- `EnvOk` transfers to a state with the same thread pointer, that keeps the image's writable
bytes read-write and the bytes of `vmlock`. -/
theorem envOk_of {s s' : State} (h : EnvOk s) (tp : s'.tpidrEl0 = s.tpidrEl0)
    (rw : ∀ a, InWritableImage a → IsRw s.mem a → IsRw s'.mem a)
    (vm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' :=
  ChachaPolyCt.Inst.envOk_of_isRw h tp rw vm
end

section
-- module Solutions.Q853S.Q789.Fw.Exec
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
-- module Solutions.Q853S.Q789.Fw.Nest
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
-- module Solutions.Q853S.Q789.Fw.Call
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
-- module Solutions.Q853S.Q789.SealErrBase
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
  Arm64Ct.wrote_refl A m

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n :=
  Arm64Ct.rwN_wrote h hx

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
  ChachaPolyCt.Inst.envOk_wrote_offImage w hA tp h

/-- The image stays loaded under writes off the image. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x) : ImageLoaded s' :=
  ChachaPolyCt.Inst.imageLoaded_wrote_offImage h w hA

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Code m' :=
  ChachaPolyCt.Inst.codeAt_wrote_offImage hc w hA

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

/-- `and sp, xn, #mask`. -/
theorem exec_andsp (s : State) (n : BitVec 5) (mask : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .AND .sp (.gpr n) mask) s
      = { s with sp := s.regs.read n &&& mask, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn]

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

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s
    = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

/-! ## Frame slots -/

theorem apart_nat (b : BitVec 64) (o k o' n : Nat) (h : o + k ≤ o' ∨ o' + n ≤ o)
    (ho : o + k < 2 ^ 32) (ho' : o' + n < 2 ^ 32) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') n := by
  intro i hi
  (try unfold Off); unfold Arm64Ct.Off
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
-- module Solutions.Q853S.Q789.SealErrPre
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

end Q789.SealErr
end

section
-- module Solutions.Q853S.Q789.SealErr
/-!
# q789: `seal_err_chacha`, the loop-free error paths of the ChaCha20 seal method

The two runs execute the wrapper and the static's prologue (`prologue`), take the same branch on
the public `max_out_tag_len < tag_len` or `nonce_len ≠ 12` (`branches`), call `ERR_put_error`
(`reach_call` with `ErrOk.put`), and return through both epilogues (`epilogue`). The stop state's
obligations come from `apiPost_put` and the two `LowEq`s.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

/-- What the proof uses of `ApiPre`/`GluePre` for the seal method, in one state. -/
theorem api_facts {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : State} (hH : HeapOk_v2 prog HInv) (hA : ApiPre HInv EInv env p (glueSealShape p) s)
    (hG : GluePre p s) :
    s.regs.read 0#5 = p.q ∧ s.regs.read 4#5 = BitVec.ofNat 64 p.tag.2 ∧
    s.regs.read 7#5 = BitVec.ofNat 64 p.nonce.2 ∧ p.tag.2 ≤ 2 ^ 48 ∧ p.nonce.2 ≤ 2 ^ 48 ∧
    p.stackLo.toNat + 24576 ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
    (∀ a, stackBelow p.stackLo s.sp a → IsRw s.mem a ∧ ¬ InImage a ∧ env.others a) ∧
    (∀ i, i < 16 → IsReadable s.mem (s.sp + BitVec.ofNat 64 i)) ∧
    IsRw s.mem (p.q + 0x238#64) ∧ ¬ env.others (p.q + 0x238#64) ∧
    (s.mem.read8 (p.q + 0x238#64)).toNat = p.tagLen ∧ p.tagLen ≤ 16 ∧
    (∀ i : BitVec 5, i.toNat < 8 → ¬ p.sec.regs i) ∧ ¬ p.sec.regs 30 := by
  obtain ⟨hHI, -, -, -, -, -, -, -, -, hargs, hbnd, -, -, -, -, -, -, -, -, -, -, hstkarg, hsecreg,
    h30, hstkok, hstkoth⟩ := hA
  obtain ⟨hobj, htl, htl16, -⟩ := hG
  have a0 := hargs.1 0 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a4 := hargs.1 4 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a7 := hargs.1 7 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have btag := hbnd p.tag (by simp [glueSealShape, Shape.all])
  have bnon := hbnd p.nonce (by simp [glueSealShape, Shape.all])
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
  refine ⟨by simpa [glueSealShape] using a0, by simpa [glueSealShape, len64] using a4,
    by simpa [glueSealShape, len64] using a7, by simp at btag; omega, by simp at bnon; omega,
    hstkok.1, hstkok.2.1, fun a ha => ⟨(hstkok.2.2 a ha).1, (hstkok.2.2 a ha).2, hstkoth a ha⟩,
    fun i hi => (hstkarg _ ?_).2, hr.1, hr.2.1, ?_, htl16, fun i hi => hsecreg i (by
      simp [glueSealShape]; omega) (by simp [glueSealShape]), h30⟩
  · show InRange s.sp (8 * ((glueSealShape p).args.length - 8)) _
    simp only [glueSealShape, List.length_cons, List.length_nil]
    have := hstkok.2.1
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  · simpa [ctxTagLenOff] using htl

end Q789.SealErr
end

section
-- module Solutions.Q853S.Q789.SealErr2Loop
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

theorem rd_ne (r : RegFile) (d i : BitVec 5) (v : BitVec 64) (h : i ≠ d) :
    (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

theorem rd_same (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

end Q789.SealErr2
end

section
-- module Solutions.Q853S.Q789.SealErr2Path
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

end Q789.SealErr2
end

section
-- module Solutions.Q853S.Q789.SealErr2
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

variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}

theorem iov_bound {s : State} (hA : ApiPre HInv EInv env p (glueSealShape p) s) :
    p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbnd, -⟩ := hA
  have := hbnd (p.iovAt, 24 * p.iov.length) (by simp [glueSealShape, Shape.all, vecArrays])
  simpa using this

end Q789.SealErr2
end

section
-- module Solutions.Q853S.Q791.SealAsm1Base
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

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Memory -/

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m')
    (h : ∀ a, A a → B a) : Wrote B m m' :=
  ⟨w.perm, w.vm, fun x hx => w.rd x (fun ha => hx (h x ha))⟩

theorem read8_write64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

/-- Reading the bytes of an 8-byte write gives the same values over any memory. -/
theorem read8_write64_eq (m m' : Memory) (c v a : BitVec 64) (ha : InRange c 8 a) :
    (m.write64 c v).read8 a = (m'.write64 c v).read8 a := by
  have e : a = c + BitVec.ofNat 64 (a - c).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have hlt : (a - c).toNat < 8 := by
    unfold InRange at ha; rw [BitVec.toNat_sub]; omega
  rw [e, read8_write64_in _ _ _ _ hlt, read8_write64_in _ _ _ _ hlt]

theorem readLe_write64_same (m : Memory) (a v : BitVec 64) :
    readLe (m.write64 a v) a 8 = v.toNat := by
  rw [← readLe_read64, read64_write64_same]

/-! ## Conditions -/

theorem cond_cs (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (y ≤ x) := by
  simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Call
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
-- module Solutions.Q853S.Q791.SealAsm1Branch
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

theorem exec_bcond_t (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = true) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + off } := by
  rw [exec_bcond, h]; rfl

theorem reach_norm {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (S' : Bool → State) (h : ∀ b, S b = S' b) (r : Reach k s₀ S' Q) : Reach k s₀ S Q := by
  rw [show S = S' from funext h]; exact r

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Key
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

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Tail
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


theorem isReadable_of_isRw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Facts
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

theorem all_of_outs {x : Buf} (hx : x ∈ (glueSealShape p).outs) : x ∈ (glueSealShape p).all := by
  unfold Shape.all; simp [hx]

theorem all_of_arrays {x : Buf} (hx : x ∈ (glueSealShape p).arrays) :
    x ∈ (glueSealShape p).all := by
  unfold Shape.all; simp [hx]

theorem all_of_cell : cellBuf p.cell ∈ (glueSealShape p).all := by
  unfold Shape.all; simp [glueSealShape]

theorem buf_bound (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).all) : x.1.toNat + x.2 ≤ 2 ^ 48 :=
  hA.2.2.2.2.2.2.2.2.2.2.1 x hx

theorem buf_ns (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).all) {a : BitVec 64} (ha : InBuf x a) :
    ¬ stackBelow p.stackLo s0.sp a :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx a ha).2.1

theorem buf_rw (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).outs) {a : BitVec 64} (ha : InBuf x a) : IsRw s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx) a ha

theorem cell_rw (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {a : BitVec 64}
    (ha : InBuf (cellBuf p.cell) a) : IsRw s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_right _ (by simp [glueSealShape])) a ha

theorem inBuf_add {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 48) {i : Nat} (hi : i < x.2) :
    InBuf x (x.1 + BitVec.ofNat 64 i) := by
  unfold InBuf InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem iov_arr : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).arrays := by
  simp [glueSealShape, vecArrays]

theorem ad_arr : (p.advAt, 16 * p.adv.length) ∈ (glueSealShape p).arrays := by
  simp [glueSealShape, vecArrays]

theorem tag_out : p.tag ∈ (glueSealShape p).outs := by
  simp [glueSealShape]

theorem gw_out {x : Buf} (hx : x ∈ (glueSealShape p).outs) {a : BitVec 64} (ha : InBuf x a) :
    GW p (glueSealShape p) s0 a :=
  Or.inr ⟨x, List.mem_append_left _ hx, ha⟩

theorem gw_cell {a : BitVec 64} (ha : InBuf (cellBuf p.cell) a) : GW p (glueSealShape p) s0 a :=
  Or.inr ⟨_, List.mem_append_right _ (by simp [glueSealShape]), ha⟩

end

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm2Gen
/-!
# q791 `seal_asm2_chacha`: instructions, and the invariant without `x25`

Between 0x1003cbc and 0x1004094 the static keeps `tag_len` in `x28` and uses `x25` for
`len0 % 64`, so `SealAsm1.Gen` (which fixes `x25`) does not hold there. `GenB` is `Gen` without
its `x25` clause; `reach_leafB` runs a leaf call from a `GenB` state.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-! ## Instructions -/

theorem exec_ands (s : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) imm) s
      = { s with
          regs := s.regs.write d (s.regs.read n &&& imm),
          pstate := andsPS (s.regs.read n) imm,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn, andsPS]

theorem cond_eq_ands (v imm : BitVec 64) :
    ConditionHolds .EQ (andsPS v imm) = decide (v &&& imm = 0#64) := by
  simp [ConditionHolds, andsPS]; rfl

theorem exec_subr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_sub]

/-! ## The invariant without `x25` -/

end Q791.SealAsm2
end

section
-- module Solutions.Q853S.Q791.CalcTagBase
/-!
# q791 `calc_tag_post` (0x1004210-0x1004298): definitions and the leaf calls inside it

`calc_tag_post(state, tag, ct_len, ad_len)` is a local function of the static that both C
fallbacks (seal and open) call:

```
0x1004210  sub  sp, sp, #0x40                ; frame fr = sp - 64
0x1004214  stp  x22, x21, [sp, #32]
0x1004218  mov  x22, x3                      ; ad_len
0x100421c  mov  x21, x2                      ; ct_len
0x1004220  stp  x20, x19, [sp, #48]
0x1004224  mov  x19, x1                      ; tag
0x1004228  ands x8, x2, #0xf
0x100422c  mov  x20, x0                      ; state
0x1004230  stp  x29, x30, [sp, #16]
0x1004234  add  x29, sp, #0x10
0x1004238  b.eq 0x1004254
0x100423c  mov  w9, #0x10                    ; ct_len % 16 ≠ 0: the padding
0x1004240  nop
0x1004244  adr  x1, 0x10003c0                ; 16 zero bytes in .rodata
0x1004248  sub  x2, x9, x8
0x100424c  mov  x0, x20
0x1004250  bl   CRYPTO_poly1305_update
0x1004254  add  x1, sp, #0x8
0x1004258  mov  x0, x20
0x100425c  mov  w2, #0x8
0x1004260  str  x22, [sp, #8]
0x1004264  bl   CRYPTO_poly1305_update       ; le64(ad_len)
0x1004268  add  x1, sp, #0x8
0x100426c  mov  x0, x20
0x1004270  mov  w2, #0x8
0x1004274  str  x21, [sp, #8]
0x1004278  bl   CRYPTO_poly1305_update       ; le64(ct_len)
0x100427c  mov  x0, x20
0x1004280  mov  x1, x19
0x1004284  bl   CRYPTO_poly1305_finish
0x1004288  ldp  x20, x19, [sp, #48]
0x100428c  ldp  x22, x21, [sp, #32]
0x1004290  ldp  x29, x30, [sp, #16]
0x1004294  add  sp, sp, #0x40
0x1004298  ret
```

This module: the message `tailMsg` the function appends, the entry and exit conditions
(`Entry`, `Exit`), the in-function invariant `MidB`, and `call_mid` (a `bl` to a leaf from a
`MidB` state, in lockstep).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

section
variable {s₀ : Bool → State} {PRep : PolyRep} {c31 : Prop}
  {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}

theorem Entry.fr (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) :
    (spv - 64#64).toNat = spv.toNat - 64 := by
  have := hE.lo
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

/-- A byte of the frame `[spv - 64 + o, …)`. -/
theorem Entry.frT (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (o : Nat)
    (h : o < 64) : (spv - 64#64 + BitVec.ofNat 64 o).toNat = spv.toNat - 64 + o := by
  have := hE.lo
  have := hE.h48
  rw [toNat_add_of _ _ (by rw [hE.fr]; omega), hE.fr]

theorem Entry.frS (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (o n : Nat)
    (h : o + n ≤ 64) : InSet (stackBelow stackLo spv) (spv - 64#64 + BitVec.ofNat 64 o) n := by
  intro i hi
  have := hE.lo
  have := hE.h48
  unfold stackBelow
  rw [nfk, hE.frT _ (by omega)]
  omega

/-- No byte of the state or the tag is in the stack below `spv`. -/
theorem Entry.nsSt (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    {a : BitVec 64} (ha : stackBelow stackLo spv a) : ¬ InBuf (stBuf st) a :=
  fun h => hE.stNs a h ha

theorem Entry.nsTag (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    {a : BitVec 64} (ha : stackBelow stackLo spv a) : ¬ InBuf (tag, 16) a :=
  fun h => hE.tagNs a h ha

/-- The callee's stack (below the frame) lies in the stack below `spv`. -/
theorem Entry.sbFr (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    {a : BitVec 64} (ha : stackBelow stackLo (spv - 64#64) a) : stackBelow stackLo spv a := by
  unfold stackBelow at *
  rw [hE.fr] at ha
  omega

end

theorem lowEq_lsec (c31 : Prop) (pr : BitVec 5 → Prop) {X : Bool → State} (hA : Agree c31 X)
    (hsp : (X false).sp = (X true).sp) (hpc : (X false).pc = (X true).pc)
    (hdit : (X false).dit = (X true).dit) (hst : (X false).status = (X true).status)
    (hr : ∀ i, pr i → (X false).regs.read i = (X true).regs.read i) :
    LowEq (lsec c31 pr) (X false) (X true) := by
  refine ⟨fun i hi => ?_, fun i hi => absurd trivial hi, fun i hi => absurd trivial hi,
    fun h => absurd trivial h, hA.perm, hA.vm, fun a ha => absurd trivial ha, hsp, hpc, hA.tp,
    hA.fpsr, hdit, hA.excl, hst, hA.os⟩
  by_cases h : i = 31#5
  · subst h
    exact hA.x31 (fun h' => hi (Or.inl ⟨rfl, h'⟩))
  · exact hr i (Classical.byContradiction fun h' => hi (Or.inr ⟨h, h'⟩))

theorem Agree.call {c31 : Prop} {X : Bool → State} (h : Agree c31 X) (r e : BitVec 64) :
    Agree c31 (fun b => { X b with regs := (X b).regs.write 30#5 r, pc := e }) :=
  ⟨h.perm, h.vm, h.os, h.tp, h.fpsr, h.excl, fun hc => by
    show ((X false).regs.write 30#5 r).read 31 = ((X true).regs.write 30#5 r).read 31
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact h.x31 hc⟩

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- A `bl` from a `MidB` state at `pcv` to a leaf contract (`PlainCall`) whose footprint is in the
state and the tag; both runs continue at `pcv + 4` from a `MidB` state, with the leaf's
postcondition and its memory frame. -/
theorem call_mid {PRep : PolyRep} {c31 : Prop} {stackLo spv st tag ret clen adlen : BitVec 64}
    {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    {α : Type} {entry : BitVec 64} {sh : PlainArgs α → PlainShape}
    {pre : PlainArgs α → State → Prop} {secOut : PlainArgs α → State → Secrets}
    {post : PlainArgs α → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre secOut post) (pr : BitVec 5 → Prop)
    (arg : α) (X : Bool → State) (pcv : BitVec 64) (o : Nat) (off : BitVec 64)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X pcv)
    (hdec : decode (word o) = some (.bl off)) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpr : 0x1004210 ≤ pcv.toNat ∧ pcv.toNat < 0x100429c)
    (hent : pcv + off = entry) (hret : pcv + 4#64 ∈ returnSites entry)
    (hne1 : entry ≠ pcv + 4#64)
    (hpre : ∀ b, PlainPre (lsec c31 pr) stackLo (sh ⟨lsec c31 pr, stackLo, arg⟩)
        { X b with regs := (X b).regs.write 30#5 (pcv + 4#64), pc := entry } ∧
      pre ⟨lsec c31 pr, stackLo, arg⟩
        { X b with regs := (X b).regs.write 30#5 (pcv + 4#64), pc := entry })
    (hpr30 : pr 30#5)
    (hargs : ∀ i, pr i → i ≠ 30#5 → (X false).regs.read i = (X true).regs.read i)
    (h31 : ¬ c31 → ¬ (secOut ⟨lsec c31 pr, stackLo, arg⟩
      { X false with regs := (X false).regs.write 30#5 (pcv + 4#64), pc := entry }).regs 31)
    (hfp : ∀ c, PlainOut (sh ⟨lsec c31 pr, stackLo, arg⟩) c → InBuf (stBuf st) c ∨ InBuf (tag, 16) c)
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T (pcv + 4#64) →
      (∀ b, post ⟨lsec c31 pr, stackLo, arg⟩
        { X b with regs := (X b).regs.write 30#5 (pcv + 4#64), pc := entry } (T b)) →
      (∀ b a, ¬ PlainOut (sh ⟨lsec c31 pr, stackLo, arg⟩) a → ¬ stackBelow stackLo (spv - 64#64) a →
        (T b).mem.read8 a = (X b).mem.read8 a) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hfr := hE.fr
  have hlo := hE.lo
  have h48 := hE.h48
  refine stepA pcv o (.bl off)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + off })
    hdec ha ho h4 (by intro h; cases h) rfl (fun _ _ => rfl) hM.good hM.pc
    (fun b => hE.ra b pcv hpr.1 hpr.2) (fun b => exec_bl _ _) ?_
    (by subst ha; unfold InMain; simp only [BitVec.toNat_ofNat] at hpr ⊢; omega)
  refine reach_norm (fun b => { X b with
    regs := (X b).regs.write 30#5 (pcv + 4#64), pc := entry })
    (fun b => by dsimp only; rw [hM.pc b, hent]) ?_
  have hreg : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((X b).regs.write 30#5 (pcv + 4#64)).read i = (X b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  refine reach_call hc ⟨lsec c31 pr, stackLo, arg⟩ (fun _ => rfl) (fun b => (hM.good b).2.1)
    hM.il (fun b => ?_) (fun b => ⟨hM.env b,
      (hM.good b).2.2, by show (X b).sp.toNat % 16 = 0; rw [hM.sp b, hfr]; have := hE.al; omega,
      by show ((X b).regs.write 30#5 (pcv + 4#64)).read 30 ∈ returnSites entry
         rw [show (30 : BitVec 5) = 30#5 from rfl, rd_same]; exact hret,
      hpre b⟩)
    (lowEq_lsec c31 pr (hM.agree.call (pcv + 4#64) entry)
      (by show (X false).sp = (X true).sp; rw [hM.sp, hM.sp]) rfl
      (by show (X false).dit = (X true).dit; rw [(hM.good false).2.2, (hM.good true).2.2])
      (by show (X false).status = (X true).status; rw [(hM.good false).2.1, (hM.good true).2.1])
      (fun i hi => ?_))
    (fun b => by show (X b).sp.toNat < _; rw [hM.sp b, hfr]; have := hE.below b; omega)
    (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · change entry = ((X b).regs.write 30#5 (pcv + 4#64)).read 30 at h
      rw [show (30 : BitVec 5) = 30#5 from rfl, rd_same] at h
      exact hne1 h
    · have h' : (X b).status = _ := h
      rw [(hM.good b).2.1] at h'; cases h'
    · have h' : (X b).status = _ := h
      rw [(hM.good b).2.1] at h'; cases h'
  · by_cases h30 : i = 30#5
    · subst h30
      show ((X false).regs.write 30#5 _).read 30#5 = ((X true).regs.write 30#5 _).read 30#5
      rw [rd_same, rd_same]
    · show ((X false).regs.write 30#5 _).read i = ((X true).regs.write 30#5 _).read i
      rw [hreg false i h30, hreg true i h30]
      exact hargs i hi h30
  -- after the call
  have hlT' := hlT
  obtain ⟨treg, _, _, _, tperm, tvm, _, _, _, ttp, tfpsr, _, texcl, _, tos⟩ := hlT'
  have hpp := fun b => (hpT b).2.2.1
  have hfp' : ∀ b a, ¬ InBuf (stBuf st) a → ¬ InBuf (tag, 16) a → ¬ stackBelow stackLo spv a →
      (T b).mem.read8 a = (X b).mem.read8 a := by
    intro b a h1 h2 h3
    refine ((hpp b).2.1 a ?_).2.2
    rintro (h | h)
    · rcases hfp a h with h | h
      · exact h1 h
      · exact h2 h
    · have h' : stackBelow stackLo (X b).sp a := h
      rw [hM.sp b] at h'
      exact h3 (hE.sbFr h')
  have hkeep : ∀ b (o : Nat), 16 ≤ o → o + 8 ≤ 64 →
      (T b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 o)
        = (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 o) := by
    intro b o h1 h2
    refine read64_congr (P := fun a => ¬ PlainOut (sh ⟨lsec c31 pr, stackLo, arg⟩) a ∧
      ¬ stackBelow stackLo (spv - 64#64) a) (fun a h => ((hpp b).2.1 a ?_).2.2) _
      (fun i hi => ⟨fun h => ?_, fun h => ?_⟩)
    · rintro (h' | h')
      · exact h.1 h'
      · have h'' : stackBelow stackLo (X b).sp a := h'
        rw [hM.sp b] at h''
        exact h.2 h''
    · have hs := hE.frS o 8 h2 i hi
      rcases hfp _ h with h | h
      · exact hE.nsSt hs h
      · exact hE.nsTag hs h
    · unfold stackBelow at h
      rw [nfk, hE.frT _ (by omega), hfr] at h
      omega
  have hst : ∀ b, (T b).status = .Running := fun b => (hpp b).1.1
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), hst b, (hpT b).2.1.trans (hM.good b).2.2⟩,
    hilT, fun b => ?_, fun b => ?_, fun b => (hpp b).1.2.2.1.trans (hM.sp b),
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b i h1 h2 => ((hpp b).1.2.2.2.1 i (by omega) (by omega)).trans
      ((hreg b i (by intro h; subst h; simp at h2)).trans (hM.hi b i h1 h2)),
    fun b => (hkeep b 16 (by omega) (by omega)).trans (hM.s16 b),
    fun b => (hkeep b 24 (by omega) (by omega)).trans (hM.s24 b),
    fun b => (hkeep b 32 (by omega) (by omega)).trans (hM.s32 b),
    fun b => (hkeep b 40 (by omega) (by omega)).trans (hM.s40 b),
    fun b => (hkeep b 48 (by omega) (by omega)).trans (hM.s48 b),
    fun b => (hkeep b 56 (by omega) (by omega)).trans (hM.s56 b),
    fun b a h1 h2 h3 => (hfp' b a h1 h2 h3).trans (hM.mem b a h1 h2 h3),
    fun b a => ((hpp b).2.2.1 a trivial).1.trans (hM.perm b a),
    fun b a => ((hpp b).2.2.1 a trivial).2.trans (hM.vm b a),
    fun b => (hpp b).2.2.2.1.trans (hM.os b), fun b => (hpp b).2.2.2.2.1.trans (hM.tp b),
    fun b i h1 h2 => ((hpp b).1.2.2.2.2 i h1 h2).trans (hM.v8 b i h1 h2),
    ⟨tperm, tvm, tos, ttp, tfpsr, texcl, fun h => treg 31 (h31 h)⟩⟩
    (fun b => (hpT b).2.2.2) (fun b a h1 h2 => ((hpp b).2.1 a (by
      rintro (h | h)
      · exact h1 h
      · have h' : stackBelow stackLo (X b).sp a := h
        rw [hM.sp b] at h'
        exact h2 h')).2.2)
  · refine envOk_of (hM.env b) (hpp b).2.2.2.2.1
      (fun a _ h => isRw_of_kept ((hpp b).2.2.1 a trivial).1 ((hpp b).2.2.1 a trivial).2 h)
      (fun a ha => hfp' b a (fun h => hE.stNi a h (inImage_of_inVmlock ha))
        (fun h => hE.tagNf a h (Or.inr (Or.inr (Or.inl ha))))
        (fun h => (hE.stk b a h).2 (inImage_of_inVmlock ha)))
  · rw [(hpp b).1.2.1]
    show ((X b).regs.write 30#5 (pcv + 4#64)).read 30 = _
    rw [show (30 : BitVec 5) = 30#5 from rfl, rd_same]
  · rw [(hpp b).1.2.2.2.1 19#5 (by decide) (by decide), hreg b _ (by decide)]; exact hM.x19 b
  · rw [(hpp b).1.2.2.2.1 20#5 (by decide) (by decide), hreg b _ (by decide)]; exact hM.x20 b
  · rw [(hpp b).1.2.2.2.1 21#5 (by decide) (by decide), hreg b _ (by decide)]; exact hM.x21 b
  · rw [(hpp b).1.2.2.2.1 22#5 (by decide) (by decide), hreg b _ (by decide)]; exact hM.x22 b

end Q791.CalcTag
end

section
-- module Solutions.Q853S.Q791.CalcTagCall
/-!
# q791 `calc_tag_post`: the Poly1305 calls inside it, and register/store updates of `MidB`

`upd_mid`: a `bl CRYPTO_poly1305_update` from a `MidB` state, tracking the message the state at
`st` holds; `fin_mid`: a `bl CRYPTO_poly1305_finish`, giving the tag. Memory facts: the bytes of an
8-byte store (`le64`), and the padding constant at 0x10003c0 (16 zero bytes in `.rodata`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

/-! ## Memory -/

theorem readBytes_write64 (m : Memory) (a v : BitVec 64) : readBytes (m.write64 a v) a 8 = le64 v := by
  unfold readBytes le64
  exact List.map_congr_left fun i hi => read8_write64_in m a v i (List.mem_range.mp hi)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem length_readBytes (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

/-- The padding constant of `calc_tag_post` in the loaded image. -/
theorem pad_bytes (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 16) :
    s.mem.read8 (0x10003c0#64 + BitVec.ofNat 64 i) = 0#8 ∧
      IsReadable s.mem (0x10003c0#64 + BitVec.ofNat 64 i) := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x3c0 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x3c0 + i)
      = 0x10003c0#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e, hb, getD_fileBytes _ _ _ (by omega), Nat.zero_add] at this
  have hz : ∀ j, j < 16 → scriptElfAt (0x3c0 + j) = 0#8 := by decide +kernel
  have hpr : (scriptImg.segments[0]'(by decide +kernel)).perm.r = true := by decide +kernel
  exact ⟨this.2.2.trans (hz i hi), ⟨_, this.1, hpr⟩, this.2.1⟩

theorem pad_rb (s : State) (h : ImageLoaded s) (n : Nat) (hn : n ≤ 16) :
    readBytes s.mem 0x10003c0#64 n = List.replicate n 0#8 := by
  unfold readBytes
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  simp only [List.length_map, List.length_range] at h1
  exact (pad_bytes s h i (by omega)).1

theorem inBuf_pad {n : Nat} (hn : n ≤ 16) {a : BitVec 64} (ha : InBuf (0x10003c0#64, n) a) :
    InImage a := by
  unfold InBuf InRange at ha
  simp only [BitVec.toNat_ofNat] at ha
  unfold InImage InRange
  simp only [BitVec.toNat_ofNat]
  omega

theorem inBuf_pad_eq {n : Nat} {a : BitVec 64} (ha : InBuf (0x10003c0#64, n) a) :
    ∃ i, i < n ∧ a = 0x10003c0#64 + BitVec.ofNat 64 i := by
  unfold InBuf InRange at ha
  simp only [BitVec.toNat_ofNat] at ha
  refine ⟨a.toNat - 0x10003c0, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_of _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## `MidB` updates -/

section
variable {s₀ : Bool → State} {PRep : PolyRep} {c31 : Prop}
  {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}

/-- An 8-byte store to `[spv - 64 + 8, spv - 64 + 16)` and a `pc` update. -/
theorem MidB.st8 {X : Bool → State} {pcv : BitVec 64}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (h : MidB stackLo spv st tag ret clen adlen c31 U X pcv) (v : BitVec 64) (f : BitVec 64) :
    MidB stackLo spv st tag ret clen adlen c31 U
      (fun b => { X b with mem := (X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) v, pc := f }) f := by
  have hlo := hE.lo
  have h48 := hE.h48
  have hS := hE.frS 8 8 (by omega)
  have hR : ∀ b, RwN (X b).mem (spv - 64#64 + BitVec.ofNat 64 8) 8 := fun b i hi =>
    isRw_of_kept (h.perm b _) (h.vm b _) (hE.stk b _ (hS i hi)).1
  have w : ∀ b, Wrote (stackBelow stackLo spv) (X b).mem
      ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) v) := fun b => Wrote.w64 v hS (hR b)
  have hk : ∀ b (o : Nat), 16 ≤ o → o + 8 ≤ 64 →
      ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) v).read64 (spv - 64#64 + BitVec.ofNat 64 o)
        = (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 o) := fun b o h1 h2 =>
    r64w64 _ _ _ o 8 (by omega) (by omega) (by omega)
  refine ⟨fun b => ⟨code_wrote (h.good b).1 (w b) (fun x hx => (hE.stk b x hx).2), (h.good b).2.1,
      (h.good b).2.2⟩, fun b => imageLoaded_wrote (h.il b) (w b) (fun x hx => (hE.stk b x hx).2),
    fun b => Wrote.envOk (w b) (fun x hx => (hE.stk b x hx).2) rfl (h.env b), fun _ => rfl, h.sp,
    h.x19, h.x20, h.x21, h.x22, h.hi,
    fun b => (hk b 16 (by omega) (by omega)).trans (h.s16 b),
    fun b => (hk b 24 (by omega) (by omega)).trans (h.s24 b),
    fun b => (hk b 32 (by omega) (by omega)).trans (h.s32 b),
    fun b => (hk b 40 (by omega) (by omega)).trans (h.s40 b),
    fun b => (hk b 48 (by omega) (by omega)).trans (h.s48 b),
    fun b => (hk b 56 (by omega) (by omega)).trans (h.s56 b),
    fun b a h1 h2 h3 => ((w b).rd a h3).trans (h.mem b a h1 h2 h3),
    fun b a => ((w b).perm a).trans (h.perm b a), fun b a => ((w b).vm a).trans (h.vm b a),
    h.os, h.tp, h.v8,
    ⟨fun a => by
      show ((X false).mem.write64 _ v).perm a = ((X true).mem.write64 _ v).perm a
      rw [(w false).perm, (w true).perm]; exact h.agree.perm a,
     fun a => by
      show ((X false).mem.write64 _ v).vmMeta a = ((X true).mem.write64 _ v).vmMeta a
      rw [(w false).vm, (w true).vm]; exact h.agree.vm a,
     h.agree.os, h.agree.tp, h.agree.fpsr, h.agree.excl, h.agree.x31⟩⟩

end

/-! ## The Poly1305 calls -/

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- `bl CRYPTO_poly1305_update(st, xin, n)` from a `MidB` state: the state at `st` then holds the
message followed by the `n` input bytes `inb`. -/
theorem upd_mid {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (X : Bool → State) (pcv : BitVec 64) (o : Nat) (off : BitVec 64)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X pcv)
    (hdec : decode (word o) = some (.bl off)) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpr : 0x1004210 ≤ pcv.toNat ∧ pcv.toNat < 0x100429c)
    (hent : pcv + off = polyUpdateAddr) (hret : pcv + 4#64 ∈ returnSites polyUpdateAddr)
    (hne1 : polyUpdateAddr ≠ pcv + 4#64)
    (xin : BitVec 64) (n : Nat) (inb : Bytes) (mlen' : Nat) (msg : Bytes)
    (hx0 : ∀ b, (X b).regs.read 0#5 = st) (hx1 : ∀ b, (X b).regs.read 1#5 = xin)
    (hx2 : ∀ b, (X b).regs.read 2#5 = len64 n)
    (hn : n < 2 ^ 64) (hxb : xin.toNat + n ≤ 2 ^ 64)
    (hrd : ∀ b a, InBuf (xin, n) a → IsReadable (X b).mem a)
    (hns : ∀ a, InBuf (xin, n) a → ¬ stackBelow stackLo (spv - 64#64) a)
    (hdis : BufDisjoint (stBuf st) (xin, n))
    (hinb : ∀ b, readBytes (X b).mem xin n = inb)
    (hpoly : ∀ b, PolyHolds PRep st mlen' (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T (pcv + 4#64) →
      (∀ b, PolyHolds PRep st (mlen' + n) (T b)) →
      (∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
        PRep st (readBytes (T b).mem st 512) key (m ++ (msg ++ inb))) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hfr := hE.fr
  have hlo := hE.lo
  have h48 := hE.h48
  have hreg : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((X b).regs.write 30#5 (pcv + 4#64)).read i = (X b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  refine call_mid hE hP.update pr3 ⟨st, xin, n, mlen'⟩ X pcv o off hM hdec ha ho h4 hpr hent hret
    hne1 (fun b => ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [pUpdateShape]; omega)⟩,
      by simp [pUpdateShape], by simp [pUpdateShape], by simp [pUpdateShape], fun i hi h => ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, hpoly b, hdis⟩) (Or.inr rfl) (fun i hi h30 => ?_)
    (fun h h' => ?_) ?_ (fun T hT hpost hfp => hcont T hT (fun b => ?_) (fun b key m h => ?_))
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [pUpdateShape] at hi; omega
    rcases this with rfl | rfl | rfl
    · show ((X b).regs.write 30#5 _).read 0#5 = st
      rw [hreg b _ (by decide)]; exact hx0 b
    · show ((X b).regs.write 30#5 _).read 1#5 = xin
      rw [hreg b _ (by decide)]; exact hx1 b
    · show ((X b).regs.write 30#5 _).read 2#5 = len64 n
      rw [hreg b _ (by decide)]; exact hx2 b
  · simp only [pUpdateShape] at hi
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · simp at hi
    · exact h (Or.inl (by omega))
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h (Or.inr rfl)
  · simp only [pUpdateShape, stBuf, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact ⟨hn, hxb⟩
    · exact ⟨by omega, hE.stB⟩
  · simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl a ha
    exact hrd b a ha
  · simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl a ha
    exact isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.stRw b a ha)
  · simp only [pUpdateShape, stBuf, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro x (rfl | rfl) a ha h'
    · have h'' : stackBelow stackLo (X b).sp a := h'
      rw [hM.sp b] at h''
      exact hns a ha h''
    · have h'' : stackBelow stackLo (X b).sp a := h'
      rw [hM.sp b] at h''
      exact hE.stNs a ha (hE.sbFr h'')
  · simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl a ha hf
    exact hE.stNi a ha (frozen_image hf)
  · refine ⟨by show stackLo.toNat + 1024 ≤ (X b).sp.toNat; rw [hM.sp b, hfr]; omega,
      by show (X b).sp.toNat ≤ _; rw [hM.sp b, hfr]; omega, fun a ha => ?_⟩
    have h' : stackBelow stackLo (X b).sp a := ha
    rw [hM.sp b] at h'
    have := hE.stk b a (hE.sbFr h')
    exact ⟨isRw_of_kept (hM.perm b a) (hM.vm b a) this.1, this.2⟩
  · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
      rcases hi with hi | rfl
      · bv_omega
      · exact absurd rfl h30
    rcases this with rfl | rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
    · rw [hx2, hx2]
  · simp only [plainSecOut, Secrets.afterCall, lsec] at h'
    rcases h' with (⟨-, h'⟩ | ⟨h', -⟩) | ⟨h', -⟩
    · exact h h'
    · exact h' rfl
    · exact absurd h' (by decide)
  · rintro c ⟨x, hx, hc⟩
    simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact Or.inl hc
  · -- the state represents one more chunk
    obtain ⟨key, m, hl, hm⟩ := hpoly b
    refine ⟨key, m ++ inb, by rw [List.length_append, hl, ← hinb b, length_readBytes], ?_⟩
    have := hpost b key m hm
    have e : readBytes (X b).mem xin n = inb := hinb b
    exact e ▸ this
  · have := hpost b key (m ++ msg) (hrel b key m h)
    have e : readBytes (X b).mem xin n = inb := hinb b
    rw [← List.append_assoc]
    exact e ▸ this

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- `bl CRYPTO_poly1305_finish(st, tag)` from a `MidB` state: the tag of the message. -/
theorem fin_mid {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (X : Bool → State) (pcv : BitVec 64) (o : Nat) (off : BitVec 64)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X pcv)
    (hdec : decode (word o) = some (.bl off)) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpr : 0x1004210 ≤ pcv.toNat ∧ pcv.toNat < 0x100429c)
    (hent : pcv + off = polyFinishAddr) (hret : pcv + 4#64 ∈ returnSites polyFinishAddr)
    (hne1 : polyFinishAddr ≠ pcv + 4#64) (mlen' : Nat) (msg : Bytes)
    (hx0 : ∀ b, (X b).regs.read 0#5 = st) (hx1 : ∀ b, (X b).regs.read 1#5 = tag)
    (hpoly : ∀ b, PolyHolds PRep st mlen' (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T (pcv + 4#64) →
      (∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
        readBytes (T b).mem tag 16 = Poly1305Boringssl.poly1305Mac (m ++ msg) key) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hfr := hE.fr
  have hlo := hE.lo
  have h48 := hE.h48
  have hreg : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((X b).regs.write 30#5 (pcv + 4#64)).read i = (X b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  refine call_mid hE hP.finish pr2 ⟨st, tag, 0, mlen'⟩ X pcv o off hM hdec ha ho h4 hpr hent hret
    hne1 (fun b => ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [pFinishShape]; omega)⟩,
      by simp [pFinishShape], by simp [pFinishShape], by simp [pFinishShape], fun i hi h => ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, hpoly b, hE.dis⟩) (Or.inr rfl) (fun i hi h30 => ?_)
    (fun h h' => ?_) ?_ (fun T hT hpost hfp => hcont T hT (fun b key m h => ?_))
  · have : i = 0 ∨ i = 1 := by simp [pFinishShape] at hi; omega
    rcases this with rfl | rfl
    · show ((X b).regs.write 30#5 _).read 0#5 = st
      rw [hreg b _ (by decide)]; exact hx0 b
    · show ((X b).regs.write 30#5 _).read 1#5 = tag
      rw [hreg b _ (by decide)]; exact hx1 b
  · simp only [pFinishShape] at hi
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · simp at hi
    · exact h (Or.inl (by omega))
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h (Or.inr rfl)
  · simp only [pFinishShape, stBuf, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact ⟨by omega, hE.stB⟩
    · exact ⟨by omega, hE.tagB⟩
  · simp [pFinishShape]
  · simp only [pFinishShape, stBuf, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) a ha
    · exact isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.stRw b a ha)
    · exact isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.tagRw b a ha)
  · simp only [pFinishShape, stBuf, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) a ha h'
    · have h'' : stackBelow stackLo (X b).sp a := h'
      rw [hM.sp b] at h''
      exact hE.stNs a ha (hE.sbFr h'')
    · have h'' : stackBelow stackLo (X b).sp a := h'
      rw [hM.sp b] at h''
      exact hE.tagNs a ha (hE.sbFr h'')
  · simp only [pFinishShape, stBuf, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) a ha hf
    · exact hE.stNi a ha (frozen_image hf)
    · exact hE.tagNf a ha hf
  · refine ⟨by show stackLo.toNat + 1024 ≤ (X b).sp.toNat; rw [hM.sp b, hfr]; omega,
      by show (X b).sp.toNat ≤ _; rw [hM.sp b, hfr]; omega, fun a ha => ?_⟩
    have h' : stackBelow stackLo (X b).sp a := ha
    rw [hM.sp b] at h'
    have := hE.stk b a (hE.sbFr h')
    exact ⟨isRw_of_kept (hM.perm b a) (hM.vm b a) this.1, this.2⟩
  · have : i = 0#5 ∨ i = 1#5 := by
      rcases hi with hi | rfl
      · bv_omega
      · exact absurd rfl h30
    rcases this with rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
  · simp only [plainSecOut, Secrets.afterCall, lsec] at h'
    rcases h' with (⟨-, h'⟩ | ⟨h', -⟩) | ⟨h', -⟩
    · exact h h'
    · exact h' rfl
    · exact absurd h' (by decide)
  · rintro c ⟨x, hx, hc⟩
    simp only [pFinishShape, stBuf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hc
    · exact Or.inr hc
  · exact hpost b key (m ++ msg) (hrel b key m h)

end Q791.CalcTag
end

section
-- module Solutions.Q853S.Q791.CalcTagStep
/-!
# q791: stack-slot loads and stores at `base + o` (for `calc_tag_post` and the C fallback)

`stepStpO`, `stepLdpO`, `stepStrO`, `stepLdrO`: `stp`/`ldp`/`str`/`ldr` of doublewords at
`[sp, #o]`, with `sp = base`, stating the addresses as `base + BitVec.ofNat 64 o` (and
`base + BitVec.ofNat 64 (o + 8)`), and `exec_*'` forms of register moves with the value given.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

theorem exec_movr' (s : State) (d m : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) (h : s.regs.read m = v) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  rw [exec_movr _ _ _ hd hm, h]

theorem exec_addfromsp' (s : State) (d : BitVec 5) (imm : BitVec 12) (v : BitVec 64)
    (hd : (d == 31#5) = false) (h : s.sp + imm.zeroExtend 64 = v) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  rw [exec_addfromsp _ _ _ hd, h]

theorem spAligned_of {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of _ h

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem stepStpO (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (imm base : BitVec 64) (off : Nat)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = base) (hal : base.toNat % 16 = 0) (himm : imm = BitVec.ofNat 64 off)
    (hw1 : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 off) 8)
    (hw2 : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 (off + 8)) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (base + BitVec.ofNat 64 off) (v1 b)).write64
        (base + BitVec.ofNat 64 (off + 8)) (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine stepStp pcv o r1 r2 (.Offset .sp imm) (base + BitVec.ofNat 64 off) v1 v2 hdec ha ho h4 hg
    hpc hra (fun b => by
      unfold checkAddrSPAligned checkRegSPAligned
      exact spAligned_of (by rw [hsp b]; exact hal))
    (fun b => by
      show ((S b).sp + imm, none) = _
      rw [hsp b, himm])
    hw1 (fun b => by rw [nf8]; exact hw2 b) hv1 hv2 ?_ hm
  simp only [nf8]
  exact h

theorem stepLdpO (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (imm base : BitVec 64) (off : Nat)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = base) (hal : base.toNat % 16 = 0) (himm : imm = BitVec.ofNat 64 off)
    (hr1 : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 off) 8)
    (hr2 : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 (off + 8)) 8)
    (hv1 : ∀ b, (S b).mem.read64 (base + BitVec.ofNat 64 off) = v1 b)
    (hv2 : ∀ b, (S b).mem.read64 (base + BitVec.ofNat 64 (off + 8)) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q :=
  stepLdp_q853s pcv o d1 d2 (.Offset .sp imm) (base + BitVec.ofNat 64 off) v1 v2 hdec ha ho h4 h1 h2 hg
    hpc hra (fun b => by
      unfold checkAddrSPAligned checkRegSPAligned
      exact spAligned_of (by rw [hsp b]; exact hal))
    (fun b => by
      show ((S b).sp + imm, none) = _
      rw [hsp b, himm])
    hr1 (fun b => by rw [nf8]; exact hr2 b) hv1 (fun b => by rw [nf8]; exact hv2 b) h hm

theorem stepStrO (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg) (imm base : BitVec 64)
    (off : Nat) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = base) (hal : base.toNat % 16 = 0) (himm : imm = BitVec.ofNat 64 off)
    (hw : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 off) sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.writeSized sz (base + BitVec.ofNat 64 off) (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q :=
  stepStr pcv o sz rt (.Offset .sp imm) (base + BitVec.ofNat 64 off) v hdec ha ho h4 hg hpc hra
    (fun b => by
      unfold checkAddrSPAligned checkRegSPAligned
      exact spAligned_of (by rw [hsp b]; exact hal))
    (fun b => by
      show ((S b).sp + imm, none) = _
      rw [hsp b, himm])
    hw hv h hm

end Q791.CalcTag
end

section
-- module Solutions.Q853S.Q791.CalcTag
/-!
# q791 `calc_tag_post` (0x1004210-0x1004298), one lockstep call

`calc_tag`: from `Entry` (both runs at 0x1004210 with `x0 = st`, `x1 = tag`, `x2 = clen`,
`x3 = adlen`, `x30 = ret`, the Poly1305 state at `st` holding a message of `mlen` bytes), both
runs return to `ret` (`Exit`): `x19`–`x30`, `sp` and the low halves of `v8`–`v15` as at entry,
memory changed only in the state, the tag and the stack below `sp`, every permission kept, and the
16 tag bytes the Poly1305 tag of the state's message followed by `tailMsg clen adlen`.

The listing is in `CalcTagBase`. The proof: `pro` (0x1004210-0x1004234: the frame and the saved
registers), `br` (0x1004238: `b.eq` on `clen % 16`, the padding update 0x100423c-0x1004250),
`lens` (0x1004254-0x1004284: the two length updates and `CRYPTO_poly1305_finish`) and `epi`
(0x1004288-0x1004298: the restores and `ret`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

section
variable {s₀ : Bool → State} {PRep : PolyRep} {c31 : Prop}
  {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}

/-- A `MidB` state from its frame writes and register values. -/
theorem MidB.of (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (X : Bool → State) (pcv : BitVec 64)
    (hst : ∀ b, (X b).status = .Running) (hdit : ∀ b, (X b).dit = true)
    (w : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem (X b).mem)
    (hpc : ∀ b, (X b).pc = pcv) (hsp : ∀ b, (X b).sp = spv - 64#64)
    (h19 : ∀ b, (X b).regs.read 19#5 = tag) (h20 : ∀ b, (X b).regs.read 20#5 = st)
    (h21 : ∀ b, (X b).regs.read 21#5 = clen) (h22 : ∀ b, (X b).regs.read 22#5 = adlen)
    (hi : ∀ b (i : BitVec 5), 23 ≤ i.toNat → i.toNat ≤ 28 → (X b).regs.read i = (U b).regs.read i)
    (h31 : ∀ b, (X b).regs.read 31 = (U b).regs.read 31)
    (s16 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 16) = (U b).regs.read 29#5)
    (s24 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 24) = ret)
    (s32 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 32) = (U b).regs.read 22#5)
    (s40 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 40) = (U b).regs.read 21#5)
    (s48 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 48) = (U b).regs.read 20#5)
    (s56 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 56) = (U b).regs.read 19#5)
    (hos : ∀ b, (X b).os = (U b).os) (htp : ∀ b, (X b).tpidrEl0 = (U b).tpidrEl0)
    (hvr : ∀ b, (X b).vregs = (U b).vregs) (hfpsr : ∀ b, (X b).fpsr = (U b).fpsr)
    (hexcl : ∀ b, (X b).exclFails = (U b).exclFails) :
    MidB stackLo spv st tag ret clen adlen c31 U X pcv := by
  have hA := hE.agree
  refine ⟨fun b => ⟨code_wrote (hE.good b).1 (w b) (fun x hx => (hE.stk b x hx).2), hst b, hdit b⟩,
    fun b => imageLoaded_wrote (hE.il b) (w b) (fun x hx => (hE.stk b x hx).2),
    fun b => Wrote.envOk (w b) (fun x hx => (hE.stk b x hx).2) (htp b) (hE.env b), hpc, hsp,
    h19, h20, h21, h22, hi, s16, s24, s32, s40, s48, s56,
    fun b a _ _ h3 => (w b).rd a h3, fun b a => (w b).perm a, fun b a => (w b).vm a, hos, htp,
    fun b i _ _ => by rw [hvr b], ⟨fun a => ?_, fun a => ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩⟩
  · rw [(w false).perm, (w true).perm]; exact hA.perm a
  · rw [(w false).vm, (w true).vm]; exact hA.vm a
  · rw [hos, hos]; exact hA.os
  · rw [htp, htp]; exact hA.tp
  · rw [hfpsr, hfpsr]; exact hA.fpsr
  · rw [hexcl, hexcl]; exact hA.excl
  · rw [h31, h31]; exact hA.x31 h

theorem inBuf_add64 {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 64) {i : Nat} (hi : i < x.2) :
    InBuf x (x.1 + BitVec.ofNat 64 i) := by
  unfold InBuf InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem gd (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) {S : Bool → State}
    (w : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem (S b).mem)
    (hst : ∀ b, (S b).status = (U b).status) (hd : ∀ b, (S b).dit = (U b).dit) : Good S :=
  fun b => ⟨code_wrote (hE.good b).1 (w b) (fun x hx => (hE.stk b x hx).2),
    (hst b).trans (hE.good b).2.1, (hd b).trans (hE.good b).2.2⟩

end

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1004210-0x1004234: the frame, the saved registers, `ands x8, x2, #0xf`. -/
theorem pro {PRep : PolyRep} {c31 : Prop} {stackLo spv st tag ret clen adlen : BitVec 64}
    {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (hcont : ∀ X : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U X 0x1004238#64 →
      (∀ b, (X b).pstate = andsPS clen 0xf#64) → (∀ b, (X b).regs.read 8#5 = clen &&& 0xf#64) →
      (∀ b, readBytes (X b).mem st 512 = readBytes (U b).mem st 512) → Reach k s₀ X Q) :
    Reach k s₀ U Q := by
  have hfr := hE.fr
  have hlo := hE.lo
  have h48 := hE.h48
  have hal : (spv - 64#64).toNat % 16 = 0 := by rw [hfr]; have := hE.al; omega
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have rwS : ∀ b (o : Nat), o + 8 ≤ 64 → RwN (U b).mem (spv - 64#64 + BitVec.ofNat 64 o) 8 :=
    fun b o h i hi => (hE.stk b _ (hE.frS o 8 h i hi)).1
  -- sub sp, sp, #0x40
  refine stepA 0x1004210#64 12816 (.addSubImm .W64 .SUB .sp .sp 0x040#12 false)
    (fun _ t => { t with sp := spv - 64#64, pc := 0x1004214#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hE.good hE.pc (ra _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by show (spv - 64#64).toNat ≤ _; rw [hfr]; have := hE.below b; omega)
  · rw [exec_subsp, hE.sp b, hE.pc b]; rfl
  -- stp x22, x21, [sp, #32]
  refine stepStpO 0x1004214#64 12820 (.gpr 22#5) (.gpr 21#5) 0x20#64 (spv - 64#64) 32
    (fun b => (U b).regs.read 22#5) (fun b => (U b).regs.read 21#5) rfl rfl (by decide) (by decide)
    hE.good (fun _ => rfl) (ra _ (by decide) (by decide)) (fun _ => rfl) hal rfl
    (fun b => rwS b 32 (by omega)) (fun b => rwS b 40 (by omega))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte]) ?_
  have w1 : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem
      (((U b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 32) ((U b).regs.read 22#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (32 + 8)) ((U b).regs.read 21#5)) := fun b =>
    ((Wrote.refl _ _).then64 _ (hE.frS 32 8 (by omega)) (rwS b 32 (by omega))).then64 _
      (hE.frS 40 8 (by omega)) (rwS b 40 (by omega))
  -- mov x22, x3
  refine stepA 0x1004218#64 12824 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 adlen, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w1 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (hE.x3 b)) ?_
  -- mov x21, x2
  refine stepA 0x100421c#64 12828 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 clen, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w1 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      show ((U b).regs.write 22#5 adlen).read 2#5 = clen
      rw [rd_ne _ _ _ _ (by decide)]; exact hE.x2 b)) ?_
  -- stp x20, x19, [sp, #48]
  refine stepStpO 0x1004220#64 12832 (.gpr 20#5) (.gpr 19#5) 0x30#64 (spv - 64#64) 48
    (fun b => (U b).regs.read 20#5) (fun b => (U b).regs.read 19#5) rfl rfl (by decide) (by decide)
    (by exact gd hE w1 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide)) (fun _ => rfl) hal rfl
    (fun b => (w1 b).rwN (rwS b 48 (by omega))) (fun b => (w1 b).rwN (rwS b 56 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write])
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write]) ?_
  have w2 : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem
      (((((U b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 32) ((U b).regs.read 22#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (32 + 8)) ((U b).regs.read 21#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 48) ((U b).regs.read 20#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (48 + 8)) ((U b).regs.read 19#5)) := fun b =>
    ((w1 b).then64 _ (hE.frS 48 8 (by omega)) (rwS b 48 (by omega))).then64 _
      (hE.frS 56 8 (by omega)) (rwS b 56 (by omega))
  -- mov x19, x1
  refine stepA 0x1004224#64 12836 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 tag, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w2 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      show (((U b).regs.write 22#5 adlen).write 21#5 clen).read 1#5 = tag
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hE.x1 b)) ?_
  -- ands x8, x2, #0xf
  refine stepA 0x1004228#64 12840 (.logicalImm .W64 .ANDS (.gpr 8#5) (.gpr 2#5) 0xf#64)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (clen &&& 0xf#64), pstate := andsPS clen 0xf#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w2 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => by
      rw [exec_ands _ _ _ _ rfl rfl]
      have : (((((U b).regs.write 22#5 adlen).write 21#5 clen).write 19#5 tag)).read 2#5 = clen := by
        rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]
        exact hE.x2 b
      simp only [this]) ?_
  -- mov x20, x0
  refine stepA 0x100422c#64 12844 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 st, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w2 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      show (((((U b).regs.write 22#5 adlen).write 21#5 clen).write 19#5 tag).write 8#5 _).read 0#5 = st
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        rd_ne _ _ _ _ (by decide)]; exact hE.x0 b)) ?_
  -- stp x29, x30, [sp, #16]
  refine stepStpO 0x1004230#64 12848 (.gpr 29#5) (.gpr 30#5) 0x10#64 (spv - 64#64) 16
    (fun b => (U b).regs.read 29#5) (fun b => ret) rfl rfl (by decide) (by decide)
    (by exact gd hE w2 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide)) (fun _ => rfl) hal rfl
    (fun b => (w2 b).rwN (rwS b 16 (by omega))) (fun b => (w2 b).rwN (rwS b 24 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write])
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write]
      exact hE.x30 b) ?_
  have w3 : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem
      (((((((U b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 32) ((U b).regs.read 22#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (32 + 8)) ((U b).regs.read 21#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 48) ((U b).regs.read 20#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (48 + 8)) ((U b).regs.read 19#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 16) ((U b).regs.read 29#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (16 + 8)) ret) := fun b =>
    ((w2 b).then64 _ (hE.frS 16 8 (by omega)) (rwS b 16 (by omega))).then64 _
      (hE.frS 24 8 (by omega)) (rwS b 24 (by omega))
  -- add x29, sp, #0x10
  refine stepA 0x1004234#64 12852 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x010#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (spv - 64#64 + 16#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w3 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_addfromsp' _ _ _ _ rfl rfl) ?_
  -- the state at 0x1004238
  have e : ∀ (m : Memory) (o o' : Nat) (v : BitVec 64), o + 8 ≤ o' ∨ o' + 8 ≤ o → o < 64 →
      o' < 64 → (m.write64 (spv - 64#64 + BitVec.ofNat 64 o') v).read64 (spv - 64#64 + BitVec.ofNat 64 o)
        = m.read64 (spv - 64#64 + BitVec.ofNat 64 o) :=
    fun m o o' v h h1 h2 => r64w64 m _ v o o' h (by omega) (by omega)
  refine hcont _ (MidB.of hE _ _ (fun b => (hE.good b).2.1) (fun b => (hE.good b).2.2) w3
    (fun _ => rfl) (fun _ => rfl)
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b i h1 h2 => by
      dsimp only
      have h8 : i ≠ 8#5 := by intro h; subst h; simp at h1
      have h19 : i ≠ 19#5 := by intro h; subst h; simp at h1
      have h20 : i ≠ 20#5 := by intro h; subst h; simp at h1
      have h21 : i ≠ 21#5 := by intro h; subst h; simp at h1
      have h22 : i ≠ 22#5 := by intro h; subst h; simp at h1
      have h29 : i ≠ 29#5 := by intro h; subst h; simp at h2
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h19, rd_ne _ _ _ _ h20, rd_ne _ _ _ _ h21,
        rd_ne _ _ _ _ h22, rd_ne _ _ _ _ h29])
    (fun b => by
      dsimp only
      simp only [rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 8#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 19#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 20#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 21#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 22#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 29#5 by decide)])
    (fun b => by
      dsimp only
      rw [e _ 16 (16 + 8) _ (by omega) (by omega) (by omega), read64_write64_same])
    (fun b => by
      dsimp only
      exact read64_write64_same _ _ _)
    (fun b => by
      dsimp only
      rw [e _ 32 (16 + 8) _ (by omega) (by omega) (by omega),
        e _ 32 16 _ (by omega) (by omega) (by omega),
        e _ 32 (48 + 8) _ (by omega) (by omega) (by omega),
        e _ 32 48 _ (by omega) (by omega) (by omega),
        e _ 32 (32 + 8) _ (by omega) (by omega) (by omega), read64_write64_same])
    (fun b => by
      dsimp only
      rw [e _ 40 (16 + 8) _ (by omega) (by omega) (by omega),
        e _ 40 16 _ (by omega) (by omega) (by omega),
        e _ 40 (48 + 8) _ (by omega) (by omega) (by omega),
        e _ 40 48 _ (by omega) (by omega) (by omega)]
      exact read64_write64_same _ _ _)
    (fun b => by
      dsimp only
      rw [e _ 48 (16 + 8) _ (by omega) (by omega) (by omega),
        e _ 48 16 _ (by omega) (by omega) (by omega),
        e _ 48 (48 + 8) _ (by omega) (by omega) (by omega), read64_write64_same])
    (fun b => by
      dsimp only
      rw [e _ 56 (16 + 8) _ (by omega) (by omega) (by omega),
        e _ 56 16 _ (by omega) (by omega) (by omega)]
      exact read64_write64_same _ _ _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (fun _ => rfl)
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte, rd_ne])
    (fun b => ?_)
  · exact readBytes_congr fun i hi => (w3 b).rd _ (hE.stNs _ (inBuf_add64 (x := stBuf st)
      (by have := hE.stB; simp only [stBuf]; omega) (by simpa [stBuf] using hi)))


/-! ## Helpers for the rest of the function -/

theorem rdn (r : RegFile) (d i : BitVec 5) (v : BitVec 64) (h : i.toNat ≠ d.toNat) :
    (r.write d v).read i = r.read i :=
  rd_ne _ _ _ _ (fun e => h (congrArg BitVec.toNat e))

theorem and15 (x : BitVec 64) : (x &&& 0xf#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

theorem padLen_zero {clen : BitVec 64} (h : clen &&& 0xf#64 = 0#64) : padLen clen = 0 := by
  have := and15 clen
  rw [h] at this
  unfold padLen
  simp at this
  omega

theorem pad_sub {clen : BitVec 64} (h : ¬ clen &&& 0xf#64 = 0#64) :
    (0x0010#16).zeroExtend 64 - (clen &&& 0xf#64) = len64 (padLen clen) := by
  have h1 := and15 clen
  have h2 : clen.toNat % 16 ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [h1, e]; rfl))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, h1]
  unfold len64 padLen
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem padLen_le (clen : BitVec 64) : padLen clen ≤ 16 := by
  unfold padLen; omega

section
variable {s₀ : Bool → State} {PRep : PolyRep} {c31 : Prop}
  {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}

/-- A `MidB` state with the same memory and environment and `x19`–`x28`, `x31`. -/
theorem MidB.congr {X Y : Bool → State} {pcv pcv' : BitVec 64}
    (h : MidB stackLo spv st tag ret clen adlen c31 U X pcv)
    (hmem : ∀ b, (Y b).mem = (X b).mem) (hv : ∀ b, (Y b).vregs = (X b).vregs)
    (hsp : ∀ b, (Y b).sp = (X b).sp) (hst : ∀ b, (Y b).status = (X b).status)
    (hd : ∀ b, (Y b).dit = (X b).dit) (hos : ∀ b, (Y b).os = (X b).os)
    (htp : ∀ b, (Y b).tpidrEl0 = (X b).tpidrEl0) (hf : ∀ b, (Y b).fpsr = (X b).fpsr)
    (hx : ∀ b, (Y b).exclFails = (X b).exclFails) (hpc : ∀ b, (Y b).pc = pcv')
    (hk : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → (Y b).regs.read i = (X b).regs.read i)
    (h31 : ∀ b, (Y b).regs.read 31 = (X b).regs.read 31) :
    MidB stackLo spv st tag ret clen adlen c31 U Y pcv' := by
  refine ⟨fun b => ⟨by rw [hmem b]; exact (h.good b).1, (hst b).trans (h.good b).2.1,
      (hd b).trans (h.good b).2.2⟩,
    fun b => by unfold ImageLoaded; rw [hmem b]; exact h.il b,
    fun b => by unfold EnvOk; rw [hmem b, htp b]; exact h.env b, hpc,
    fun b => (hsp b).trans (h.sp b),
    fun b => (hk b 19#5 (by decide) (by decide)).trans (h.x19 b),
    fun b => (hk b 20#5 (by decide) (by decide)).trans (h.x20 b),
    fun b => (hk b 21#5 (by decide) (by decide)).trans (h.x21 b),
    fun b => (hk b 22#5 (by decide) (by decide)).trans (h.x22 b),
    fun b i h1 h2 => (hk b i (by omega) h2).trans (h.hi b i h1 h2),
    fun b => by rw [hmem b]; exact h.s16 b, fun b => by rw [hmem b]; exact h.s24 b,
    fun b => by rw [hmem b]; exact h.s32 b, fun b => by rw [hmem b]; exact h.s40 b,
    fun b => by rw [hmem b]; exact h.s48 b, fun b => by rw [hmem b]; exact h.s56 b,
    fun b a h1 h2 h3 => by rw [hmem b]; exact h.mem b a h1 h2 h3,
    fun b a => by rw [hmem b]; exact h.perm b a, fun b a => by rw [hmem b]; exact h.vm b a,
    fun b => (hos b).trans (h.os b), fun b => (htp b).trans (h.tp b),
    fun b i h1 h2 => by rw [hv b]; exact h.v8 b i h1 h2,
    ⟨fun a => by rw [hmem, hmem]; exact h.agree.perm a, fun a => by rw [hmem, hmem]; exact h.agree.vm a,
      by rw [hos, hos]; exact h.agree.os, by rw [htp, htp]; exact h.agree.tp,
      by rw [hf, hf]; exact h.agree.fpsr, by rw [hx, hx]; exact h.agree.excl,
      fun c => by rw [h31, h31]; exact h.agree.x31 c⟩⟩

/-- The 8 bytes at `spv - 64 + 8`: in the stack below `spv`, not below the frame. -/
theorem Entry.slot8 (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) {a : BitVec 64}
    (ha : InBuf (spv - 64#64 + BitVec.ofNat 64 8, 8) a) :
    stackBelow stackLo spv a ∧ ¬ stackBelow stackLo (spv - 64#64) a := by
  have hlo := hE.lo
  have h48 := hE.h48
  have := hE.frT 8 (by omega)
  have hfr := hE.fr
  unfold InBuf InRange at ha
  simp only at ha
  unfold stackBelow
  omega

theorem Entry.rb8 (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (m : Memory)
    (v : BitVec 64) (hR : RwN m (spv - 64#64 + BitVec.ofNat 64 8) 8) :
    readBytes (m.write64 (spv - 64#64 + BitVec.ofNat 64 8) v) st 512 = readBytes m st 512 := by
  have hlo := hE.lo
  have h48 := hE.h48
  exact readBytes_congr fun i hi => (Wrote.w64 (A := stackBelow stackLo spv) v
    (hE.frS 8 8 (by omega)) hR).rd _ (hE.stNs _ (inBuf_add64 (x := stBuf st)
      (by have := hE.stB; simp only [stBuf]; omega) (by simpa [stBuf] using hi)))

end

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1004254#64-0x1004264#64: `CRYPTO_poly1305_update(state, sp + 8, 8)` on `le64` of `x22`. -/
theorem lenA {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (X : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X 0x1004254#64) (mlen1 : Nat) (msg : Bytes)
    (hpoly : ∀ b, PolyHolds PRep st mlen1 (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T 0x1004268#64 →
      (∀ b, PolyHolds PRep st (mlen1 + 8) (T b)) →
      (∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
        PRep st (readBytes (T b).mem st 512) key (m ++ (msg ++ le64 adlen))) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hlo := hE.lo
  have h48 := hE.h48
  have hfr := hE.fr
  have hal : (spv - 64#64).toNat % 16 = 0 := by rw [hfr]; have := hE.al; omega
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have hS := hE.frS 8 8 (by omega)
  have hR : ∀ b, RwN (X b).mem (spv - 64#64 + BitVec.ofNat 64 8) 8 := fun b i hi =>
    isRw_of_kept (hM.perm b _) (hM.vm b _) (hE.stk b _ (hS i hi)).1
  -- add x1, sp, #8
  refine stepA 0x1004254#64 12884 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (spv - 64#64 + BitVec.ofNat 64 8), pc := 0x1004258#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hM.good hM.pc (ra _ (by decide) (by decide))
    (fun b => by
      rw [exec_addfromsp' _ _ _ (spv - 64#64 + BitVec.ofNat 64 8) rfl (by rw [hM.sp b]; try rfl),
        hM.pc b]
      try rfl) ?_
  -- mov x0, x20
  refine stepA 0x1004258#64 12888 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 st, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; rw [rd_ne _ _ _ _ (by decide)]; exact hM.x20 b)) ?_
  -- mov w2, #8
  refine stepA 0x100425c#64 12892 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0008#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0008#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str x22, [sp, #8]
  refine stepStrO 0x1004260#64 12896 .X64 (.gpr 22#5) 8#64 (spv - 64#64) 8 (fun _ => adlen)
    rfl rfl (by decide) (by decide) (by exact fun b => hM.good b) (fun _ => rfl)
    (ra _ (by decide) (by decide)) (fun b => hM.sp b) hal rfl (fun b => hR b)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write]
      exact hM.x22 b) ?_
  -- bl CRYPTO_poly1305_update
  refine upd_mid hP hE _ 0x1004264#64 12900 0x2038#64 ?_ rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (spv - 64#64 + BitVec.ofNat 64 8) 8 (le64 adlen)
    mlen1 msg (fun b => ?_) (fun b => ?_) (fun b => ?_) (by decide) ?_ (fun b a ha => ?_)
    (fun a ha => (hE.slot8 ha).2) (fun a h1 h2 => hE.stNs a h1 (hE.slot8 h2).1)
    (fun b => readBytes_write64 _ _ _) (fun b => ?_) (fun b key m h => ?_)
    (fun T hT hp hr => hcont T hT hp hr)
  · exact MidB.congr (hM.st8 hE adlen 0x1004264#64) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun b i h1 h2 => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
      (fun b => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · rw [hE.frT 8 (by omega)]; omega
  · have hsb := (hE.slot8 ha).1
    have hw := (Wrote.w64 (A := stackBelow stackLo spv) adlen hS (hR b)).isRw
      (isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.stk b a hsb).1)
    exact ⟨⟨_, hw.1, rfl⟩, hw.2⟩
  · obtain ⟨key, m, hl, hr⟩ := hpoly b
    refine ⟨key, m, hl, ?_⟩
    show PRep st (readBytes ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) adlen) st 512) key m
    rw [hE.rb8 _ _ (hR b)]; exact hr
  · show PRep st (readBytes ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) adlen) st 512) key _
    rw [hE.rb8 _ _ (hR b)]; exact hrel b key m h

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1004268#64-0x1004278#64: `CRYPTO_poly1305_update(state, sp + 8, 8)` on `le64` of `x21`. -/
theorem lenC {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (X : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X 0x1004268#64) (mlen1 : Nat) (msg : Bytes)
    (hpoly : ∀ b, PolyHolds PRep st mlen1 (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T 0x100427c#64 →
      (∀ b, PolyHolds PRep st (mlen1 + 8) (T b)) →
      (∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
        PRep st (readBytes (T b).mem st 512) key (m ++ (msg ++ le64 clen))) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hlo := hE.lo
  have h48 := hE.h48
  have hfr := hE.fr
  have hal : (spv - 64#64).toNat % 16 = 0 := by rw [hfr]; have := hE.al; omega
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have hS := hE.frS 8 8 (by omega)
  have hR : ∀ b, RwN (X b).mem (spv - 64#64 + BitVec.ofNat 64 8) 8 := fun b i hi =>
    isRw_of_kept (hM.perm b _) (hM.vm b _) (hE.stk b _ (hS i hi)).1
  -- add x1, sp, #8
  refine stepA 0x1004268#64 12904 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (spv - 64#64 + BitVec.ofNat 64 8), pc := 0x100426c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hM.good hM.pc (ra _ (by decide) (by decide))
    (fun b => by
      rw [exec_addfromsp' _ _ _ (spv - 64#64 + BitVec.ofNat 64 8) rfl (by rw [hM.sp b]; try rfl),
        hM.pc b]
      try rfl) ?_
  -- mov x0, x20
  refine stepA 0x100426c#64 12908 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 st, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; rw [rd_ne _ _ _ _ (by decide)]; exact hM.x20 b)) ?_
  -- mov w2, #8
  refine stepA 0x1004270#64 12912 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0008#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0008#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str x21, [sp, #8]
  refine stepStrO 0x1004274#64 12916 .X64 (.gpr 21#5) 8#64 (spv - 64#64) 8 (fun _ => clen)
    rfl rfl (by decide) (by decide) (by exact fun b => hM.good b) (fun _ => rfl)
    (ra _ (by decide) (by decide)) (fun b => hM.sp b) hal rfl (fun b => hR b)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write]
      exact hM.x21 b) ?_
  -- bl CRYPTO_poly1305_update
  refine upd_mid hP hE _ 0x1004278#64 12920 0x2024#64 ?_ rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (spv - 64#64 + BitVec.ofNat 64 8) 8 (le64 clen)
    mlen1 msg (fun b => ?_) (fun b => ?_) (fun b => ?_) (by decide) ?_ (fun b a ha => ?_)
    (fun a ha => (hE.slot8 ha).2) (fun a h1 h2 => hE.stNs a h1 (hE.slot8 h2).1)
    (fun b => readBytes_write64 _ _ _) (fun b => ?_) (fun b key m h => ?_)
    (fun T hT hp hr => hcont T hT hp hr)
  · exact MidB.congr (hM.st8 hE clen 0x1004278#64) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun b i h1 h2 => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
      (fun b => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · rw [hE.frT 8 (by omega)]; omega
  · have hsb := (hE.slot8 ha).1
    have hw := (Wrote.w64 (A := stackBelow stackLo spv) clen hS (hR b)).isRw
      (isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.stk b a hsb).1)
    exact ⟨⟨_, hw.1, rfl⟩, hw.2⟩
  · obtain ⟨key, m, hl, hr⟩ := hpoly b
    refine ⟨key, m, hl, ?_⟩
    show PRep st (readBytes ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) clen) st 512) key m
    rw [hE.rb8 _ _ (hR b)]; exact hr
  · show PRep st (readBytes ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) clen) st 512) key _
    rw [hE.rb8 _ _ (hR b)]; exact hrel b key m h


attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1004288-0x1004298: the restores and `ret`. -/
theorem epi {PRep : PolyRep} {c31 : Prop} {stackLo spv st tag ret clen adlen : BitVec 64}
    {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (Y : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U Y 0x1004288#64)
    (htag : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      readBytes (Y b).mem tag 16 = Poly1305Boringssl.poly1305Mac (m ++ tailMsg clen adlen) key)
    (hcont : ∀ T, Exit PRep c31 stackLo spv st tag ret clen adlen U T → Reach k s₀ T Q) :
    Reach k s₀ Y Q := by
  have hlo := hE.lo
  have h48 := hE.h48
  have hfr := hE.fr
  have hal : (spv - 64#64).toNat % 16 = 0 := by rw [hfr]; have := hE.al; omega
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have rwS : ∀ b (o : Nat), o + 8 ≤ 64 → RwN (Y b).mem (spv - 64#64 + BitVec.ofNat 64 o) 8 :=
    fun b o h i hi => isRw_of_kept (hM.perm b _) (hM.vm b _) (hE.stk b _ (hE.frS o 8 h i hi)).1
  -- ldp x20, x19, [sp, #48]
  refine stepLdpO 0x1004288#64 12936 20#5 19#5 0x30#64 (spv - 64#64) 48
    (fun b => (U b).regs.read 20#5) (fun b => (U b).regs.read 19#5) rfl rfl (by decide) (by decide)
    rfl rfl hM.good hM.pc (ra _ (by decide) (by decide)) hM.sp hal rfl
    (fun b => rwS b 48 (by omega)) (fun b => rwS b 56 (by omega)) hM.s48 hM.s56 ?_
  -- ldp x22, x21, [sp, #32]
  refine stepLdpO 0x100428c#64 12940 22#5 21#5 0x20#64 (spv - 64#64) 32
    (fun b => (U b).regs.read 22#5) (fun b => (U b).regs.read 21#5) rfl rfl (by decide) (by decide)
    rfl rfl (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => hM.sp b) hal rfl
    (fun b => rwS b 32 (by omega)) (fun b => rwS b 40 (by omega)) (fun b => hM.s32 b)
    (fun b => hM.s40 b) ?_
  -- ldp x29, x30, [sp, #16]
  refine stepLdpO 0x1004290#64 12944 29#5 30#5 0x10#64 (spv - 64#64) 16
    (fun b => (U b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide)
    rfl rfl (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => hM.sp b) hal rfl
    (fun b => rwS b 16 (by omega)) (fun b => rwS b 24 (by omega)) (fun b => hM.s16 b)
    (fun b => hM.s24 b) ?_
  -- add sp, sp, #0x40
  have spfix : spv - 64#64 + (0x040#12).zeroExtend 64 = spv := by
    rw [show (0x040#12).zeroExtend 64 = 64#64 by decide, BitVec.sub_add_cancel]
  refine stepA 0x1004294#64 12948 (.addSubImm .W64 .ADD .sp .sp 0x040#12 false)
    (fun _ t => { t with sp := spv, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => by rw [exec_addsp]; dsimp only; rw [hM.sp b, spfix]) ?_
    (hspf := fun b _ => by show spv.toNat ≤ _; exact Nat.le_of_lt (hE.below b))
  -- ret
  refine stepA 0x1004298#64 12952 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_ret _) ?_
  refine hcont _ ⟨by exact fun b => hM.good b, fun b => hM.il b, fun b => hM.env b,
    fun b => by dsimp only; rw [rd_same], fun _ => rfl, fun b i h1 h2 => ?_, fun b => hM.v8 b,
    fun b => hM.mem b, fun b => hM.perm b, fun b => hM.vm b, fun b => hM.os b, fun b => hM.tp b,
    fun b => (hM.good b).2.2.trans (hE.good b).2.2.symm,
    ⟨hM.agree.perm, hM.agree.vm, hM.agree.os, hM.agree.tp, hM.agree.fpsr, hM.agree.excl,
      fun c => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn]
        exact hM.agree.x31 c⟩, fun b key m h => htag b key m h⟩
  dsimp only
  have e : ∀ j : BitVec 5, i.toNat = j.toNat → i = j := fun j h => BitVec.eq_of_toNat_eq h
  by_cases a30 : i.toNat = 30
  · rw [e 30#5 a30, rd_same]; exact (hE.x30 b).symm
  by_cases a29 : i.toNat = 29
  · rw [e 29#5 a29]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  by_cases a21 : i.toNat = 21
  · rw [e 21#5 a21]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  by_cases a22 : i.toNat = 22
  · rw [e 22#5 a22]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  by_cases a19 : i.toNat = 19
  · rw [e 19#5 a19]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  by_cases a20 : i.toNat = 20
  · rw [e 20#5 a20]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn]
  exact hM.hi b i (by omega) (by omega)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x100427c-0x1004298: `CRYPTO_poly1305_finish(state, tag)`, then `epi`. -/
theorem fin {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (X : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X 0x100427c#64) (mlen1 : Nat)
    (hpoly : ∀ b, PolyHolds PRep st mlen1 (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ tailMsg clen adlen))
    (hcont : ∀ T, Exit PRep c31 stackLo spv st tag ret clen adlen U T → Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  -- mov x0, x20
  refine stepA 0x100427c#64 12924 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 st, pc := 0x1004280#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hM.good hM.pc (ra _ (by decide) (by decide))
    (fun b => by rw [exec_movr' _ _ _ _ rfl rfl (hM.x20 b), hM.pc b]; try rfl) ?_
  -- mov x1, x19
  refine stepA 0x1004280#64 12928 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 tag, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; rw [rd_ne _ _ _ _ (by decide)]; exact hM.x19 b)) ?_
  -- bl CRYPTO_poly1305_finish
  refine fin_mid hP hE _ 0x1004284#64 12932 0x2308#64 ?_ rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) mlen1 (tailMsg clen adlen)
    (fun b => ?_) (fun b => ?_) (fun b => hpoly b) (fun b key m h => hrel b key m h)
    (fun T hT htag => epi hE T hT htag hcont)
  · exact MidB.congr hM (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun b i h1 h2 => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
      (fun b => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

/-- 0x1004254-0x1004298, after the padding (`msg`, the zero bytes `padLen clen`). -/
theorem tail {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (X : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X 0x1004254#64) (mlen1 : Nat) (msg : Bytes)
    (hmsg : msg = List.replicate (padLen clen) 0#8)
    (hpoly : ∀ b, PolyHolds PRep st mlen1 (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T, Exit PRep c31 stackLo spv st tag ret clen adlen U T → Reach k s₀ T Q) :
    Reach k s₀ X Q :=
  lenA hP hE X hM mlen1 msg hpoly hrel fun T hT hp hr =>
    lenC hP hE T hT (mlen1 + 8) (msg ++ le64 adlen) hp hr fun T' hT' hp' hr' =>
      fin hP hE T' hT' (mlen1 + 8 + 8) hp' (fun b key m h => by
        have := hr' b key m h
        rw [hmsg] at this
        exact this) hcont


attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- **One lockstep call of `calc_tag_post`** (0x1004210-0x1004298): from `Entry` the two runs
reach `Exit`, the tag the Poly1305 tag of the state's message followed by `tailMsg clen adlen`. -/
theorem calc_tag {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} (U : Bool → State)
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (hcont : ∀ T, Exit PRep c31 stackLo spv st tag ret clen adlen U T → Reach k s₀ T Q) :
    Reach k s₀ U Q := by
  refine pro hE fun X hM hps hx8 hrb => ?_
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have hpoly : ∀ b, PolyHolds PRep st mlen (X b) := fun b => by
    obtain ⟨key, m, hl, hr⟩ := hE.poly b
    exact ⟨key, m, hl, by rw [hrb b]; exact hr⟩
  have hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ []) := fun b key m h => by
    rw [List.append_nil, hrb b]; exact h
  by_cases hz : clen &&& 0xf#64 = 0#64
  · -- b.eq taken: no padding
    refine stepA 0x1004238#64 12856 (.bCond .EQ 0x1c#64) (fun _ t => { t with pc := 0x1004254#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hM.good hM.pc (ra _ (by decide) (by decide))
      (fun b => by
        rw [exec_bcond_t _ _ _ (by rw [hps b, cond_eq_ands]; simp [hz]), hM.pc b]; try rfl) ?_
    exact tail hP hE _ (MidB.congr hM (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ => rfl)) mlen [] (by rw [padLen_zero hz]; rfl) hpoly hrel hcont
  -- b.eq not taken
  refine stepA 0x1004238#64 12856 (.bCond .EQ 0x1c#64) (fun _ t => { t with pc := 0x100423c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hM.good hM.pc (ra _ (by decide) (by decide))
    (fun b => by
      rw [exec_bcond_f _ _ _ (by rw [hps b, cond_eq_ands]; simp [hz]), hM.pc b]; try rfl) ?_
  -- mov w9, #0x10
  refine stepA 0x100423c#64 12860 (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0010#16 0)
    (fun _ t => { t with regs := t.regs.write 9#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movz32 _ _ _ rfl) ?_
  -- nop
  refine stepA 0x1004240#64 12864 .nop (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_nop _) ?_
  -- adr x1, 0x10003c0
  refine stepA 0x1004244#64 12868 (.adr false (.gpr 1#5) 0xffffffffffffc17c#64)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.pc + 0xffffffffffffc17c#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_adr _ _ _ rfl) ?_
  -- sub x2, x9, x8
  refine stepA 0x1004248#64 12872 (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 9#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 9#5 - t.regs.read 8#5),
                         pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_subr _ _ _ _ rfl rfl rfl) ?_
  -- mov x0, x20
  refine stepA 0x100424c#64 12876 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 st, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hM.x20 b)) ?_
  -- bl CRYPTO_poly1305_update(state, pad, padLen)
  have hpl := padLen_le clen
  refine upd_mid hP hE _ 0x1004250#64 12880 0x204c#64 ?_ rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) 0x10003c0#64 (padLen clen)
    (List.replicate (padLen clen) 0#8) mlen [] (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (by omega) (by simp only [BitVec.toNat_ofNat]; omega)
    (fun b a ha => ?_)
    (fun a ha hsb => (hE.stk false a (hE.sbFr hsb)).2 (inBuf_pad hpl ha))
    (fun a h1 h2 => hE.stNi a h1 (inBuf_pad hpl h2))
    (fun b => pad_rb _ (hM.il b) _ hpl) (fun b => hpoly b) (fun b key m h => hrel b key m h)
    (fun T hT hp hr => tail hP hE T hT (mlen + padLen clen) ([] ++ List.replicate (padLen clen) 0#8)
      rfl hp hr hcont)
  · exact MidB.congr hM (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun b i h1 h2 => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
      (fun b => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte, BitVec.reduceAdd]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hx8 b]; exact pad_sub hz
  · obtain ⟨i, hi, rfl⟩ := inBuf_pad_eq ha
    exact (pad_bytes _ (hM.il b) i (by omega)).2

end Q791.CalcTag
end

section
-- module Solutions.Q853S.Q791.GSealBase
/-!
# q791 generic seal framework: the static `chacha20_poly1305_sealv` from its own entry

Both seal methods (`aead_chacha20_poly1305_sealv` at 0x1003b04 and
`aead_xchacha20_poly1305_sealv` at 0x1004878) call the same static `chacha20_poly1305_sealv`
(0x1003b64). The ChaCha20 slices are written from the ChaCha20 method's entry; here the static's
paths are stated ONCE from the static's entry `T`, generic in the caller's frame:

* `s` — the method's entry pair (kept for `ApiPre`, `GW`, the secrets and the final `apiSecOut`);
* `T` — the static's entry pair (pc 0x1003b64), `b2` its frame base (`(T b).sp = b2 + 96`),
  `fs` the distance from `b2` to the method's entry `sp` (144 for ChaCha20, 272 for XChaCha20);
* `K` (`x0`), `N` (`x6`), `nl` (`x7`): the key pointer, the nonce pointer and the nonce length
  the static is given; `R` (`x30`): its return address.

`StaticPre` is what holds at `T`; `StaticOut … ok w V` is what holds at the static's return `R`
(continuation-passing: a static path proves `Reach k s T Q` from
`∀ w V, StaticOut … ok w V → Reach k s V Q`). `StaticOut` carries the method's final obligations
in a form independent of the wrapper's epilogue: `post` gives `ApiPost`/`ObjKept`/`EnvKept` for any
state that agrees with `V` in memory, OS state and thread pointer and returns from the method
(`AbiReturn`), `low` the low equivalence at the method's output secrets with `x1`–`x30` secret
(the wrapper restores `x19`–`x30` from its frame), `top` the wrapper's frame `[T.sp, s.sp)`
untouched.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}
  {prog : Program}

theorem StaticPre.h48 (G : StaticPre HInv EInv env p s T b2 fs K N R nl) :
    b2.toNat + fs ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstkok, -⟩ :=
    G.api false
  have h1 := hstkok.2.1
  have e := G.sp0 false
  have := G.fs2
  have hb : b2.toNat + fs < 2 ^ 64 ∨ 2 ^ 64 ≤ b2.toNat + fs := by omega
  rcases hb with hb | hb
  · rw [e, toNat_add_of _ _ hb] at h1; exact h1
  · exfalso
    have := G.lo
    have : (s false).sp.toNat = (b2.toNat + fs) % 2 ^ 64 := by
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := fs) (by omega)]
    have := b2.isLt
    have := hstkok.1
    simp only [glueSealShape, glueStackNeed] at this
    omega

theorem StaticPre.spn (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) :
    (s b).sp.toNat = b2.toNat + fs := by
  have := G.h48; rw [G.sp0 b, toNat_add_of _ _ (by omega)]

theorem StaticPre.tspn (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) :
    (T b).sp.toNat = b2.toNat + 96 := by
  have := G.h48; have := G.fs1; rw [G.sp b, toNat_add_of _ _ (by omega)]

/-- The stack below the method's entry `sp`, at the static's entry: writable, off the image, in
`others`. -/
theorem StaticPre.stk (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) {a : BitVec 64}
    (ha : stackBelow p.stackLo (s b).sp a) :
    IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstkok, hstk⟩ :=
    G.api b
  exact ⟨(G.mem b).isRw (hstkok.2.2 a ha).1, (hstkok.2.2 a ha).2, hstk a ha⟩

/-- The static's own region (below its entry `sp`) lies in the method's. -/
theorem StaticPre.below (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) :
    stackBelow p.stackLo (s b).sp a := by
  have := G.h48; have := G.fs1
  unfold stackBelow at ha ⊢
  rw [toNat_add_of _ _ (by omega)] at ha
  rw [G.spn b]; omega

end

end Q791.GSeal
end

section
-- module Solutions.Q853S.Q791.GSealErrPre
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

A copy of `Q789.SealErr.prologue`'s second half and of `Q789.SealErr.branches`, relative to the
static's entry pair `T` (the frame slots hold `T`'s registers).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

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

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem gprologue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good T) (hil : ∀ b, ImageLoaded (T b))
    (hpc : ∀ b, (T b).pc = 0x1003b64#64) (hsp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 128 < 2 ^ 64)
    (hspo : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (T b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → ¬ InImage a)
    (h112 : ∀ b, RwN (T b).mem (b2 + BitVec.ofNat 64 112) 8)
    (htl : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 tl)
    (hcont : ∀ V : Bool → State, GMid0 T lo b2 tl V → Reach k s V Q) :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 96 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 96 o n h hlo (by omega) (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 96 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 96)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 96 o 8 h hlo (by omega)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 96 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have w3 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem (T b).mem :=
    fun b => Wrote.refl _ _
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun b => (T b).regs.read 29#5) (fun b => (T b).regs.read 30#5)
    rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) hsp (fun b => by
      show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hsp b]; exact al 96 rfl (by omega))
    (fun b => by rw [e0]; exact rw' b 0 8 (by omega))
    (fun b => by rw [e0, nf8]; exact rw' b 8 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 ((T b).regs.read 29#5) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 ((T b).regs.read 30#5) (ins 8 (by omega)) (rw' b 8 8 (by omega))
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
    (b2 + BitVec.ofNat 64 16) (fun b => (T b).regs.read 28#5) (fun b => (T b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((T b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((T b).regs.read 27#5) (ins (16 + 8) (by omega))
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
    (b2 + BitVec.ofNat 64 32) (fun b => (T b).regs.read 26#5) (fun b => (T b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((T b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((T b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (T b).regs.read 24#5) (fun b => (T b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((T b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((T b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (T b).regs.read 22#5) (fun b => (T b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((T b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((T b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (T b).regs.read 20#5) (fun b => (T b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((T b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((T b).regs.read 19#5) (ins (80 + 8) (by omega))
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
      have := hspo b; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (h112 b))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64]
    exact htl b
  refine hcont _ ⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i hi
    have n : ∀ j : BitVec 5, 7 < j.toNat → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 25#5 (by decide), n 29#5 (by decide), n 9#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.GSeal
end

section
-- module Solutions.Q853S.Q791.GSealErr
/-!
# q791 generic seal: the static's first two error paths, from its entry to its return

`gseal_err_tag`: from `StaticPre` at the static's entry, when `max_out_tag_len < tag_len` or
`nonce_len ≠ 12` (the latter never happens for XChaCha20, whose wrapper passes 12), both runs run
the static's prologue (`gprologue`), take the same branch (`gbranches`), call `ERR_put_error` and
return through the static's epilogue (`gput_out`), reaching `StaticOut … false`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}

/-- Bytes of the caller's frame between the static's frame and the method's entry `sp` are
writable at the static's entry. -/
theorem StaticPre.rwTop (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    (o n : Nat) (h : o + n ≤ fs) : RwN (T b).mem (b2 + BitVec.ofNat 64 o) n := by
  have := G.h48; have := G.lo
  exact rwN_frame p.stackLo b2 fs o n h (by omega) (by omega)
    (fun a ha => (G.stk b (by rw [G.sp0 b]; exact ha)).1)

theorem StaticPre.rwLow (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) :
    IsRw (T b).mem a := (G.stk b (G.below b ha)).1

theorem StaticPre.offImage (G : StaticPre HInv EInv env p s T b2 fs K N R nl)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) : ¬ InImage a :=
  (G.stk false (G.below false ha)).2.1

end

end Q791.GSeal
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Call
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

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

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

/-- `sp3 < b2 + fs`; the stack below `sp3` lies below the method's entry `sp`. -/
theorem GHyp.sb (H : GHyp p s b2 fs) {a : BitVec 64} (ha : stackBelow p.stackLo (sp3 b2) a) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold stackBelow at ha ⊢
  rw [toNat_add_of _ _ (by omega)]
  omega

/-- A byte not below `b2 + fs` (a caller buffer) is outside `[b2, b2 + fs)`. -/
theorem GHyp.nR (H : GHyp p s b2 fs) {a : BitVec 64}
    (ha : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a) : ¬ InRange b2 fs a := by
  intro hr
  have := H.lo
  have := H.h48
  apply ha
  unfold InRange at hr
  unfold stackBelow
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

theorem GGen.regUpd {T : Bool → State}
    (h : GGen p s Te b2 fs T) (R : Bool → RegFile) (ps : Bool → PState) (f : Bool → BitVec 64)
    (h31 : ∀ b, (R b).read 31 = (T b).regs.read 31)
    (h29 : ∀ b, (R b).read 29#5 = (T b).regs.read 29#5)
    (h25 : ∀ b, (R b).read 25#5 = (T b).regs.read 25#5) :
    GGen p s Te b2 fs (fun b => { T b with regs := R b, pstate := ps b, pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl,
    fun hh => by show (R false).read 31 = (R true).read 31; rw [h31, h31]; exact h.x31 hh,
    h.slot, h.top, fun b => (h29 b).trans (h.x29 b), fun b => (h25 b).trans (h.x25 b)⟩

theorem GGen.pcUpd {T : Bool → State}
    (h : GGen p s Te b2 fs T) (f : Bool → BitVec 64) :
    GGen p s Te b2 fs (fun b => { T b with pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl, h.x31, h.slot, h.top, h.x29, h.x25⟩

end

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Branch
/-!
# q791 generic seal, assembly-kernel path: from the checks to the key load (0x1003c7c)

Generic copy of `SealAsm1.branchK`, from the state `V` after the static's prologue
(`GSeal.gprologue`, `GMid0`): the argument registers are the static entry `Te`'s. Also
`ggen_key`: the state at the key load as a `GGen` state.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal


/-- The state at the key load, as a `GGen` state. -/
theorem ggen_key {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s Te : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}
    (G : StaticPre HInv EInv env p s Te b2 fs K N R nl) (H : GHyp p s b2 fs) {V W : Bool → State}
    (hm : GMid0 Te p.stackLo b2 p.tagLen V) (hk : AtKey p b2 V W) : GGen p s Te b2 fs W := by
  have fr := hm.fr
  have h48 := H.h48
  have hfs1 := H.fs1
  have hl := G.low
  obtain ⟨lreg, -, -, -, -, -, -, -, -, -, lfpsr, -, lexcl, -, -⟩ := hl
  have wVW : ∀ b, Wrote (GGA p s b2 fs b) (V b).mem (W b).mem := fun b => by
    rw [hk.mem b]
    refine ((Wrote.refl _ _).then64 _ (H.inA b 96 8 (by omega))
      ((fr.mem b).rwN ((G.mem b).rwN (H.rwS b 96 8 (by omega))))).then64 _ ?_ ?_
    · rw [nf8]; exact H.inA b 104 8 (by omega)
    · rw [nf8]; exact (fr.mem b).rwN ((G.mem b).rwN (H.rwS b 104 8 (by omega)))
  have rk : ∀ b (i : BitVec 5), 19 ≤ i.toNat ∨ i.toNat ≤ 7 ∨ 24 ≤ i.toNat →
      i ≠ 19#5 → i ≠ 20#5 → i ≠ 22#5 → i ≠ 23#5 → (W b).regs.read i = (V b).regs.read i := by
    intro b i h h19 h20 h22 h23
    refine hk.regs b i ?_ ?_ ?_ ?_ h19 h20 h22 h23 <;> rintro rfl <;> simp at h
  refine ⟨fun b => ⟨code_wrote (code_of_loaded (fr.il b)) (wVW b) (fun x hx => H.gwI b x hx.1),
      (hk.st b).trans (fr.good b).2.1, (hk.dit b).trans (fr.good b).2.2⟩,
    fun b => imageLoaded_wrote (fr.il b) (wVW b) (fun x hx => H.gwI b x hx.1),
    fun b => (hk.sp b).trans (fr.sp b),
    fun b => ((Wrote.mono (G.mem b) fun a h => Or.inl h).trans
      (Wrote.mono (fr.mem b) fun a h => Or.inl (G.below b h))).trans
      (Wrote.mono (wVW b) fun a h => h.1),
    fun b => (hk.os b).trans ((fr.os b).trans (G.os b)),
    fun b => (hk.tp b).trans ((fr.tp b).trans (G.tp b)),
    fun b i h1 h2 => by rw [hk.vregs b, fr.vregs b]; exact G.v8 b i h1 h2,
    by rw [hk.fpsr, hk.fpsr, fr.fpsr, fr.fpsr]; exact lfpsr,
    by rw [hk.excl, hk.excl, fr.excl, fr.excl]; exact lexcl,
    fun h => ?_,
    fun b => gslots_congr (fr.slot b) (by omega) (fun a ha => (wVW b).rd a (fun h => h.2 (H.in96 ha))),
    fun b a h1 h2 => ?_, fun b => ?_, fun b => ?_⟩
  · show (W false).regs.read 31#5 = (W true).regs.read 31#5
    rw [rk false _ (by decide) (by decide) (by decide) (by decide) (by decide),
      rk true _ (by decide) (by decide) (by decide) (by decide) (by decide), fr.x31, fr.x31]
    exact lreg 31 (by
      rintro (h' | h')
      · exact h h'
      · exact absurd h'.2 (by decide))
  · have nb : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
      unfold stackBelow; unfold InRange at h1 h2; rw [toNat_add_of _ _ (by omega)]; omega
    exact ((wVW b).rd a (fun h => h.2 h1)).trans ((fr.mem b).rd a nb)
  · rw [rk b _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact fr.x29 b
  · rw [rk b _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact fr.x25 b

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Tail
/-!
# q791 generic seal, assembly-kernel path: the tag copy, `*out_tag_len`, the static's epilogue
(0x10041d4 → `ret` 0x1003c44)

Generic copy of `SealAsm1Tail` (`fin0`, `tailSeg`), and `gepilogue1`: `GSeal.gepilogue` from
0x1003c28 (no `mov w0, wzr`), keeping `x0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- The static's epilogue from 0x1003c28 to `ret`, keeping `x0`. -/
theorem gepilogue1 {k : State → State} (s T P : Bool → State) (lo b2 : BitVec 64)
    (Q : (Bool → State) → Prop)
    (hgP : Good P) (hpcP : ∀ b, (P b).pc = 0x1003c28#64)
    (hx29 : ∀ b, (P b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, GSlots (T b) b2 (P b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (P b).mem a)
    (hspT : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hspo : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 128 < 2 ^ 64)
    (hcont : ∀ V, GFin1 T P V → Reach k s V Q) :
    Reach k s P Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 96 → RwN (P b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 96 o n h hlo (by omega) (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 96 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 96 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [toNat_add_of _ _ (by omega)]; have := hspo b; omega
  -- mov sp, x29
  refine stepA 0x1003c28#64 11304 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP hpcP (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl, hx29 b]
  refine stepLdp_q853s 0x1003c2c#64 11308 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (T b).regs.read 20#5) (fun b => (T b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP
    (fun b => by show (P b).pc + 4#64 = _; rw [hpcP b]; rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp_q853s 0x1003c30#64 11312 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (T b).regs.read 22#5) (fun b => (T b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp_q853s 0x1003c34#64 11316 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (T b).regs.read 24#5) (fun b => (T b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp_q853s 0x1003c38#64 11320 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (T b).regs.read 26#5) (fun b => (T b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp_q853s 0x1003c3c#64 11324 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (T b).regs.read 28#5) (fun b => (T b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1003c40#64 11328 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun b => (T b).regs.read 29#5) (fun b => (T b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x1003c44#64 11332 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  refine hcont _ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun b => (hspT b).symm, ?_, ?_, ?_, ?_⟩
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gfin0 {k : State → State} (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (Q : (Bool → State) → Prop) (Z : Bool → State) (H : GHyp p s b2 fs)
    (hG : GGen p s Te b2 fs Z) (hpc : ∀ b, (Z b).pc = 0x10041f8#64)
    (hx8 : ∀ b, (Z b).regs.read 8#5 = p.cell)
    (hcA : ∀ b, InSet (GGA p s b2 fs b) p.cell 8) (hcR : ∀ b, RwN (s b).mem p.cell 8)
    (hcont : ∀ E, GEndSt p s Te b2 fs E → Reach k s E Q) :
    Reach k s Z Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  -- mov w0, #1
  refine stepA 0x10041f8#64 12792 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str x25, [x8]
  refine stepStr 0x10041fc#64 12796 .X64 (.gpr 25#5) (.Offset (.gpr 8#5) 0#64) p.cell
    (fun _ => BitVec.ofNat 64 p.tagLen)
    rfl rfl (by decide) (by decide) hG.good
    (fun b => by show (Z b).pc + 4#64 = _; rw [hpc b]; rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (hG.mem b).rwN (hcR b)) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    show (((Z b).regs.write 0#5 _).read 8#5 + 0#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), hx8 b, BitVec.add_zero]
  · simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte]
    show ((Z b).regs.write 0#5 _).read 25#5 = _
    rw [rd_ne _ _ _ _ (by decide), hG.x25 b]
  have w : ∀ b, Wrote (GGA p s b2 fs b) (Z b).mem
      ((Z b).mem.writeSized .X64 p.cell (BitVec.ofNat 64 p.tagLen)) := fun b =>
    (Wrote.refl _ _).then64 _ (hcA b) ((hG.mem b).rwN (hcR b))
  -- b 0x1003c28
  refine stepA 0x1004200#64 12800 (.b 0xfffffffffffffa28#64)
    (fun _ t => { t with pc := t.pc + 0xfffffffffffffa28#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote (hG.good b).1 (w b) (fun x hx => H.gwI b x hx.1), (hG.good b).2.1,
      (hG.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_b _ _) ?_
  refine reach_norm (fun b => { Z b with
    regs := (Z b).regs.write 0#5 ((0x0001#16).zeroExtend 64),
    mem := (Z b).mem.writeSized .X64 p.cell (BitVec.ofNat 64 p.tagLen),
    pc := 0x10041fc#64 + 4#64 + 0xfffffffffffffa28#64 }) (fun b => rfl) ?_
  have epc : (0x10041fc#64 + 4#64 + 0xfffffffffffffa28#64 : BitVec 64) = 0x1003c28#64 := by decide
  refine hcont _ ⟨GGen.ofWrote H hG w (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun b => ?_) (fun b => ?_)
    (fun b => ?_), fun b => epc, fun b => ?_, fun b => ⟨(Z b).mem, hG.mem b, rfl⟩⟩
  all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals rfl

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gtailSeg {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (Q : (Bool → State) → Prop) (T : Bool → State) (H : GHyp p s b2 fs)
    (hB : GAtB p s Te b2 fs T) (hok : p.tagLen ≤ p.tag.2) (htl16 : p.tagLen ≤ 16)
    (htb : p.tag.1.toNat + p.tag.2 ≤ 2 ^ 48)
    (htR : ∀ b a, InBuf p.tag a → IsRw (s b).mem a)
    (htS : ∀ a, InBuf p.tag a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a)
    (htG : ∀ b a, InBuf p.tag a → GW p (glueSealShape p) (s b) a)
    (hcA : ∀ b, InSet (GGA p s b2 fs b) p.cell 8) (hcR : ∀ b, RwN (s b).mem p.cell 8)
    (hcont : ∀ E, GEndSt p s Te b2 fs E → Reach k s E Q) :
    Reach k s T Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hB.gen
  have spal : ∀ b, (T b).spAligned = true := fun b => by
    show ((T b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  have rwT : ∀ b (o n : Nat), o + n ≤ 688 → RwN (T b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  -- ldp x8, x0, [sp, #0x60]
  refine stepLdp_q853s 0x10041d4#64 12756 8#5 0#5 (.Offset .sp 0x60#64) (sp3 b2 + BitVec.ofNat 64 96)
    (fun _ => p.cell) (fun _ => p.tag.1)
    rfl rfl (by decide) (by decide) rfl rfl hG.good hB.pc (hne _ (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwT b 96 8 (by omega)) (fun b => by rw [nf8]; exact rwT b 104 8 (by omega))
    (fun b => (hB.loc b).o96) (fun b => by rw [nf8]; exact (hB.loc b).o104) ?_
  · show ((T b).sp + 0x60#64, none) = _
    rw [hG.sp b]
  -- cmp x25, #0x11
  refine stepA 0x10041d8#64 12760 (.addSubImm .W64 .SUBS .xzr (.gpr 25#5) 0x011#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 25#5) (~~~((0x011#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  have hR25 : ∀ b, (((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5
      = BitVec.ofNat 64 p.tagLen := fun b => by
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hG.x25 b]
  -- b.cs not taken
  refine stepA 0x10041dc#64 12764 (.bCond .CS 0x30#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bcond_f _ _ _ ?_) ?_
  · show ConditionHolds .CS (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read
      25#5) (~~~((0x011#12).zeroExtend 64)) true).snd = false
    rw [hR25 b, show (0x011#12).zeroExtend 64 = BitVec.ofNat 64 17 from rfl,
      cond_cs _ _ (by omega) (by decide), decide_eq_false (by omega)]
  refine reach_norm (fun b => { T b with
    regs := ((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1,
    pstate := (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)
      (~~~((0x011#12).zeroExtend 64)) true).snd,
    pc := 0x10041d4#64 + 4#64 + 4#64 + 4#64 }) (fun b => rfl) ?_
  have hGR := hG.regUpd (fun b => ((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1)
    (fun b => (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)
      (~~~((0x011#12).zeroExtend 64)) true).snd) (fun _ => 0x10041d4#64 + 4#64 + 4#64 + 4#64)
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  by_cases h0 : p.tagLen = 0
  · -- cbz x25 taken
    refine stepA 0x10041e0#64 12768 (.cbz .W64 false (.gpr 25#5) 0x18#64)
      (fun _ t => { t with pc := t.pc + 0x18#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_cbz_z _ _ _ rfl (by show _ = _; rw [hR25 b, h0])) ?_
    exact gfin0 p s Te b2 fs Q _ H (hGR.pcUpd _) (fun _ => rfl)
      (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte]) hcA hcR hcont
  -- cbz x25 not taken
  refine stepA 0x10041e0#64 12768 (.cbz .W64 false (.gpr 25#5) 0x18#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_cbz_nz _ _ _ rfl (by
      show _ ≠ _; rw [hR25 b]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact h0 this)) ?_
  -- add x1, sp, #0x270
  refine stepA 0x10041e4#64 12772 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x270#12 false)
    (fun _ t => { t with
      regs := t.regs.write 1#5 (t.sp + (0x270#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- mov x2, x25
  refine stepA 0x10041e8#64 12776 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 25#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 25#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x19, x8
  refine stepA 0x10041ec#64 12780 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 8#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 8#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- bl memmove
  refine stepA 0x10041f0#64 12784 (.bl 0x9714#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x9714#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { T b with
    regs := (((((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).write 1#5
      ((T b).sp + (0x270#12).zeroExtend 64)).write 2#5
      ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)).write 19#5 p.cell).write 30#5
      0x10041f4#64),
    pstate := (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)
      (~~~((0x011#12).zeroExtend 64)) true).snd,
    pc := memmoveAddr }) (fun b => rfl) ?_
  have hGU := hG.regUpd (fun b => (((((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).write 1#5
      ((T b).sp + (0x270#12).zeroExtend 64)).write 2#5
      ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)).write 19#5 p.cell).write 30#5
      0x10041f4#64))
    (fun b => (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)
      (~~~((0x011#12).zeroExtend 64)) true).snd) (fun _ => memmoveAddr)
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  have hsb : ∀ a, stackBelow p.stackLo (sp3 b2) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := fun a ha => H.sb ha
  have htin : ∀ a, InBuf (p.tag.1, p.tagLen) a → InBuf p.tag a := fun a ha => by
    unfold InBuf InRange at ha ⊢; dsimp only at ha ⊢; omega
  have e624 : (0x270#12).zeroExtend 64 = BitVec.ofNat 64 624 := rfl
  refine greach_leaf (ChachaPolyCt.memOk k hk).memmove
    ⟨callSec p pr3 (fun _ => False), p.stackLo, ⟨p.tag.1, sp3 b2 + BitVec.ofNat 64 624, p.tagLen⟩⟩
    H hGU (fun _ => rfl) 0x10041f4#64 (fun b => ?_) (by decide) (by decide) rfl (fun b => ?_) ?_
    (fun h h' => ?_) ?_ (fun T' hGT hpcT hpost => ?_)
  · simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [copyShape]; omega)⟩, by simp [copyShape],
      by simp [copyShape], by simp [copyShape], fun i hi h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by show p.tagLen ≤ 2 ^ 63; omega⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [copyShape] at hi; omega
      rcases this with rfl | rfl | rfl
      · show _ = p.tag.1
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · show _ = sp3 b2 + BitVec.ofNat 64 624
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hG.sp b, e624]
      · show _ = len64 p.tagLen
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hR25 b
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
      · refine ⟨by show p.tagLen < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 624).toNat + p.tagLen ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
      · exact ⟨by show p.tagLen < 2 ^ 64; omega, by show p.tag.1.toNat + p.tagLen ≤ 2 ^ 64; omega⟩
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (show 624 + p.tagLen ≤ 688 by omega) ha
      exact isReadable_of_isRw (rwT b 624 p.tagLen (by omega) i hi)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      exact (hG.mem b).isRw (htR b a (htin a ha))
    · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro x (rfl | rfl) a ha h'
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (show 624 + p.tagLen ≤ 688 by omega) ha
        exact H.nsb (by omega) ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩
      · exact htS a (htin a ha)
          (hsb a ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha hf
      exact H.gwI b a (htG b a (htin a ha)) (frozen_image hf)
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
      · rw [hG.x25, hG.x25]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · exact h (by simpa [copySecOut, Secrets.afterCall, Secrets.minusMem, callSec] using h')
  · rintro b c ⟨x, hx, hc⟩
    simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    refine ⟨htG b c (htin c hc), fun hr => htS c (htin c hc) ?_⟩
    unfold InRange at hr; unfold stackBelow; rw [toNat_add_of _ _ (by omega)]; omega
  · -- mov x8, x19
    refine stepA 0x10041f4#64 12788 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 19#5) .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 (t.regs.read 19#5), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGT.good hpcT (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
    refine gfin0 p s Te b2 fs Q _ H (hGT.regUpd _ (fun b => (T' b).pstate) _ (fun b => ?_) (fun b => ?_)
      (fun b => ?_)) (fun b => by show (T' b).pc + 4#64 = _; rw [hpcT b]; rfl) (fun b => ?_)
      hcA hcR hcont
    · rw [rd_ne _ _ _ _ (by decide)]
    · rw [rd_ne _ _ _ _ (by decide)]
    · rw [rd_ne _ _ _ _ (by decide)]
    · show ((T' b).regs.write 8#5 ((T' b).regs.read 19#5)).read 8#5 = _
      rw [rd_same, (hpost b).1.1.2.2.2.1 _ (by decide) (by decide)]
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealCTag
/-!
# q791 `gseal_c`: the call of `calc_tag_post` (0x10041c0-0x10041d0)

`AtT`: the state at 0x10041c0, after the C fallback's encryption: `Gen`, `Loc`, `x19` the total
ciphertext length `clen`, `x21` the AD length `adlen` (the same in both runs), and the Poly1305
state at `sp3 + 0x70` holding a message of `mlen` bytes. `tagC`: `add x0, sp, #0x70;
add x1, sp, #0x270; mov x2, x19; mov x3, x21; bl calc_tag_post` and `CalcTag.calc_tag`, to
`AtB` at 0x10041d4 (`SealAsm1.tailSeg`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2 Q791.CalcTag

section
variable {p : ApiArgs} {s Te : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}

/-- A byte of `[sp3 + 112, sp3 + 640)` (the Poly1305 state and the tag): in the stack below the
method's entry `sp`, away from the saved registers, not below `sp3`. -/
theorem hyp_stT (H : GHyp p s b2 fs) {a : BitVec 64} (h1 : (sp3 b2).toNat + 112 ≤ a.toNat)
    (h2 : a.toNat < (sp3 b2).toNat + 640) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a ∧ ¬ InRange b2 fs a ∧
      ¬ stackBelow p.stackLo (sp3 b2) a := by
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48; have hfs1 := H.fs1; have hfs2 := H.fs2
  refine ⟨(H.lowS (by omega) (by omega)).1, (H.lowS (by omega) (by omega)).2, ?_⟩
  unfold stackBelow
  omega

end

variable {k : State → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
theorem tagC {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) (p : ApiArgs)
    (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat) {K N : BitVec 64} (H : GHyp p s b2 fs) {clen adlen : BitVec 64} {mlen : Nat}
    (T : Bool → State) (hT : AtT p s Te b2 fs K N PRep clen adlen mlen T)
    (hcont : ∀ T', GAtB p s Te b2 fs T' → Reach k s T' Q) :
    Reach k s T Q := by
  have hG := hT.gen
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48; have hfs1 := H.fs1; have hfs2 := H.fs2
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [H.ra b]; exact h
  have hb : (sp3 b2 + BitVec.ofNat 64 112).toNat = (sp3 b2).toNat + 112 :=
    toNat_add_of _ _ (by omega)
  have hb' : (sp3 b2 + BitVec.ofNat 64 624).toNat = (sp3 b2).toNat + 624 :=
    toNat_add_of _ _ (by omega)
  have stIn : ∀ {a : BitVec 64}, InBuf (stBuf (sp3 b2 + BitVec.ofNat 64 112)) a →
      (sp3 b2).toNat + 112 ≤ a.toNat ∧ a.toNat < (sp3 b2).toNat + 624 := fun ha => by
    unfold InBuf InRange stBuf at ha; simp only at ha; omega
  have tgIn : ∀ {a : BitVec 64}, InBuf (sp3 b2 + BitVec.ofNat 64 624, 16) a →
      (sp3 b2).toNat + 624 ≤ a.toNat ∧ a.toNat < (sp3 b2).toNat + 640 := fun ha => by
    unfold InBuf InRange at ha; simp only at ha; omega
  -- add x0, sp, #0x70
  refine stepA 0x10041c0#64 12736 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x070#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (sp3 b2 + BitVec.ofNat 64 112),
                         pc := 0x10041c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hT.pc (hne _ (by decide))
    (fun b => by
      rw [exec_addfromsp' _ _ _ (sp3 b2 + BitVec.ofNat 64 112) rfl (by rw [hG.sp b]; try rfl),
        hT.pc b]
      try rfl) ?_
  -- add x1, sp, #0x270
  refine stepA 0x10041c4#64 12740 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x270#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (sp3 b2 + BitVec.ofNat 64 624),
                         pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hG.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_addfromsp' _ _ _ _ rfl (by dsimp only; rw [hG.sp b]; try rfl)) ?_
  -- mov x2, x19
  refine stepA 0x10041c8#64 12744 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 clen, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hG.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hT.x19 b)) ?_
  -- mov x3, x21
  refine stepA 0x10041cc#64 12748 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 3#5 adlen, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hG.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hT.x21 b)) ?_
  -- bl calc_tag_post
  refine stepA 0x10041d0#64 12752 (.bl 0x40#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x10041d4#64, pc := 0x1004210#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hG.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => by rw [exec_bl]; try rfl) ?_
  -- the call
  have rk : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (((((((T b).regs.write 0#5 (sp3 b2 + BitVec.ofNat 64 112)).write 1#5
        (sp3 b2 + BitVec.ofNat 64 624)).write 2#5 clen).write 3#5 adlen).write 30#5
        0x10041d4#64).read i) = (T b).regs.read i := fun b i h1 h2 => by
    simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn]
  have r31 : ∀ b, (((((((T b).regs.write 0#5 (sp3 b2 + BitVec.ofNat 64 112)).write 1#5
        (sp3 b2 + BitVec.ofNat 64 624)).write 2#5 clen).write 3#5 adlen).write 30#5
        0x10041d4#64).read 31) = (T b).regs.read 31 := fun b => by
    simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn]
  obtain ⟨_, _, _, _, lperm, lvm, _, _, _, ltp, _, _, _, _, los⟩ := H.low
  refine calc_tag hP _ (c31 := p.sec.regs 31) (stackLo := p.stackLo) (spv := sp3 b2)
    (st := sp3 b2 + BitVec.ofNat 64 112) (tag := sp3 b2 + BitVec.ofNat 64 624)
    (ret := 0x10041d4#64) (clen := clen) (adlen := adlen) (mlen := mlen)
    ⟨by exact fun b => hG.good b, fun b => hG.il b, fun b => hG.envOk H b, fun _ => rfl,
      fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte],
      fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte],
      fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte],
      fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte],
      fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte],
      fun b => hG.sp b, by omega,
      fun b => by rw [H.sp b, toNat_add_of _ _ (by omega)]; omega,
      fun b a h1 h2 h => by rw [H.ra b] at h; subst h; simp at h2,
      by omega, by omega,
      fun b a ha => by
        have h' : p.stackLo.toNat ≤ a.toNat ∧ a.toNat < (sp3 b2).toNat := ha
        have := H.stk b a (H.lowS h'.1 (by omega)).1
        exact ⟨(hG.mem b).isRw this.1, this.2⟩,
      by omega, by omega,
      fun b a ha => by
        have := stIn ha
        exact (hG.mem b).isRw (H.stk b a (hyp_stT H (by omega) (by omega)).1).1,
      fun b a ha => by
        have := tgIn ha
        exact (hG.mem b).isRw (H.stk b a (hyp_stT H (by omega) (by omega)).1).1,
      fun a ha => by have := stIn ha; exact (hyp_stT H (by omega) (by omega)).2.2,
      fun a ha => by have := tgIn ha; exact (hyp_stT H (by omega) (by omega)).2.2,
      fun a ha => by have := stIn ha; exact (H.stk false a (hyp_stT H (by omega) (by omega)).1).2,
      fun a ha h => by
        have := tgIn ha
        exact (H.stk false a (hyp_stT H (by omega) (by omega)).1).2 (frozen_image h),
      fun a h1 h2 => by have := stIn h1; have := tgIn h2; omega,
      fun b => hT.poly b,
      ⟨fun a => by
        show (T false).mem.perm a = (T true).mem.perm a
        rw [(hG.mem false).perm, (hG.mem true).perm]; exact lperm a,
       fun a => by
        show (T false).mem.vmMeta a = (T true).mem.vmMeta a
        rw [(hG.mem false).vm, (hG.mem true).vm]; exact lvm a,
       by show OsLowEq (T false).os (T true).os; rw [hG.os, hG.os]; exact los,
       by show (T false).tpidrEl0 = (T true).tpidrEl0; rw [hG.tp, hG.tp]; exact ltp,
       hG.fpsr, hG.excl,
       fun c => by dsimp only; rw [r31, r31]; exact hG.x31 c⟩⟩
    (fun T' hX => ?_)
  -- back at 0x10041d4
  have rdX : ∀ b a, ¬ GW p (glueSealShape p) (s b) a → (T' b).mem.read8 a = (s b).mem.read8 a := by
    intro b a ha
    refine (hX.mem b a (fun h => ?_) (fun h => ?_) (fun h => ?_)).trans ((hG.mem b).rd a ha)
    · have := stIn h; exact ha (H.gw b (hyp_stT H (by omega) (by omega)).1)
    · have := tgIn h; exact ha (H.gw b (hyp_stT H (by omega) (by omega)).1)
    · have h' : p.stackLo.toNat ≤ a.toNat ∧ a.toNat < (sp3 b2).toNat := h
      exact ha (H.gw b (H.lowS h'.1 (by omega)).1)
  have keep : ∀ b a, (sp3 b2).toNat ≤ a.toNat → a.toNat < (sp3 b2).toNat + 112 ∨
      (sp3 b2).toNat + 640 ≤ a.toNat → (T' b).mem.read8 a = (T b).mem.read8 a := by
    intro b a h1 h2
    refine hX.mem b a (fun h => ?_) (fun h => ?_) (fun h => ?_)
    · have := stIn h; omega
    · have := tgIn h; omega
    · have h' : p.stackLo.toNat ≤ a.toNat ∧ a.toNat < (sp3 b2).toNat := h
      omega
  refine hcont T' ⟨⟨hX.good, hX.il, hX.sp, fun b => ⟨fun x => (hX.perm b x).trans ((hG.mem b).perm x),
      fun x => (hX.vm b x).trans ((hG.mem b).vm x), rdX b⟩,
    fun b => (hX.os b).trans (hG.os b), fun b => (hX.tp b).trans (hG.tp b),
    fun b i h1 h2 => (hX.v8 b i h1 h2).trans (hG.v8 b i h1 h2), hX.agree.fpsr, hX.agree.excl,
    hX.agree.x31,
    fun b => gslots_congr (hG.slot b) (by omega) (fun a ha => by
      unfold InRange at ha
      exact keep b a (by omega) (Or.inr (by omega))),
    fun b a h1 h2 => by
      refine (keep b a ?_ (Or.inr ?_)).trans (hG.top b a h1 h2) <;> unfold InRange at h1 <;> omega,
    fun b => by
      rw [hX.regs b 29#5 (by decide) (by decide)]
      exact (rk b 29#5 (by decide) (by decide)).trans (hG.x29 b),
    fun b => by
      rw [hX.regs b 25#5 (by decide) (by decide)]
      exact (rk b 25#5 (by decide) (by decide)).trans (hG.x25 b)⟩,
    hX.pc, fun b => (hT.loc b).congr (fun i hi => ?_)⟩
  have e : (sp3 b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i).toNat = (sp3 b2).toNat + 96 + i := by
    rw [toNat_add_of _ _ (by rw [toNat_add_of _ _ (by omega)]; omega), toNat_add_of _ _ (by omega)]
  exact keep b _ (by omega) (Or.inl (by omega))

end Q791.GSealC
end

section
-- module Solutions.Q853S.Q791.GSealErr2
/-!
# q791 generic seal: the "too large" error path, from the static's entry to its return

A copy of `Q789.SealErr2.branches2`/`tail2` from `GMid0` (relative to the static's entry `T`):
both checks of `gseal_err_tag` pass, `ldp x19, x20, [x29, #96]`, the iovec length loop
(`Q789.SealErr2.sum_loop`, reused), `cmp x8, #0x3fffffffc0; b.cc` not taken, and
`ERR_put_error(30, 0, 117, file, 140)`; then `gput_out`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1


section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}

/-- The iovec length words, read from a state after the static's prologue. -/
theorem StaticPre.iovFacts (G : StaticPre HInv EInv env p s T b2 fs K N R nl) {tl : Nat}
    {V : Bool → State} (hm : GMid0 T p.stackLo b2 tl V) :
    ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h) := by
  intro b j hj
  have hA := G.api b
  have hb := iov_bound hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hread, -, hall, -⟩ := hA
  have hmemb : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).all := by
    simp [glueSealShape, Shape.all, vecArrays]
  have hmemr : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).ins ++ (glueSealShape p).arrays := by
    simp [glueSealShape, vecArrays]
  have hjl : j < p.iov.length := by simpa using hj
  have inb : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + 16) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [nfk]
    unfold InBuf InRange
    rw [toNat_add_of _ _ (by omega)]
    constructor <;> dsimp only <;> omega
  have w := (G.mem b).trans (Q791.SealAsm1.Wrote.mono (hm.fr.mem b) (fun a h => G.below b h))
  constructor
  · exact canRead_r fun i hi => isReadable_congr ⟨w.perm _, w.vm _⟩ (hread _ hmemr _ (inb i hi))
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (s b).sp x)
      (fun x hx => w.rd x hx) _ (fun i hi => (hall _ hmemb _ (inb i hi)).2.1)]
    have e := ((G.glue b).2.2.2.1 j hjl).2.2
    rw [← readLe_read64] at e
    have hlt := ((s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [List.getElem_map, BitVec.toNat_ofNat]
    omega

end

end Q791.GSeal
end

section
-- module Solutions.Q853S.Q791.GSealC
/-!
# q791 generic seal, the C fallback: the static's success path from `StaticPre` to
`StaticOut … true` (more than two iovecs or more than one AD chunk)

`gseal_cN`: from the static's entry `T` (`StaticPre … T b2 fs K N R 12`), both runs execute the
static's prologue (`GSeal.gprologue`), the checks and the dispatch to the C fallback at 0x1003d44
(`branchC`), the fallback's body to 0x10041c0 (`midC`: the Poly1305 key from `CRYPTO_chacha_20`
with the key `K` and the nonce `N`, `CRYPTO_poly1305_init`, the AD, the iovec loop), the call of
`calc_tag_post` (`tagC`), the tag `memmove` and the store of `*out_tag_len` (`gtailSeg`) and the
static's epilogue (`gepilogue1`), returning 1 at `R`. Generic copy of `SealC.seal_c_chacha`; the
segments are the `GSealC*` copies of the `SealC*` files (`Hyp`/`GenB` → `GHyp`/`GGenB`, the key
`q + 8` → `K`, the nonce → `N`, the 144-byte frame → `fs`), whose step scripts compiled unchanged.

## Why extra hypotheses (`hN`, `hKb`)

As `GSeal.Asm2.gseal_asm2N` (`GSealAsm2-FINDINGS.md`): the C path passes `K` (32 bytes) and `N`
(12 bytes) to `CRYPTO_chacha_20` as input buffers (the Poly1305 key block, and every chunk of the
iovec loop), and `PlainPre` (`chShape`) asks `K.toNat + 32 ≤ 2 ^ 64` and `N.toNat + 12 ≤ 2 ^ 64`;
`StaticPre` does not exclude a readable `K` or `N` wrapping around the address space. Both callers
satisfy both (ChaCha20: `ApiPre`'s `2 ^ 48` bounds; XChaCha20: `K = b2 + 144`, `N = b2 + 132`
inside the wrapper's frame, below `2 ^ 48`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1
  Q791.GSeal.Asm2

/-- A byte of a buffer that does not wrap is at an offset below its length. -/
theorem inBuf_splitC {x : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) {a : BitVec 64}
    (ha : InBuf (x, n) a) : ∃ i, i < n ∧ a = x + BitVec.ofNat 64 i := by
  unfold InBuf InRange at ha
  dsimp only at ha
  refine ⟨a.toNat - x.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_of _ _ (by omega)]
  omega

set_option maxHeartbeats 4000000 in
theorem gseal_cN_q853s_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s T : Bool → State} {b2 : BitVec 64} {fs : Nat}
    {K N R : BitVec 64} (G : StaticPre HInv EInv env p s T b2 fs K N R 12)
    (hN : N.toNat + 12 ≤ 2 ^ 64) (hKb : K.toNat + 32 ≤ 2 ^ 64)
    (htag : p.tagLen ≤ p.tag.2) (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hc : 2 < p.iov.length ∨ 1 < p.adv.length) (Q : (Bool → State) → Prop)
    (hcont : ∀ w V, StaticOut HInv EInv env p s T true w V → Reach k s V Q) :
    Reach k s T Q := by
  obtain ⟨PRep, hP⟩ := exists_polyOk k hk
  have h48 := G.h48
  have hfs1 := G.fs1
  have hfs2 := G.fs2
  have hlo2 := G.lo
  have hA := G.api
  have hGl := G.glue
  have hF := fun b => api_facts hH (hA b) (hGl b)
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    G.low0
  have H : GHyp p s b2 fs := ⟨G.sp0, G.ra, G.al, G.lo, G.h48, G.fs1, G.fs2, G.envOk,
    fun b a ha => by
      have := (hF b).2.2.2.2.2.2.2.1 a (by rw [G.sp0 b]; exact ha)
      exact ⟨this.1, this.2.1⟩,
    fun b a ha => (gw_facts hH (hA b) ha).2.2, G.low0⟩
  have nsb : ∀ {x : Buf}, x ∈ (glueSealShape p).all → ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a :=
    fun hx a ha => by rw [← G.sp0 false]; exact buf_ns (hA false) hx ha
  have hcb : p.cell.toNat + 8 ≤ 2 ^ 48 := buf_bound (hA false) (all_of_cell (p := p))
  have hcR : ∀ b, RwN (s b).mem p.cell 8 := fun b i hi => cell_rw (hA b) (inBuf_add hcb hi)
  have htl16 : p.tagLen ≤ 16 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.1
  -- the key and the nonce: off the stack below `sp3`, readable
  have hsp3 := H.f3
  have hnS : ∀ a, InBuf (N, 12) a → ¬ stackBelow p.stackLo (sp3 b2) a := by
    intro a ha hsb
    obtain ⟨i, hi, rfl⟩ := inBuf_splitC hN ha
    rcases G.nonceIn false i hi with h | h
    · apply h
      refine Or.inl ?_
      rw [G.sp0 false]
      exact H.sb hsb
    · unfold InRange at h
      unfold stackBelow at hsb
      rw [toNat_add_of _ _ (by omega)] at h
      omega
  have hkS : ∀ a, InBuf (K, 32) a → ¬ stackBelow p.stackLo (sp3 b2) a := by
    intro a ha hsb
    obtain ⟨i, hi, rfl⟩ := inBuf_splitC hKb ha
    rcases G.keyIn false i hi with h | h
    · apply h
      refine Or.inl ?_
      rw [G.sp0 false]
      exact H.sb hsb
    · unfold InRange at h
      unfold stackBelow at hsb
      rw [toNat_add_of _ _ (by omega)] at h
      omega
  have C : CS k HInv EInv env p s T b2 fs K N PRep := ⟨H, hk, hH, hA, hGl, hKb, hN, hkS, hnS,
    fun b a ha => by
      obtain ⟨i, hi, rfl⟩ := inBuf_splitC hKb ha
      exact isReadable_congr ⟨((G.mem b).perm _).symm, ((G.mem b).vm _).symm⟩ (G.key b i hi),
    fun b a ha => by
      obtain ⟨i, hi, rfl⟩ := inBuf_splitC hN ha
      exact isReadable_congr ⟨((G.mem b).perm _).symm, ((G.mem b).vm _).symm⟩ (G.nonce b i hi),
    hsmall, hP⟩
  -- the prologue
  refine gprologue s T p.stackLo b2 p.tagLen Q G.good G.il G.pc G.sp G.ra G.al (by omega)
    (by omega) (fun b => by rw [G.spn b]; omega) (fun b a ha => G.rwLow b ha)
    (fun a ha => G.offImage ha) (fun b => G.rwTop b 112 8 (by omega)) G.a16 (fun V hm => ?_)
  -- the checks and the dispatch
  have nb : ∀ (o i : Nat), 96 ≤ o → o + i < 2 ^ 32 →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o i h1 h2
    unfold stackBelow
    rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  refine branchC_q853s p s T b2 fs Q V H hm G.mem (fun b o n h => G.rwTop b o n (by omega)) G.x1 G.x2
    G.x3 G.x4 G.x5 G.x7 (fun b => ?_) (fun b => ?_)
    (by have := (hF false).2.2.2.1; omega) (by omega) htag hc
    (by have := buf_bound (hA false) (all_of_arrays (iov_arr (p := p))); omega)
    (by have := buf_bound (hA false) (all_of_arrays (ad_arr (p := p))); omega)
    (G.iovFacts hm) hsmall (fun W hK => ?_)
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) x)
      (fun x hx => (hm.fr.mem b).rd x hx) _ (fun i hi => nb 96 i (by omega) (by omega))]
    exact G.a0 b
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) x)
      (fun x hx => (hm.fr.mem b).rd x hx) _ (fun i hi => nb 104 i (by omega) (by omega))]
    exact G.a8 b
  -- the C fallback's body
  have hGW0 := ggen_key G H hm hK.key
  have hGW : GGen p s T b2 fs W := GGen.pcUpd hGW0 (fun b => (W b).pc)
  have hWm : ∀ b, (W b).mem = ((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 96) p.cell).write64
      (sp3 b2 + BitVec.ofNat 64 96 + 8#64) p.tag.1 := fun b => hK.key.mem b
  have hxW : ∀ b (i : BitVec 5), i.toNat ≤ 7 → (W b).regs.read i = (T b).regs.read i := by
    intro b i hi
    rw [show (W b).regs.read i = ({ W b with pc := 0x1003c7c#64 } : State).regs.read i from rfl,
      hK.key.regs b i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
      (by rintro rfl; simp at hi) (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
      (by rintro rfl; simp at hi) (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)]
    exact hm.lo8 b i hi
  refine midC_q853s C Q W
    ⟨hGW, hK.pc, fun b => ⟨?_, ?_⟩,
      fun b => (hxW b 0#5 (by decide)).trans (G.x0 b),
      fun b => (hxW b 6#5 (by decide)).trans (G.x6 b),
      fun b => hK.key.x19 b, fun b => hK.key.x20 b, fun b => hK.key.x22 b, fun b => hK.key.x23 b⟩
    (fun T0 clen adlen mlen hT => tagC hP p s T b2 fs H T0 hT (fun T' hB => ?_))
  · rw [hWm b, nf8, r64w64 _ _ _ 96 (96 + 8) (by omega) (by omega) (by omega),
      read64_write64_same]
  · rw [hWm b, nf8]; exact read64_write64_same _ _ _
  -- the tag, `*out_tag_len`
  refine gtailSeg hk p s T b2 fs Q T' H hB htag htl16 (buf_bound (hA false) (all_of_outs tag_out))
    (fun b a ha => buf_rw (hA b) tag_out ha) (fun a ha => nsb (all_of_outs tag_out) a ha)
    (fun b a ha => gw_out tag_out ha)
    (fun b i hi => ⟨gw_cell (inBuf_add hcb hi),
      H.nR (nsb (all_of_cell (p := p)) _ (inBuf_add hcb hi))⟩) hcR
    (fun E hEnd => ?_)
  -- the static's epilogue
  have hGE := hEnd.gen
  refine gepilogue1 s T E p.stackLo b2 Q hGE.good hEnd.pc hGE.x29 hGE.slot
    (fun b a ha => (hGE.mem b).isRw ((hF b).2.2.2.2.2.2.2.1 a (G.below b ha)).1) G.sp
    (fun b => by rw [G.spn b]; omega) G.ra G.al (by omega) (by omega) (fun V hFin => ?_)
  have hilV : ∀ b, ImageLoaded (V b) := fun b => by
    unfold ImageLoaded; rw [hFin.mem b]; exact hGE.il b
  refine hcont ([], p.Q) V ⟨fun b => ⟨code_of_loaded (hilV b), (hFin.st b).trans (hGE.good b).2.1,
      (hFin.dit b).trans (hGE.good b).2.2⟩, hilV, hFin.pc, hFin.sp, hFin.hi,
    fun b => by rw [hFin.x0 b, hEnd.x0 b]; rfl,
    fun b i h1 h2 => by rw [hFin.vregs b]; exact (hGE.v8 b i h1 h2).trans (G.v8 b i h1 h2).symm,
    ?_, ?_, ?_, fun _ b => ?_⟩
  · -- low equivalence at the static's return
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hFin.sp, hFin.sp]; exact G.low.2.2.2.2.2.2.2.1,
      by rw [hFin.pc, hFin.pc, G.x30, G.x30],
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
        rw [hFin.x0, hFin.x0, hEnd.x0, hEnd.x0]
      have h31 : i = 31#5 := by
        have : ¬ (1 ≤ i.toNat ∧ i.toNat ≤ 30) := fun h => hi (Or.inr h)
        have : i.toNat ≠ 0 := fun h => h0 (by bv_omega)
        bv_omega
      subst h31
      rw [hFin.x31, hFin.x31]
      exact hGE.x31 hs
    · have hs : ¬ p.sec.vlo i := fun h => hi (Or.inl h)
      have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
      rw [hFin.vregs, hFin.vregs, hGE.v8 false i h8.1 h8.2, hGE.v8 true i h8.1 h8.2]
      exact lvlo i hs
    · rw [hFin.mem, hFin.mem, (hGE.mem false).perm, (hGE.mem true).perm]; exact lperm a
    · rw [hFin.mem, hFin.mem, (hGE.mem false).vm, (hGE.mem true).vm]; exact lvm a
    · have hs : ¬ p.sec.mem a := fun h => ha (Or.inl h)
      rw [hFin.mem, hFin.mem]
      obtain ⟨M0, w0, e0⟩ := hEnd.cell false
      obtain ⟨M1, w1, e1⟩ := hEnd.cell true
      rw [e0, e1]
      by_cases hc : InRange p.cell 8 a
      · exact read8_write64_eq _ _ _ _ _ hc
      have nGW : ∀ b, ¬ GW p (glueSealShape p) (s b) a := by
        intro b
        rintro (h | ⟨x, hx, hin⟩)
        · refine ha (Or.inr (Or.inr (Or.inl ?_)))
          have h' : stackBelow p.stackLo (s b).sp a := h
          rwa [G.sp0 b, ← G.sp0 false] at h'
        · rcases List.mem_append.mp hx with hx | hx
          · exact ha (Or.inr (Or.inl ⟨x, hx, hin⟩))
          · simp only [glueSealShape, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            subst hx
            exact hc hin
      have off : ∀ (b : Bool) (M : Memory), Wrote (GW p (glueSealShape p) (s b)) (s b).mem M →
          (M.write64 p.cell (BitVec.ofNat 64 p.tagLen)).read8 a = (s b).mem.read8 a := by
        intro b M w
        rw [(Wrote.w64 (A := fun x => InRange p.cell 8 x) (BitVec.ofNat 64 p.tagLen)
          (a := p.cell)
          (fun i hi => show InRange p.cell 8 (p.cell + BitVec.ofNat 64 i) from
            inBuf_add (x := cellBuf p.cell) hcb hi) (w.rwN (hcR b))).rd a hc]
        exact w.rd a (nGW b)
      rw [off false M0 w0, off true M1 w1]
      exact lmem a hs
  · -- the caller's frame is untouched
    intro b a h1 h2
    rw [G.tspn b] at h1
    rw [G.spn b] at h2
    rw [hFin.mem b]
    refine ⟨hGE.top b a ⟨by omega, by omega⟩ (fun h => by unfold InRange at h; omega),
      ((hGE.mem b).perm a).trans ((G.mem b).perm a).symm,
      ((hGE.mem b).vm a).trans ((G.mem b).vm a).symm⟩
  · -- the method's postcondition, for any return state agreeing with `V`
    intro b X hXm hXo hXt hret
    have hq : Quiet (GW p (glueSealShape p) (s b)) (s b) X :=
      ⟨fun a ha => by
        rw [hXm, hFin.mem b]; exact ⟨(hGE.mem b).perm a, (hGE.mem b).vm a, (hGE.mem b).rd a ha⟩,
       fun a _ => by rw [hXm, hFin.mem b]; exact ⟨(hGE.mem b).perm a, (hGE.mem b).vm a⟩,
       by rw [hXo, hFin.os b, hGE.os b], by rw [hXt, hFin.tp b, hGE.tp b]⟩
    have hAP := apiPost_quiet hH hErr (hA b) hq hret
    exact ⟨hAP.1, objKept_quiet hH (hA b) (hGl b).1 hq, hAP.2⟩
  · obtain ⟨M, -, hM⟩ := hEnd.cell b
    rw [hFin.mem b, hM, readLe_write64_same, BitVec.toNat_ofNat]
    omega

end Q791.GSealC
end

theorem solution : type_of% @Q791.GSealC.gseal_cN_q853s_oai := @Q791.GSealC.gseal_cN_q853s_oai
